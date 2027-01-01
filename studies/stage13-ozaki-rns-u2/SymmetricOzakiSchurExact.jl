module SymmetricOzakiSchurExact

# Symmetric slice product for a Gram update A * A'.
#
# At order 152642 the binary64 budget is
# beta = floor((53 - ceil(log2(n))) / 2) = 17. Six slices cover 102 bits.
# The symmetric schedule forms A_i * A_j' only for i <= j (21 products).
# Off-diagonal blocks are completed by M + M' in a wide accumulator.
#
# Stage-13 entries do not fit in Int64 and are not exact binary64 values.
# Conversion goes through Int128, BigInt, or Rational{BigInt}. A binary64
# entry is accepted only when it is an integer of magnitude below 2^53.

using LinearAlgebra

export BETA, SLICES, STAGE_ORDER, K_BLOCK_MAX, TILE_STEP
export slice_matrix, symmetric_gram, symmetric_gram_exact
export checked_float_entry, symmetric_gram_float64
export saturated_slice_dot, gram_checksum, selfcheck

const BETA = 17
const SLICES = 6
const STAGE_ORDER = 152642
const K_BLOCK_MAX = 131056
const TILE_K = 128
const TILE_STEP = (K_BLOCK_MAX ÷ TILE_K) * TILE_K
const INT8_CORNER = 128 * 128

function entry_bigint(x::Integer)
    return BigInt(x)
end

function entry_bigint(x::Rational{BigInt})
    denominator(x) == 1 || error("rational entry is not an integer")
    return numerator(x)
end

function entry_bigint(x::Rational{T}) where {T<:Integer}
    denominator(x) == 1 || error("rational entry is not an integer")
    return BigInt(numerator(x))
end

function checked_float_entry(x::Float64)
    isfinite(x) || error("non-finite float entry")
    abs(x) < 0x1p53 || error("float entry is outside the exact integer range")
    ix = trunc(Int128, x)
    Float64(ix) == x || error("float entry is not an integer")
    return BigInt(ix)
end

function integer_matrix(A::AbstractMatrix{<:Integer})
    m, n = size(A)
    out = Matrix{BigInt}(undef, m, n)
    for i in 1:m, j in 1:n
        out[i, j] = BigInt(A[i, j])
    end
    return out
end

function integer_matrix(A::AbstractMatrix{<:Rational})
    m, n = size(A)
    out = Matrix{BigInt}(undef, m, n)
    for i in 1:m, j in 1:n
        out[i, j] = entry_bigint(A[i, j])
    end
    return out
end

function slice_matrix(A::AbstractMatrix{<:Integer}, beta::Int, slices::Int)
    m, k = size(A)
    mask = (one(BigInt) << beta) - 1
    parts = [zeros(BigInt, m, k) for _ in 1:slices]
    for i in 1:m, j in 1:k
        value = BigInt(A[i, j])
        signed = value < 0 ? -one(BigInt) : one(BigInt)
        mag = abs(value)
        for t in 1:slices
            parts[t][i, j] = signed * (mag & mask)
            mag >>= beta
        end
        mag == 0 || error("entry does not fit in the slice budget")
    end
    return parts
end

function reference_gemm(A::AbstractMatrix, B::AbstractMatrix)
    m, k = size(A)
    k2, n = size(B)
    k == k2 || error("inner dimensions differ")
    out = zeros(BigInt, m, n)
    for i in 1:m, j in 1:n
        acc = zero(BigInt)
        for t in 1:k
            acc += BigInt(A[i, t]) * BigInt(B[t, j])
        end
        out[i, j] = acc
    end
    return out
end

function symmetric_gram(A::AbstractMatrix{<:Integer}; beta::Int=BETA, slices::Int=SLICES)
    parts = slice_matrix(A, beta, slices)
    m = size(A, 1)
    acc = zeros(BigInt, m, m)
    calls = 0
    for i in 1:slices
        for j in i:slices
            product = reference_gemm(parts[i], transpose(parts[j]))
            calls += 1
            scale = one(BigInt) << (beta * (i + j - 2))
            if i == j
                acc .+= scale .* product
            else
                acc .+= scale .* (product .+ transpose(product))
            end
        end
    end
    return acc, calls
end

function symmetric_gram_exact(A::AbstractMatrix; beta::Int=BETA, slices::Int=SLICES)
    return symmetric_gram(integer_matrix(A); beta=beta, slices=slices)
end

function exact_round_int128(x::Float64)
    isfinite(x) || error("non-finite partial sum")
    abs(x) < 0x1p53 || error("partial sum left the exact integer range")
    ix = trunc(Int128, x)
    Float64(ix) == x || error("partial sum is not an integer")
    return ix
end

function symmetric_gram_float64(A::AbstractMatrix{Float64}; beta::Int=BETA, slices::Int=SLICES)
    integer = Matrix{BigInt}(undef, size(A, 1), size(A, 2))
    for i in 1:size(A, 1), j in 1:size(A, 2)
        integer[i, j] = checked_float_entry(A[i, j])
    end
    parts = slice_matrix(integer, beta, slices)
    m = size(A, 1)
    acc = zeros(BigInt, m, m)
    calls = 0
    buffer = Matrix{Float64}(undef, m, m)
    for i in 1:slices
        left = Matrix{Float64}(parts[i])
        for j in i:slices
            right = Matrix{Float64}(parts[j])
            mul!(buffer, left, transpose(right))
            calls += 1
            scale = one(BigInt) << (beta * (i + j - 2))
            rounded = Matrix{BigInt}(undef, m, m)
            for row in 1:m, col in 1:m
                rounded[row, col] = BigInt(exact_round_int128(buffer[row, col]))
            end
            if i == j
                acc .+= scale .* rounded
            else
                acc .+= scale .* (rounded .+ transpose(rounded))
            end
        end
    end
    return acc, calls
end

function saturated_slice_dot(n::Integer, beta::Integer)
    return BigInt(n) * ((one(BigInt) << beta) - 1)^2
end

function gram_checksum(gram::AbstractMatrix)
    total = zero(BigInt)
    m, n = size(gram)
    for i in 1:m, j in 1:n
        total += BigInt(i) * BigInt(j) * gram[i, j]
    end
    return total
end

function demo_matrix_bigint()
    return BigInt[
        (BigInt(1) << 101) + 7  -(BigInt(1) << 90) + 3  (BigInt(1) << 17) - 1;
        (BigInt(1) << 100) - 9  (BigInt(1) << 80) + 11  -((BigInt(1) << 70) + 5)
    ]
end

function demo_matrix_int128()
    wide = Matrix{Int128}(undef, 2, 3)
    wide[1, 1] = (Int128(1) << 101) + 7
    wide[1, 2] = -(Int128(1) << 90) + 3
    wide[1, 3] = (Int128(1) << 17) - 1
    wide[2, 1] = (Int128(1) << 100) - 9
    wide[2, 2] = (Int128(1) << 80) + 11
    wide[2, 3] = -((Int128(1) << 70) + 5)
    return wide
end

function selfcheck()
    dot = saturated_slice_dot(STAGE_ORDER, BETA)
    dot < (one(BigInt) << 52) || error("one-slice dot is not below 2^52")
    dot == 2622329577952322 || error("saturated slice dot changed")
    paired = BigInt(STAGE_ORDER) * ((one(BigInt) << (BETA + 1)) - 2)^2
    paired > (one(BigInt) << 53) || error("paired slices do not overflow binary64")
    TILE_STEP == 130944 || error("tile step")
    TILE_STEP * INT8_CORNER <= typemax(Int32) || error("tile step overflows int32")
    K_BLOCK_MAX * INT8_CORNER <= typemax(Int32) || error("K block overflows int32")
    (Int128(1) << 17) * INT8_CORNER == (Int128(1) << 31) || error("131072 corner")

    demo = demo_matrix_bigint()
    entry = demo[1, 1]
    ndigits(entry; base=2) >= 102 || error("demo entry is below 102 bits")
    (typemin(Int64) <= entry <= typemax(Int64)) && error("demo entry fits in Int64")
    float_rejected = false
    try
        checked_float_entry(Float64(entry))
    catch
        float_rejected = true
    end
    float_rejected || error("binary64 accepted a 102-bit entry")

    gram, calls = symmetric_gram_exact(demo)
    calls == SLICES * (SLICES + 1) ÷ 2 || error("expected 21 slice products")
    gram == reference_gemm(demo, transpose(demo)) || error("symmetric gram drifted")
    via_int128, calls_128 = symmetric_gram_exact(demo_matrix_int128())
    calls_128 == calls || error("Int128 call count")
    via_int128 == gram || error("Int128 gram drifted")
    via_rational, _calls = symmetric_gram_exact(Rational{BigInt}.(demo))
    via_rational == gram || error("rational gram drifted")
    rational_rejected = false
    try
        symmetric_gram_exact(fill(Rational{BigInt}(1, 3), 1, 1))
    catch
        rational_rejected = true
    end
    rational_rejected || error("non-integer rational was accepted")

    small = Float64[1.0 -2.0 3.0; 4.0 5.0 -6.0; -7.0 8.0 9.0]
    floated, float_calls = symmetric_gram_float64(small, beta=8, slices=2)
    float_calls == 3 || error("float schedule count")
    small_int = BigInt[1 -2 3; 4 5 -6; -7 8 9]
    floated == reference_gemm(small_int, transpose(small_int)) ||
        error("float64 slice product is not exact")

    checksum = gram_checksum(gram)
    println("entry_bit_length $(ndigits(entry; base=2))")
    println("int64_holds_entry 0")
    println("float64_entry_rejected 1")
    println("calls $(calls)")
    println("int128_matches_bigint 1")
    println("rational_bigint_matches 1")
    println("non_integer_rational_rejected 1")
    println("gram_checksum $(checksum)")
    println("SYMMETRIC_OZAKI_SCHUR_EXACT_OK")
    return checksum
end

end

if abspath(PROGRAM_FILE) == @__FILE__
    SymmetricOzakiSchurExact.selfcheck()
end
