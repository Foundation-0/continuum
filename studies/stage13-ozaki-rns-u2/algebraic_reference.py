"""Additive residue references that sit beside the shipped Gaussian table.

The 180-bit Gaussian table is not rebuilt here. ``channel_plan`` searches
every pairwise coprime modulus at most 256 and reports the minimum channel
count. Hurwitz and Zorn helpers are separate integer references.
"""

from __future__ import annotations

import math


REDUNDANT_BITS = 9
MODULUS_LIMIT = 256

# Shipped 180-bit complex table, split moduli then inert moduli.
GAUSSIAN_180 = (
    (241, 1), (233, 1), (229, 1), (221, 1), (205, 1), (197, 1),
    (193, 1), (181, 1), (173, 1), (157, 1), (149, 1), (137, 1),
    (113, 1), (109, 1), (101, 1), (97, 1), (89, 1), (73, 1),
    (61, 1), (53, 1),
    (256, 2), (253, 2), (251, 2), (249, 2), (239, 2), (227, 2),
)

# Minimum Eisenstein cover at the same 180-bit budget: 21 split, 5 inert.
EISENSTEIN_180 = (
    256, 255, 253, 251, 247, 241, 239, 229, 223, 217, 211, 199,
    193, 181, 163, 157, 151, 139, 127, 109, 103, 97, 79, 73, 67, 61,
)


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def primes_through(limit):
    primes = []
    for number in range(2, limit + 1):
        if all(number % divisor for divisor in range(2, math.isqrt(number) + 1)):
            primes.append(number)
    return primes


PRIMES = primes_through(MODULUS_LIMIT)


def redundant_need(bits):
    check(bits >= 11, "bit budget below 11")
    return (1 << (bits + REDUNDANT_BITS)) + (1 << (bits - 11))


def gaussian_split(modulus):
    """Odd modulus whose prime factors are all 1 mod 4.

    A root of -1 is not enough: the split map divides by 2, so an even
    modulus stays inert even when 1^2 + 1 is 0 mod 2.
    """
    if modulus % 2 == 0 or modulus < 3:
        return False
    rest = modulus
    divisor = 3
    while divisor * divisor <= rest:
        if rest % divisor == 0:
            if divisor % 4 != 1:
                return False
            while rest % divisor == 0:
                rest //= divisor
        divisor += 2
    return rest == 1 or rest % 4 == 1


def eisenstein_split(modulus):
    """Modulus coprime to 3 whose prime factors are all 1 mod 3."""
    if modulus < 2 or modulus % 3 == 0:
        return False
    rest = modulus
    divisor = 2
    while divisor * divisor <= rest:
        if rest % divisor == 0:
            if divisor % 3 != 1:
                return False
            while rest % divisor == 0:
                rest //= divisor
        divisor += 1 if divisor == 2 else 2
    return rest == 1 or rest % 3 == 1


def channel_cost(kind, modulus):
    if kind == "gaussian":
        split = gaussian_split(modulus)
    elif kind == "eisenstein":
        split = eisenstein_split(modulus)
    else:
        raise RuntimeError("unknown residue kind")
    return 2 if split else 3


def channel_plan(kind, bits):
    """Minimum channels for a coprime product at least ``redundant_need(bits)``.

    Primes above 128 cannot share a modulus with any integer greater than 1.
    Primes in (64, 128] fit only with a cofactor in {1, 2, 3}. Primes in
    (32, 64] fit only with a {2, 3, 5}-smooth cofactor. The core dynamic
    program is the 11 primes at most 32, which is an 11-bit mask.
    """
    target = redundant_need(bits)
    cost_of = lambda modulus: channel_cost(kind, modulus)
    core = [prime for prime in PRIMES if prime <= 32]
    core_index = {prime: index for index, prime in enumerate(core)}
    bit2 = 1 << core_index[2]
    bit3 = 1 << core_index[3]
    bit5 = 1 << core_index[5]
    flag_bits = bit2 | bit3 | bit5

    core_moduli = []
    for modulus in range(2, MODULUS_LIMIT + 1):
        rest = modulus
        smooth = True
        for prime in PRIMES:
            if prime * prime > rest:
                break
            if rest % prime == 0:
                if prime > 32:
                    smooth = False
                    break
                while rest % prime == 0:
                    rest //= prime
        if not smooth or rest > 32:
            continue
        mask = 0
        reduced = modulus
        for prime, index in core_index.items():
            if reduced % prime == 0:
                mask |= 1 << index
                while reduced % prime == 0:
                    reduced //= prime
        core_moduli.append((modulus, cost_of(modulus), mask))

    plans = {0: {0: (1, ())}}
    for modulus, cost, mask in core_moduli:
        snapshot = [(old, list(front.items())) for old, front in plans.items()]
        for old_mask, front in snapshot:
            if old_mask & mask:
                continue
            destination = plans.setdefault(old_mask | mask, {})
            for channels, (product, picked) in front:
                updated = channels + cost
                candidate = product * modulus
                previous = destination.get(updated)
                if previous is None or candidate > previous[0]:
                    destination[updated] = (candidate, picked + (modulus,))

    projected = {}
    for mask, front in plans.items():
        flags = mask & flag_bits
        destination = projected.setdefault(flags, {})
        for channels, payload in front.items():
            previous = destination.get(channels)
            if previous is None or payload[0] > previous[0]:
                destination[channels] = payload

    cofactors = []
    for cofactor in (1, 2, 3, 4, 5, 6):
        mask = 0
        reduced = cofactor
        for prime in (2, 3, 5):
            while reduced % prime == 0:
                mask |= 1 << core_index[prime]
                reduced //= prime
        cofactors.append((cofactor, mask))

    state = projected
    for prime in (prime for prime in PRIMES if 32 < prime <= 64):
        options = []
        for cofactor, mask in cofactors:
            modulus = prime * cofactor
            if modulus <= MODULUS_LIMIT:
                options.append((modulus, cost_of(modulus), mask))
        snapshot = []
        for flags, front in state.items():
            for channels, payload in front.items():
                snapshot.append((flags, channels, payload))
        for flags, channels, (product, picked) in snapshot:
            for modulus, cost, mask in options:
                if flags & mask:
                    continue
                destination = state.setdefault(flags | mask, {})
                updated = channels + cost
                candidate = product * modulus
                previous = destination.get(updated)
                if previous is None or candidate > previous[0]:
                    destination[updated] = (candidate, picked + (modulus,))

    collapsed = {}
    for flags, front in state.items():
        key = (1 if flags & bit2 else 0, 1 if flags & bit3 else 0)
        destination = collapsed.setdefault(key, {})
        for channels, payload in front.items():
            previous = destination.get(channels)
            if previous is None or payload[0] > previous[0]:
                destination[channels] = payload

    state = collapsed
    for prime in (prime for prime in PRIMES if 64 < prime <= 128):
        options = [(prime, cost_of(prime), 0, 0)]
        if 2 * prime <= MODULUS_LIMIT:
            options.append((2 * prime, cost_of(2 * prime), 1, 0))
        if 3 * prime <= MODULUS_LIMIT:
            options.append((3 * prime, cost_of(3 * prime), 0, 1))
        snapshot = []
        for flags, front in state.items():
            for channels, payload in front.items():
                snapshot.append((flags, channels, payload))
        for (used2, used3), channels, (product, picked) in snapshot:
            for modulus, cost, take2, take3 in options:
                if (take2 and used2) or (take3 and used3):
                    continue
                destination = state.setdefault((used2 | take2, used3 | take3), {})
                updated = channels + cost
                candidate = product * modulus
                previous = destination.get(updated)
                if previous is None or candidate > previous[0]:
                    destination[updated] = (candidate, picked + (modulus,))

    best = {}
    for front in state.values():
        for channels, payload in front.items():
            previous = best.get(channels)
            if previous is None or payload[0] > previous[0]:
                best[channels] = payload
    for prime in (prime for prime in PRIMES if prime > 128):
        cost = cost_of(prime)
        snapshot = list(best.items())
        for channels, (product, picked) in snapshot:
            updated = channels + cost
            candidate = product * prime
            previous = best.get(updated)
            if previous is None or candidate > previous[0]:
                best[updated] = (candidate, picked + (prime,))

    winner = None
    for channels, (product, picked) in best.items():
        if product >= target and (winner is None or channels < winner[0]):
            winner = (channels, product, picked)
    check(winner is not None, "no coprime cover for %s at %d bits" % (kind, bits))
    moduli = tuple(sorted(winner[2], reverse=True))
    _audit_cover(kind, moduli, target, winner[0])
    return winner[0], moduli


def _audit_cover(kind, moduli, target, channels):
    product = 1
    counted = 0
    for index, modulus in enumerate(moduli):
        check(2 <= modulus <= MODULUS_LIMIT, "modulus out of range")
        counted += channel_cost(kind, modulus)
        product *= modulus
        for other in moduli[index + 1:]:
            check(math.gcd(modulus, other) == 1, "moduli share a factor")
    check(counted == channels, "channel recount drifted")
    check(product >= target, "cover misses the redundant product")


def hamilton(left, right):
    a0, a1, a2, a3 = left
    b0, b1, b2, b3 = right
    return (
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    )


def hamilton_multiplies(left, right):
    count = 0

    def prod(left_term, right_term):
        nonlocal count
        count += 1
        return left_term * right_term

    a0, a1, a2, a3 = left
    b0, b1, b2, b3 = right
    result = (
        prod(a0, b0) - prod(a1, b1) - prod(a2, b2) - prod(a3, b3),
        prod(a0, b1) + prod(a1, b0) + prod(a2, b3) - prod(a3, b2),
        prod(a0, b2) - prod(a1, b3) + prod(a2, b0) + prod(a3, b1),
        prod(a0, b3) + prod(a1, b2) - prod(a2, b1) + prod(a3, b0),
    )
    return result, count


def uniform_parity(value):
    return all((component & 1) == (value[0] & 1) for component in value)


def hurwitz_mul(left, right):
    check(uniform_parity(left) and uniform_parity(right), "Hurwitz parity")
    raw = hamilton(left, right)
    check(all(component % 2 == 0 for component in raw), "Hurwitz product not integral")
    product = tuple(component // 2 for component in raw)
    check(uniform_parity(product), "Hurwitz product parity")
    return product


def hurwitz_norm(value):
    check(uniform_parity(value), "Hurwitz parity")
    total = sum(component * component for component in value)
    check(total % 4 == 0, "Hurwitz norm denominator")
    return total // 4


def eight_multiply(left, right):
    """Hamilton product with 8 multiplications, then an exact shift."""
    count = 0

    def prod(left_term, right_term):
        nonlocal count
        count += 1
        return left_term * right_term

    sums_right = (
        right[0] + right[1] + right[2] + right[3],
        right[0] - right[1] + right[2] - right[3],
        right[0] + right[1] - right[2] - right[3],
        right[0] - right[1] - right[2] + right[3],
    )
    sums_left = (
        left[0] + left[1] + left[2] + left[3],
        left[0] - left[1] + left[2] - left[3],
        left[0] + left[1] - left[2] - left[3],
        left[0] - left[1] - left[2] + left[3],
    )
    diagonal = tuple(prod(sums_right[index], sums_left[index]) for index in range(4))
    mixed = (
        diagonal[0] + diagonal[1] + diagonal[2] + diagonal[3],
        diagonal[0] - diagonal[1] + diagonal[2] - diagonal[3],
        diagonal[0] + diagonal[1] - diagonal[2] - diagonal[3],
        diagonal[0] - diagonal[1] - diagonal[2] + diagonal[3],
    )
    sparse = (
        prod(right[0], left[0]),
        prod(right[2], left[3]),
        prod(right[3], left[1]),
        prod(right[1], left[2]),
    )
    check(all(term % 4 == 0 for term in mixed), "Hadamard block is divisible by 4")
    adjusted = tuple(mixed[index] // 4 - 2 * sparse[index] for index in range(4))
    return (-adjusted[0], adjusted[1], adjusted[2], adjusted[3]), count


def _dot(left, right):
    return left[0] * right[0] + left[1] * right[1] + left[2] * right[2]


def _add(left, right):
    return (left[0] + right[0], left[1] + right[1], left[2] + right[2])


def zorn_mul(left, right):
    """Zorn vector-matrix product. 32 scalar products, norm a*b - u·v."""
    count = 0

    def prod(left_term, right_term):
        nonlocal count
        count += 1
        return left_term * right_term

    def dot(left_vector, right_vector):
        return (
            prod(left_vector[0], right_vector[0])
            + prod(left_vector[1], right_vector[1])
            + prod(left_vector[2], right_vector[2])
        )

    def cross(left_vector, right_vector):
        return (
            prod(left_vector[1], right_vector[2]) - prod(left_vector[2], right_vector[1]),
            prod(left_vector[2], right_vector[0]) - prod(left_vector[0], right_vector[2]),
            prod(left_vector[0], right_vector[1]) - prod(left_vector[1], right_vector[0]),
        )

    def scale(factor, vector):
        return (prod(factor, vector[0]), prod(factor, vector[1]), prod(factor, vector[2]))

    real_left, up_left, down_left, real_right = left
    real_a, up_right, down_right, real_b = right
    top = prod(real_left, real_a) + dot(up_left, down_right)
    bottom = prod(real_right, real_b) + dot(down_left, up_right)
    crossed = cross(down_left, down_right)
    up = _add(
        _add(scale(real_left, up_right), scale(real_b, up_left)),
        (-crossed[0], -crossed[1], -crossed[2]),
    )
    down = _add(
        _add(scale(real_a, down_left), scale(real_right, down_right)),
        cross(up_left, up_right),
    )
    return (top, up, down, bottom), count


def zorn_norm(value):
    real_left, up, down, real_right = value
    return real_left * real_right - _dot(up, down)


def zorn_reduce(value, modulus):
    real_left, up, down, real_right = value
    return (
        real_left % modulus,
        tuple(component % modulus for component in up),
        tuple(component % modulus for component in down),
        real_right % modulus,
    )


def zorn_mod2_census():
    norm_zero = 0
    square_zero = 0
    total = 0
    for bits in range(256):
        element = _zorn_unpack(bits)
        total += 1
        if zorn_norm(element) % 2 == 0:
            norm_zero += 1
        square, _count = zorn_mul(element, element)
        reduced = zorn_reduce(square, 2)
        if reduced == (0, (0, 0, 0), (0, 0, 0), 0):
            square_zero += 1
    return total, norm_zero, square_zero


def _zorn_unpack(bits):
    up = ((bits >> 2) & 1, (bits >> 3) & 1, (bits >> 4) & 1)
    down = ((bits >> 5) & 1, (bits >> 6) & 1, (bits >> 7) & 1)
    return (bits & 1, up, down, (bits >> 1) & 1)


def lipschitz_square_zero_mod2():
    square_zero = 0
    total = 0
    for a0 in (0, 1):
        for a1 in (0, 1):
            for a2 in (0, 1):
                for a3 in (0, 1):
                    total += 1
                    value = (a0, a1, a2, a3)
                    square = hamilton(value, value)
                    if all(component % 2 == 0 for component in square):
                        square_zero += 1
    return square_zero, total


def certify_lines():
    lines = []
    gaussian_channels, gaussian_moduli = channel_plan("gaussian", 180)
    check(gaussian_channels == 58, "Gaussian 180-bit cover is not 58 channels")
    check(
        gaussian_moduli == tuple(sorted((modulus for modulus, _kind in GAUSSIAN_180), reverse=True)),
        "Gaussian 180-bit cover is not the shipped table",
    )
    eisenstein_channels, eisenstein_moduli = channel_plan("eisenstein", 180)
    check(eisenstein_channels == 57, "Eisenstein 180-bit cover is not 57 channels")
    check(eisenstein_moduli == EISENSTEIN_180, "Eisenstein 180-bit witness changed")
    split_count = sum(1 for modulus in eisenstein_moduli if eisenstein_split(modulus))
    inert_count = len(eisenstein_moduli) - split_count
    check(split_count == 21 and inert_count == 5, "Eisenstein 180-bit shape")
    wide_channels, _wide_moduli = channel_plan("gaussian", 256)
    check(wide_channels == 88, "Gaussian 256-bit minimum changed")

    omega = (1, 1, 1, 1)
    check(hurwitz_mul(omega, omega) == (-1, 1, 1, 1), "Hurwitz unit square")
    wide_left = ((1 << 100) + 1, -1, 5, -3)
    wide_right = (1, 1, 1, 1)
    naive, naive_count = hamilton_multiplies(wide_left, wide_right)
    fused, fused_count = eight_multiply(wide_left, wide_right)
    check(naive == hamilton(wide_left, wide_right), "counted Hamilton product drifted")
    check(fused == naive, "8-product Hamilton disagrees")
    check(naive_count == 16 and fused_count == 8, "Hurwitz multiply counts")
    check(hurwitz_mul(wide_left, wide_right) == tuple(term // 2 for term in fused), "Hurwitz shift")
    check(
        hurwitz_norm(hurwitz_mul(wide_left, wide_right))
        == hurwitz_norm(wide_left) * hurwitz_norm(wide_right),
        "Hurwitz norm",
    )
    square_zero, lipschitz_total = lipschitz_square_zero_mod2()
    check(square_zero == 8 and lipschitz_total == 16, "mod-2 quaternion squares")

    left = ((1 << 100) + 3, (257, -4, 5), (7, 8, 9), (1 << 40) - 2)
    right = (11, (13, 17, 19), (769, -1, 2), 23)
    full, zorn_count = zorn_mul(left, right)
    wrapped, wrapped_count = zorn_mul(zorn_reduce(left, 256), zorn_reduce(right, 256))
    check(zorn_count == 32 and wrapped_count == 32, "Zorn multiply count")
    check(zorn_reduce(full, 256) == zorn_reduce(wrapped, 256), "mod-256 wrap")
    check(zorn_norm(full) == zorn_norm(left) * zorn_norm(right), "Zorn norm")
    spilled = False
    top, up, down, bottom = full
    for component in (top, bottom, *up, *down):
        if component < 0 or component > 255:
            spilled = True
    check(spilled, "wrap fixture stayed inside one byte")
    total, norm_zero, zorn_squares = zorn_mod2_census()
    check(total == 256 and norm_zero == 136 and zorn_squares == 64, "mod-2 Zorn census")
    unit_a = (0, (1, 0, 0), (0, 0, 0), 0)
    unit_b = (0, (0, 0, 0), (1, 0, 0), 0)
    unit_c = (0, (0, 1, 0), (0, 0, 0), 0)
    left_assoc, _count = zorn_mul(unit_a, zorn_mul(unit_b, unit_c)[0])
    right_assoc, _count = zorn_mul(zorn_mul(unit_a, unit_b)[0], unit_c)
    check(left_assoc != right_assoc, "Zorn product was associative")
    norm_failures = 0
    for bits_left in range(256):
        element = _zorn_unpack(bits_left)
        for bits_right in range(256):
            other = _zorn_unpack(bits_right)
            product, _count = zorn_mul(element, other)
            if zorn_norm(product) % 2 != (zorn_norm(element) * zorn_norm(other)) % 2:
                norm_failures += 1
    check(norm_failures == 0, "mod-2 Zorn norm")

    lines.append("gaussian_180_dp_channels 58")
    lines.append("gaussian_180_dp_matches_shipped_table 1")
    lines.append("eisenstein_180_channels 57")
    lines.append("eisenstein_180_split 21")
    lines.append("eisenstein_180_inert 5")
    lines.append("gaussian_256_dp_channels 88")
    lines.append("hurwitz_multiplies 8")
    lines.append("hurwitz_naive_multiplies 16")
    lines.append("hurwitz_matches_hamilton 1")
    lines.append("lipschitz_mod2_square_zero 8")
    lines.append("lipschitz_mod2_total 16")
    lines.append("zorn_multiplies 32")
    lines.append("zorn_naive_multiplies 64")
    lines.append("zorn_mod256_wrap_matches 1")
    lines.append("zorn_mod2_elements 256")
    lines.append("zorn_mod2_norm_zero 136")
    lines.append("zorn_mod2_square_zero 64")
    lines.append("zorn_nonassociative 1")
    lines.append("zorn_mod2_norm_failures 0")
    return lines


def main():
    print("\n".join(certify_lines()))
    print("ALGEBRAIC_REFERENCE_PASS")


if __name__ == "__main__":
    main()
