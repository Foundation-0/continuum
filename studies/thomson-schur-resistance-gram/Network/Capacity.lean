import Init
namespace Network

def capacity (d p q : Nat) : Prop := q * d^d = p * (4*(d-1)^(d-1))
def bounds (d p q : Nat) : Prop := d*q < 2*p ∧ 4*p < 3*d*q

theorem capacityTwo : capacity 2 1 1 ∧ 2*1 = (2:Nat)*1 ∧ 4*1 < (3:Nat)*2*1 := by
  unfold capacity
  decide +kernel

theorem capacity3 : capacity 3 27 16 ∧
    bounds 3 27 16 ∧
    1*16 < 27*1 := by
  unfold capacity bounds
  decide +kernel

theorem capacity4 : capacity 4 64 27 ∧
    bounds 4 64 27 ∧
    27*27 < 64*16 := by
  unfold capacity bounds
  decide +kernel

theorem capacity5 : capacity 5 3125 1024 ∧
    bounds 5 3125 1024 ∧
    64*1024 < 3125*27 := by
  unfold capacity bounds
  decide +kernel

theorem capacity6 : capacity 6 11664 3125 ∧
    bounds 6 11664 3125 ∧
    3125*3125 < 11664*1024 := by
  unfold capacity bounds
  decide +kernel

theorem capacity7 : capacity 7 823543 186624 ∧
    bounds 7 823543 186624 ∧
    11664*186624 < 823543*3125 := by
  unfold capacity bounds
  decide +kernel

theorem capacity8 : capacity 8 4194304 823543 ∧
    bounds 8 4194304 823543 ∧
    823543*823543 < 4194304*186624 := by
  unfold capacity bounds
  decide +kernel

theorem capacity9 : capacity 9 387420489 67108864 ∧
    bounds 9 387420489 67108864 ∧
    4194304*67108864 < 387420489*823543 := by
  unfold capacity bounds
  decide +kernel

theorem capacity10 : capacity 10 2500000000 387420489 ∧
    bounds 10 2500000000 387420489 ∧
    387420489*387420489 < 2500000000*67108864 := by
  unfold capacity bounds
  decide +kernel

theorem capacity11 : capacity 11 285311670611 40000000000 ∧
    bounds 11 285311670611 40000000000 ∧
    2500000000*40000000000 < 285311670611*387420489 := by
  unfold capacity bounds
  decide +kernel

theorem capacity12 : capacity 12 2229025112064 285311670611 ∧
    bounds 12 2229025112064 285311670611 ∧
    285311670611*285311670611 < 2229025112064*40000000000 := by
  unfold capacity bounds
  decide +kernel
end Network
