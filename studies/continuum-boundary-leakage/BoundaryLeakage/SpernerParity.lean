import BoundaryLeakage.DiscreteIVT

namespace SpernerParity
open DiscreteIVT

abbrev Color := Fin 3
local instance : OfNat Color 0 := ⟨⟨0, by decide⟩⟩
local instance : OfNat Color 1 := ⟨⟨1, by decide⟩⟩
local instance : OfNat Color 2 := ⟨⟨2, by decide⟩⟩
local instance : BEq Color := ⟨fun a b => a.val == b.val⟩
abbrev Coloring := Nat → Nat → Color

structure Sperner (c : Coloring) (n : Nat) : Prop where
  origin : c 0 0 = 0
  east : c n 0 = 1
  north : c 0 n = 2
  bottom : ∀ i, i ≤ n → c i 0 ≠ 2
  left : ∀ j, j ≤ n → c 0 j ≠ 1
  diagonal : ∀ i j, i+j = n → c i j ≠ 0

def door (a b : Color) := (a == 0 && b == 1) || (a == 1 && b == 0)
def doors (a b c : Color) := (door a b).toNat + (door a c).toNat + (door b c).toNat
def rainbow (a b c : Color) := a != b && a != c && b != c
def pan (a b c : Color) := (rainbow a b c).toNat

theorem colors (a : Color) : a = 0 ∨ a = 1 ∨ a = 2 := by
  obtain ⟨_|_|_|k,h⟩ := a
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.zero_le k)))) h)

theorem door_cases (a b c : Color) :
    (doors a b c = 1 ∧ rainbow a b c = true) ∨
    ((doors a b c = 0 ∨ doors a b c = 2) ∧ rainbow a b c = false) := by
  rcases colors a with rfl | rfl | rfl <;>
    rcases colors b with rfl | rfl | rfl <;>
    rcases colors c with rfl | rfl | rfl <;> decide

theorem one_door_iff (a b c : Color) : doors a b c = 1 ↔ rainbow a b c = true := by
  rcases door_cases a b c with ⟨e,h⟩ | ⟨e,h⟩
  · exact ⟨fun _ => h, fun _ => e⟩
  · rcases e with e | e <;> rw [e,h] <;> constructor <;> intro <;> contradiction

theorem nonrainbow_doors {a b c : Color} (h : rainbow a b c = false) :
    doors a b c = 0 ∨ doors a b c = 2 := by
  rcases door_cases a b c with ⟨_,e⟩ | ⟨e,_⟩
  · rw [h] at e; contradiction
  · exact e

theorem triangle_parity (a b c : Color) : parity (pan a b c) = parity (doors a b c) := by
  unfold pan
  rcases door_cases a b c with ⟨e,h⟩ | ⟨e,h⟩
  · rw [e,h]; rfl
  · rcases e with e | e <;> rw [e,h] <;> rfl

theorem bit_parity (a : Bool) : parity a.toNat = a := by cases a <;> rfl

theorem triangle_xor (a b c : Color) :
    parity (pan a b c) = (door a b ^^ (door a c ^^ door b c)) := by
  rw [triangle_parity, doors, parity_add, parity_add, bit_parity, bit_parity, bit_parity,
    Bool.xor_assoc]

theorem no_one {a b : Color} (ha : a ≠ 1) (hb : b ≠ 1) : door a b = false := by
  rcases colors a with rfl | rfl | rfl <;> rcases colors b with rfl | rfl | rfl <;>
    first | rfl | contradiction

theorem no_zero {a b : Color} (ha : a ≠ 0) (hb : b ≠ 0) : door a b = false := by
  rcases colors a with rfl | rfl | rfl <;> rcases colors b with rfl | rfl | rfl <;>
    first | rfl | contradiction

theorem binary_door {a b : Color} (ha : a ≠ 2) (hb : b ≠ 2) :
    (door a b).toNat = edge (a == 1) (b == 1) := by
  rcases colors a with rfl | rfl | rfl <;> rcases colors b with rfl | rfl | rfl <;>
    first | rfl | contradiction

def horizontal (c : Coloring) (j : Nat) : Nat → Nat
  | 0 => 0
  | w+1 => horizontal c j w + (door (c w j) (c (w+1) j)).toNat

def side (c : Coloring) (i j : Nat) := door (c i j) (c i (j+1))
def diag (c : Coloring) (i j : Nat) := door (c (i+1) j) (c i (j+1))
def up (c : Coloring) (i j : Nat) := pan (c i j) (c (i+1) j) (c i (j+1))
def down (c : Coloring) (i j : Nat) := pan (c (i+1) (j+1)) (c i (j+1)) (c (i+1) j)

-- A strip with w+1 bottom edges ends in an unpaired upward triangle.
def strip (c : Coloring) (j : Nat) : Nat → Nat
  | 0 => up c 0 j
  | w+1 => strip c j w + down c w j + up c (w+1) j

def count (c : Coloring) : Nat → Nat → Nat
  | 0, _ => 0
  | w+1, j => strip c j w + count c w (j+1)

def panchromatic (c : Coloring) (n : Nat) := count c n 0

theorem door_symm (a b : Color) : door a b = door b a := by
  rcases colors a with rfl | rfl | rfl <;> rcases colors b with rfl | rfl | rfl <;> rfl

theorem up_parity (c : Coloring) (i j : Nat) :
    parity (up c i j) = (door (c i j) (c (i+1) j) ^^ (side c i j ^^ diag c i j)) :=
  triangle_xor _ _ _

theorem down_parity (c : Coloring) (i j : Nat) :
    parity (down c i j) = (door (c i (j+1)) (c (i+1) (j+1)) ^^
      (side c (i+1) j ^^ diag c i j)) := by
  rw [down, triangle_xor, door_symm, door_symm (c (i+1) (j+1)) (c (i+1) j),
    door_symm (c i (j+1)) (c (i+1) j)]
  rfl

theorem horizontal_parity (c : Coloring) (j w : Nat) :
    parity (horizontal c j (w+1)) =
      (parity (horizontal c j w) ^^ door (c w j) (c (w+1) j)) := by
  rw [horizontal, parity_add, bit_parity]

theorem extend_strip (a b l d t v u e : Bool) :
    (((a ^^ (b ^^ (l ^^ d))) ^^ (t ^^ (v ^^ d))) ^^ (u ^^ (v ^^ e))) =
      ((a ^^ u) ^^ ((b ^^ t) ^^ (l ^^ e))) := by
  cases a <;> cases b <;> cases l <;> cases d <;> cases t <;> cases v <;>
    cases u <;> cases e <;> rfl

theorem strip_parity (c : Coloring) (j w : Nat) :
    parity (strip c j w) = (parity (horizontal c j (w+1)) ^^
      (parity (horizontal c (j+1) w) ^^ (side c 0 j ^^ diag c w j))) := by
  induction w with
  | zero =>
    rw [strip, up_parity, horizontal_parity]
    change _ = ((false ^^ _) ^^ (false ^^ _))
    rw [Bool.false_xor, Bool.false_xor]
  | succ w ih =>
    rw [strip, parity_add, parity_add, ih, down_parity, up_parity,
      horizontal_parity c j (w+1), horizontal_parity c (j+1) w, extend_strip]

variable {c : Coloring} {n : Nat}

theorem left_closed (s : Sperner c n) {j : Nat} (h : j+1 ≤ n) : side c 0 j = false :=
  no_one (s.left j (Nat.le_of_lt h)) (s.left _ h)

theorem diagonal_closed (s : Sperner c n) {w j : Nat} (h : w+1+j = n) :
    diag c w j = false :=
  no_zero (s.diagonal _ _ h) (s.diagonal _ _ (by rw [Nat.succ_add] at h; exact h))

theorem strip_boundary (s : Sperner c n) {w j : Nat} (h : w+1+j = n) :
    parity (strip c j w) =
      (parity (horizontal c j (w+1)) ^^ parity (horizontal c (j+1) w)) := by
  have hj : j+1 ≤ n := by rw [← h, Nat.succ_add]; exact Nat.succ_le_succ (Nat.le_add_left _ _)
  rw [strip_parity, left_closed s hj, diagonal_closed s h, Bool.xor_self, Bool.xor_false]

theorem grid_parity (s : Sperner c n) {w j : Nat} (h : w+j = n) :
    parity (count c w j) = parity (horizontal c j w) := by
  induction w generalizing j with
  | zero => rfl
  | succ w ih =>
    rw [count, parity_add, strip_boundary s h, ih (j := j+1) (by rw [Nat.succ_add] at h; exact h),
      Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

def bottomLabel (c : Coloring) (i : Nat) := c i 0 == 1

theorem bottom_count (s : Sperner c n) {w : Nat} (h : w ≤ n) :
    horizontal c 0 w = transitions (bottomLabel c) w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have e := Nat.le_of_lt h
    rw [horizontal, transitions, ih e, binary_door (s.bottom _ e) (s.bottom _ h)]
    rfl

theorem bottom_odd (s : Sperner c n) : horizontal c 0 n % 2 = 1 := by
  rw [bottom_count s (Nat.le_refl n)]
  apply boundary_transitions_odd
  unfold bottomLabel
  rw [s.origin, s.east]
  decide

theorem sperner_panchromatic_odd (s : Sperner c n) : panchromatic c n % 2 = 1 := by
  rw [panchromatic, mod_two, grid_parity s (Nat.add_zero n), ← mod_two]
  exact bottom_odd s

theorem sperner_positive (s : Sperner c n) : 0 < panchromatic c n :=
  odd_positive (sperner_panchromatic_odd s)

def broken (i j : Nat) : Color :=
  if i+j = 0 then 0 else if i = 2 then 1 else 2

theorem broken_corners : broken 0 0 = 0 ∧ broken 2 0 = 1 ∧ broken 0 2 = 2 := by decide

theorem broken_left (j : Nat) : broken 0 j ≠ 1 := by
  unfold broken; rw [Nat.zero_add]; cases j
  · decide
  · exact (by decide : (2 : Color) ≠ 1)

theorem broken_diagonal (i j : Nat) (h : i+j = 2) : broken i j ≠ 0 := by
  unfold broken
  rw [h]
  by_cases e : i = 2
  · rw [ite_eq_left e]; decide
  · rw [ite_eq_right e]; decide

theorem broken_boundary_zero_panchromatic :
    broken 1 0 = 2 ∧ ¬ Sperner broken 2 ∧ panchromatic broken 2 = 0 :=
  ⟨rfl, fun s => s.bottom 1 (by decide) rfl, rfl⟩

end SpernerParity
