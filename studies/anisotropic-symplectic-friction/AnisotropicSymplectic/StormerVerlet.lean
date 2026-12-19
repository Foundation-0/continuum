import AnisotropicSymplectic.Rational

namespace Mechanics
open Scalar
variable {A : Type} [Scalar A]

abbrev State (A : Type) := A × A
def nonzero (s : State A) := s.1 ≠ 0 ∨ s.2 ≠ 0
def energy (k : A) (s : State A) := s.2*s.2 + k*(s.1*s.1)
def form (s u : State A) := s.1*u.2 + -(s.2*u.1)
def flip (s : State A) : State A := (s.1,-s.2)
def advance (f : State A → State A) (s : State A) : Nat → State A
  | 0 => s
  | n+1 => f (advance f s n)

theorem energyZero (k : A) : energy k (0,0) = 0 := by
  change 0*0 + k*(0*0) = 0
  rw [mz, mz, az]

theorem energyAxis (k : A) : energy k (1,0) = k := by
  change 0*0 + k*(1*1) = k
  rw [mz, mo, mo, za]

theorem energyPos {k : A} {s : State A} (hk : Pos k) (hs : nonzero s) :
    Pos (energy k s) := by
  unfold energy
  rcases sign s.1 with e | p | p
  · rw [e, mz, mz, az]
    exact squarePos (hs.resolve_left (fun n => n e))
  all_goals
    have q : s.1 ≠ 0 := by
      intro e
      rw [e] at p
      first | exact empty p | rw [nz] at p; exact empty p
    have u := times hk (squarePos q)
    rcases sign s.2 with e | r | r
    · rw [e, mz, za]; exact u
    · exact plus (times r r) u
    · rw [← squareNeg s.2]; exact plus (times r r) u

theorem energyDefinite (k : A) :
    (∀ s : State A, nonzero s → Pos (energy k s)) ↔ Pos k := by
  constructor
  · intro h
    have p := h (1,0) (.inl (neZero unit))
    rw [energyAxis] at p
    exact p
  · exact fun h _ hs => energyPos h hs

def rotor (a h k : A) (s : State A) : State A :=
  (a*s.1+h*s.2, a*s.2 + -(h*k*s.1))
def scale (a h k : A) := a*a + h*h*k

theorem rotorArea (a h k : A) (s u : State A) :
    form (rotor a h k s) (rotor a h k u) = scale a h k * form s u := by
  unfold form rotor scale
  dsimp only
  polynomial

theorem rotorEnergy (a h k : A) (s : State A) :
    energy k (rotor a h k s) = scale a h k * energy k s := by
  unfold energy rotor scale
  dsimp only
  polynomial

theorem rotorInverse (a h k : A) (s : State A) :
    rotor a (-h) k (rotor a h k s) = (scale a h k*s.1, scale a h k*s.2) := by
  unfold rotor scale
  dsimp only
  apply Prod.ext <;> dsimp only <;> polynomial

theorem flipRotor (a h k : A) (s : State A) :
    flip (rotor a h k (flip s)) = rotor a (-h) k s := by
  unfold flip rotor
  dsimp only
  apply Prod.ext <;> dsimp only <;> polynomial

/-- t is the half-step, k the physical stiffness. -/
def kick (t k : A) (s : State A) : State A := (s.1, s.2 + -(t*k*s.1))
def drift (h : A) (s : State A) : State A := (s.1+h*s.2,s.2)
def verlet (t k : A) (s : State A) := kick t k (drift (t+t) (kick t k s))
def diagonal (t k : A) := 1 + -((t+t)*t*k)
def stiffness (t k : A) := k*(1 + -(t*t*k))
def shadow (t k : A) := energy (stiffness t k)

theorem kickUndo (t k : A) (s : State A) : kick (-t) k (kick t k s) = s := by
  unfold kick
  dsimp only
  rw [nm, nm, nn, cancel]

theorem driftUndo (h : A) (s : State A) : drift (-h) (drift h s) = s := by
  unfold drift
  dsimp only
  rw [nm, aa, an, az]

theorem verletMatrix (t k : A) (s : State A) :
    verlet t k s = rotor (diagonal t k) (t+t) (stiffness t k) s := by
  unfold verlet kick drift rotor diagonal stiffness
  dsimp only
  apply Prod.ext <;> dsimp only <;> polynomial

theorem determinantOne (t k : A) :
    scale (diagonal t k) (t+t) (stiffness t k) = 1 := by
  unfold scale diagonal stiffness
  polynomial

theorem symplectic (t k : A) (s u : State A) :
    form (verlet t k s) (verlet t k u) = form s u := by
  rw [verletMatrix, verletMatrix, rotorArea, determinantOne, om]

theorem reverseTime (t k : A) (s : State A) :
    flip (verlet t k (flip (verlet t k s))) = s := by
  rw [verletMatrix, verletMatrix, flipRotor, rotorInverse, determinantOne, om, om]

theorem negativeStep (t k : A) (s : State A) : verlet (-t) k (verlet t k s) = s := by
  unfold verlet
  rw [kickUndo, ← na, driftUndo, kickUndo]

theorem shadowStep (t k : A) (s : State A) :
    shadow t k (verlet t k s) = shadow t k s := by
  unfold shadow
  rw [verletMatrix, rotorEnergy, determinantOne, om]

theorem shadowAll (t k : A) (s : State A) (n : Nat) :
    shadow t k (advance (verlet t k) s n) = shadow t k s := by
  induction n with
  | zero => rfl
  | succ n ih => exact (shadowStep _ _ _).trans ih

theorem positiveFactor {x y : A} (hx : Pos x) : Pos (x*y) ↔ Pos y := by
  refine ⟨fun p => ?_, times hx⟩
  rcases sign y with e | q | q
  · rw [e, mz] at p; exact False.elim (empty p)
  · exact q
  · have v := plus p (times hx q)
    rw [mn, an] at v
    exact False.elim (empty v)

theorem cutoff (t w : A) (hw : w ≠ 0) :
    (∀ s : State A, nonzero s → Pos (shadow t (w*w) s)) ↔ Pos (1 + -(t*t*(w*w))) :=
  (energyDefinite _).trans (positiveFactor (squarePos hw))

theorem cutoffScale (t k : A) :
    (1+1 : A)*(1+1)*(1 + -(t*t*k)) = (1+1)*(1+1) + -((t+t)*(t+t)*k) := by
  polynomial

theorem boundary {t k : A} (h : t*t*k=1) : stiffness t k = 0 := by
  unfold stiffness
  rw [h, an, mz]

theorem boundaryEnergy {t k : A} (h : t*t*k=1) (s : State A) :
    shadow t k s = s.2*s.2 := by
  unfold shadow energy
  rw [boundary h, zm, az]

theorem boundaryStep {t k : A} (h : t*t*k=1) (s : State A) :
    verlet t k s = (-s.1+(t+t)*s.2,-s.2) := by
  have e : diagonal t k = -1 := by
    unfold diagonal
    rw [rd, rd, h, na, ← aa, an, za]
  rw [verletMatrix, e, boundary h]
  unfold rotor
  rw [nm, nm, om, om, mz, zm, nz, az]

def euler (h k : A) := rotor 1 h k
def factor (h k : A) := 1 + h*h*k
def implicitStep (h k : A) (s u : State A) := euler (-h) k u = s

theorem explicitFormula (h k : A) (s : State A) :
    euler h k s = (s.1+h*s.2,s.2 + -(h*k*s.1)) := by
  unfold euler rotor
  rw [om, om]

theorem explicitEnergy (h k : A) (s : State A) :
    energy k (euler h k s) = factor h k * energy k s := by
  unfold euler factor
  rw [rotorEnergy, scale, mo]

theorem implicitEnergy {h k : A} {s u : State A} (step : implicitStep h k s u) :
    factor h k * energy k u = energy k s := by
  unfold implicitStep at step
  rw [← step, explicitEnergy, factor, factor, squareNeg]

theorem growth {h k e : A} (hh : h ≠ 0) (hk : Pos k) (he : Pos e) :
    Pos (factor h k * e + -e) := by
  unfold factor
  rw [rd, om, ac e, aa, an, az]
  exact times (times (squarePos hh) hk) he

theorem explicitIncrease {h w : A} {s : State A} (hh : h ≠ 0) (hw : w ≠ 0)
    (hs : nonzero s) : Pos (energy (w*w) (euler h (w*w) s) + -energy (w*w) s) := by
  rw [explicitEnergy]
  exact growth hh (squarePos hw) (energyPos (squarePos hw) hs)

theorem implicitDecrease {h w : A} {s u : State A} (hh : h ≠ 0) (hw : w ≠ 0)
    (hs : nonzero s) (step : implicitStep h (w*w) s u) :
    Pos (energy (w*w) s + -energy (w*w) u) := by
  have p := energyPos (squarePos hw) hs
  rw [← implicitEnergy step] at p ⊢
  exact growth hh (squarePos hw)
    ((positiveFactor (plus unit (times (squarePos hh) (squarePos hw)))).mp p)

theorem sharpCutoff (t w : A) (hw : w ≠ 0) :
    (∀ s : State A, nonzero s → Pos (shadow t (w*w) s)) ↔
    Pos ((1+1)*(1+1) + -((t+t)*(t+t)*(w*w))) := by
  rw [← cutoffScale]
  exact (cutoff t w hw).trans (positiveFactor (times (plus unit unit) (plus unit unit))).symm

theorem criticalStep {t w : A} (h : (t+t)*w=1+1) : stiffness t (w*w)=0 := by
  rw [rd] at h
  have e : (t*w + -1)+(t*w + -1)=0 := by
    rw [aa, al (-1), ← aa, h, ← aa, aa 1, an, az, an]
  have z : t*w + -1=0 := by
    rcases sign (t*w + -1) with p | p | p
    · exact p
    · exact False.elim (neZero (plus p p) e)
    · have r := plus p p
      rw [← na, e, nz] at r
      exact False.elim (empty r)
  have u := congrArg (fun a => a+1) z
  change t*w + -1 + 1=0+1 at u
  rw [cancel, za] at u
  apply boundary
  rw [ma, ml t w, ← ma, u, om]

def geometric (r e : A) : Nat → A
  | 0 => e
  | n+1 => r * geometric r e n

theorem explicitAll (h k : A) (s : State A) (n : Nat) :
    energy k (advance (euler h k) s n) = geometric (factor h k) (energy k s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [advance, explicitEnergy, ih, geometric]

theorem implicitAll (h k : A) (s : Nat → State A)
    (steps : ∀ n, implicitStep h k (s n) (s (n+1))) (n : Nat) :
    geometric (factor h k) (energy k (s n)) n = energy k (s 0) := by
  have commute (r e : A) (i : Nat) : r*geometric r e i = geometric r (r*e) i := by
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg (fun a => r*a) ih
  induction n with
  | zero => rfl
  | succ n ih => rw [geometric, commute, implicitEnergy (steps n), ih]

end Mechanics
