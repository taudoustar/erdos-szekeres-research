import TurnStrips
/-!
# The first split with one unit of excess
Numerical part of 首块两侧多一层.md, Lean 4.24 with Std.
Twin.pas a b is the binomial coefficient (a+b choose a).
-/
namespace OneOverlap
open Twin

variable {i j u v d h r a b e : Nat}

theorem positive (i j : Nat) : 1 ≤ pas i j := by
  have x := pas_up i (show 0 ≤ j by omega)
  rw [pas_zero] at x
  exact x

theorem left_up (h : a ≤ b) (i : Nat) : pas a i ≤ pas b i := by
  rw [pas_sym a, pas_sym b]
  exact pas_up _ h

theorem pas_one (i : Nat) : pas i 1 = i+1 := by
  induction i with
  | zero => rw [pas_sym, pas_zero]
  | succ i ih => rw [pas_step, ih, pas_zero]

theorem inc (i j : Nat) : pas (i+1) j + 1 ≤ pas (i+1) (j+1) := by
  rw [pas_step]
  have h := positive i (j+1)
  omega

/-- D d i is the deficit on the i-th shortening, evaluated d levels
above its current rank r+1-i. The first entry at d=0 may have a separate
deficit u, for example its deficit in the triangular bound. -/
structure Deficits (r u : Nat) where
  D : Nat → Nat → Nat
  init : u ≤ D 0 0
  diag : ∀ i, 0 < i → i ≤ r → 1 ≤ D 0 i
  bottom : ∀ d, D 0 r ≤ D d r
  step : ∀ d i, i < r → D d i + D (d+1) (i+1) ≤ D (d+1) i

theorem propagate (A : Deficits r u) (i j d : Nat) (hi : i+j=r) :
    pas d j + A.D 0 i ≤ A.D d i + 1 := by
  induction j generalizing i d with
  | zero =>
    rw [pas_zero, show i=r by omega]
    have t := A.bottom d
    omega
  | succ j ih =>
    induction d with
    | zero => rw [pas_sym, pas_zero]; omega
    | succ d hd =>
      have t := A.step d i (by omega)
      have p := ih (i+1) (d+1) (by omega)
      have h := A.diag (i+1) (by omega) (by omega)
      rw [pas_step]
      omega

theorem arm (A : Deficits r u) (d : Nat) :
    pas r d + u ≤ A.D d 0 + 1 := by
  have z := propagate A 0 r d (by omega)
  rw [pas_sym] at z
  have := A.init
  omega

/-- Both sides have ranks at least two. In the notes, p=a+2, q=b+2,
m=a+b+3. For q=2 the first-order bound charges the last unit. -/
structure Cost (a b e u : Nat) : Prop where
  max : e ≤ pas a (b+1)
  unit : b = 0 → e ≤ a + u

theorem missing (H : Cost a b e u) :
    e + 2 ≤ pas (a+1) (b+1) + u := by
  have he := H.max
  rw [pas_step]
  cases b with
  | zero =>
    have z := H.unit rfl
    rw [pas_one, pas_zero]
    omega
  | succ b =>
    have z := left_up (show 1 ≤ a+1 by omega) (b+1)
    rw [pas_sym 1, pas_one] at z
    omega

theorem missing_side (H : Cost a b e u)
    (side : pas (a+1) (b+1) + u ≤ d + 1) : e+1 ≤ d := by
  have := missing H
  omega

/-- Numerical bound for the case where the second block has length x,
and its opposite side has rank less than x. -/
theorem low (H : Cost a b e u) :
    e+1 ≤ pas (a+1+1) (b+1) ∧ e+1 ≤ pas (b+1+1) (a+1) := by
  have he := H.max
  have t := left_up (show a ≤ a+1 by omega) (b+1)
  have v := positive (a+1+1) b
  have z := inc a (b+1)
  rw [pas_step (i:=a+1), pas_sym (b+1+1)]
  omega

/-- Put x=i+2, y=j+2, with x the length of the second block.
The loss at this block is at least the difference between
pas (i+1) (j+1+1) and pas (i+1) (m-max(x,y)). -/
theorem large (ij : j ≤ i) (ip : 0 < i) :
    pas i (j+1) + 1 + pas (i+1) (j+1) ≤ pas (i+1) (j+1+1) ∧
    pas (i+1) j + 1 + pas (i+1) (j+1) ≤ pas (i+1) (j+1+1) := by
  have t := pas_offset 1 ij
  rw [pas_sym (j+1)] at t
  have v := inc (i-1) (j+1)
  rw [show i-1+1=i by omega] at v
  rw [pas_step (i:=i) (j:=j+1)]
  omega

theorem small (ij : i < j) (ip : 0 < i) :
    pas i (j+1) + 1 + pas (i+1) (i+1) ≤ pas (i+1) (j+1+1) ∧
    pas (i+1) j + 1 + pas (i+1) (i+1) ≤ pas (i+1) (j+1+1) := by
  have h := pas_offset 1 (show i ≤ j by omega)
  rw [pas_sym (j+1) i] at h
  have t := pas_up i (show i+1 ≤ j+1 by omega)
  have v := inc (i-1) (j+1)
  rw [show i-1+1=i by omega] at v
  have w : pas (i+1) (i+1) = pas i (i+1)+pas i (i+1) := by
    rw [pas_step,pas_sym (i+1) i]
  have g := pas_step (i:=i) (j:=j+1)
  have k := pas_step (i:=i) (j:=j)
  omega

theorem high (H : Cost i j e u ∨ Cost j i e u) (vi : v ≤ i+1) (vj : v ≤ j+1)
    (charge : pas (i+1) (j+1+1) + u ≤ d + pas (i+1) v) : e+1 ≤ d := by
  cases i with
  | zero =>
    have h := pas_up 1 vi
    rw [pas_one] at h
    rw [show 0+1=1 by rfl,pas_sym 1 (j+1+1), pas_one] at charge
    rcases H with hz|hz
    · cases j with
      | zero =>
        have := hz.unit rfl
        omega
      | succ j =>
        have t := hz.max
        rw [pas_sym 0, pas_zero] at t
        omega
    · have := hz.unit rfl
      omega
  | succ i =>
    have z : e ≤ pas (i+1) (j+1) ∨ e ≤ pas (i+1+1) j := by
      rcases H with hz|hz
      · exact .inl hz.max
      · rw [pas_sym (i+1+1) j]
        exact .inr hz.max
    by_cases h : j ≤ i+1
    · have t := large h (by omega)
      have g := pas_up (i+1+1) vj
      omega
    · have t := small (show i+1 < j by omega) (by omega)
      have g := pas_up (i+1+1) vi
      omega

def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + n+1

/-- With q=2 and p=a+2 the excess e is the first length itself.
The triangle bound on the entire system supplies the possible missing unit. -/
theorem last_unit (a e z u : Nat) (he : e ≤ a+1)
    (all : z+e ≤ tri (a+2+1)) (localGap : tri (a+2) + tri 2 ≤ z+u) :
    Cost a 0 e u := by
  constructor
  · rw [pas_one]
    exact he
  · intro _
    rw [tri] at all
    have g : tri 2 = 3 := rfl
    omega

end OneOverlap
