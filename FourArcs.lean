import Std
/-!
  Numerical deductions for 圆弧上的六次分割.md (Lean 4.24, Std).
  The order argument and the unbounded prefix search are separate.
-/
namespace FourArcs

def B (r : Nat) : Nat :=
  if r = 0 then 0 else if r = 1 then 1 else if r = 2 then 3 else 4 * r - 6

theorem bounds (r : Nat) :
    (r = 0 ∧ B r = 0) ∨ (r = 1 ∧ B r = 1) ∨ (r = 2 ∧ B r = 3) ∨
    (3 ≤ r ∧ B r + 6 = 4 * r) := by
  by_cases e0 : r = 0
  · simp [e0, B]
  by_cases e1 : r = 1
  · simp [e1, B]
  by_cases e2 : r = 2
  · simp [e2, B]
  simp [B, e0, e1, e2]
  omega

variable {r x v p q g f w : Nat}
set_option maxHeartbeats 2000000 in
theorem split4 (h : 1 ≤ v) (hv : v ≤ min 4 x) (hx : x ≤ r)
    (gp : p ≤ r-1) (gs : p ≤ x+3-v) (fq : q ≤ r-x-1)
    (G : g ≤ B p) (F : f ≤ B q) :
    v+g+f ≤ B r ∧
    (v+g+f = B r →
      (x=r ∧ v=min 4 r) ∨
      (4 ≤ r ∧ x+3=r ∧ v=1 ∧ p=r-1 ∧ q=2 ∧ g=B p ∧ f=B q)) := by
  rcases bounds r with h1|h1|h1|h1 <;>
    rcases bounds p with h2|h2|h2|h2 <;>
    rcases bounds q with h3|h3|h3|h3 <;> omega

theorem largeHead (hr : 5 ≤ r) (hx : x=r-1) (hv : v=min 4 x)
    (hp : p ≤ x+3-v) (hrest : w ≤ B p) : 1+v+w < B r := by
  have := bounds r
  have := bounds p
  omega

theorem smallHead (hr : 4 ≤ r) (hs : x=2) (hv : v=2)
    (hp : p ≤ x+3-v) (hrest : w ≤ B p) :
    1+v+w < B r := by
  have := bounds r
  have := bounds p
  omega

theorem length (hm : 9 ≤ r) (h : B r < w) (hc : w ≤ 4*x) : 8 ≤ x := by
  have := bounds r
  omega

theorem transition (hs : 1 ≤ x) (hp : x ≤ p+1) (hr : p < r)
    (h : v = min x (4+x-p-1)) (hv : 0 < v) :
    1 ≤ v ∧ v ≤ min 4 x ∧ x ≤ r ∧ p ≤ x+3-v := by omega

theorem singleton (h : w ≤ B r) (he : w=B r → x=r) (hm : x < r) :
    w < B r := by omega

end FourArcs
