import StrongArcs
/-! Scalar consequences in 矩形中的偏序计数.md.
The signed-permutation projection argument is in the text. -/
open Twin StrongArcs
namespace RectOrder

variable {a b c d x y s t p r m n e : Nat}

/-- The portion of the rectangle below a diagonal. -/
def cut (t a b : Nat) := total a (fun j => min b (t-(j+1)))

theorem splitBand (t a b : Nat) :
    band t a + band t b + cut t a b = band t (a+b) := by
  induction a with
  | zero => simp [band,cut]
  | succ a ih =>
    unfold cut at *
    rw [step, stepB, show a+1+b=a+b+1 by omega, stepB]
    omega

theorem price (hc : s+x ≤ b) (hd : b+y ≤ p) :
    min s (t+s-(p+1)) ≤ min s (t-(x+y+1)) := by omega

theorem join (ha : 1 ≤ a) (h : c ≤ cut t a b)
    (g : d ≤ band t (a-1)) (f : e ≤ band t b) :
    c + min t a + d + e ≤ band t (a+b) := by
  have j := stepB t (a-1)
  rw [show a-1+1=a by omega] at j
  have := splitBand t a b
  omega

/-- Count of perfect blocks, decomposed at the first such block. -/
inductive Tally : Nat → Nat → Prop
| empty (r : Nat) : Tally r 0
| node {a r u v : Nat} (pos : 0 < a) (lim : a ≤ r)
    (side : Tally (a-1) u) (other : Tally (r-a-1) v) :
    Tally r (1+u+v)

theorem tally (h : Tally r n) : n ≤ r := by
  induction h <;> omega

theorem first (h : Tally r r) (hr : 0 < r) :
    ∃ u, u+1=r ∧ Tally (r-1) u := by
  generalize he : r = n at h
  cases h with
  | empty => omega
  | @node a r u v pos lim side other =>
    have := tally side
    have := tally other
    have : a = r := by omega
    subst a
    exact ⟨u,by omega, by rw [show 1+u+v=r by omega]; exact side⟩

theorem twoSides (ha : 0 < a) (hm : a < m)
    (g : Tally (a-1) x) (f : Tally (m-a) y)
    (large : m ≤ 1+x+y) :
    x=a-1 ∧ y=m-a ∧ ∃ u, u+1=m-a ∧ Tally (m-a-1) u := by
  have := tally g
  have := tally f
  have hy : y=m-a := by omega
  subst y
  exact ⟨by omega,rfl,first f (by omega)⟩

theorem endpoint (ht : 0 < t) (hm : t < m) (a b : Nat)
    (left : a ≤ t) (right : b ≤ band t (m-2)) :
    a+t+b ≤ band t m := by
  have i := stepB t (m-2)
  have j := stepB t (m-1)
  rw [show m-2+1=m-1 by omega] at i
  rw [show m-1+1=m by omega] at j
  omega

end RectOrder
