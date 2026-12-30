import Pressure
/-!
  Scalar inequalities used in 加长后的区间与块长差额.md.
  Projection and identification of the all-G witness are in the article.
-/
open Twin Pressure
namespace StrongArcs
variable {r b t c x v p l w i : Nat}
def band (t r : Nat) := total r (fun j => min t (j+1))

theorem stepB (t r : Nat) : band t (r+1) = band t r + min t (r+1) := rfl

theorem up (h : b ≤ r) : band t b ≤ band t r := widen h

theorem identity (t r : Nat) : band t r + tri (r-t) = tri r := by
  induction r with
  | zero => simp [tri,band]
  | succ r ih =>
    rw [stepB]
    have tr : tri (r+1) = tri r + (r+1) := rfl
    by_cases h : r < t
    · rw [show r+1-t=0 by omega, show r-t=0 by omega] at *
      omega
    have e : tri (r+1-t) = tri (r-t)+(r-t+1) := by
      rw [show r+1-t=r-t+1 by omega]
      rfl
    omega

def price (t x b : Nat) := if b<x then band t x - band t b else min x (t+x-b)
def extra (t x v : Nat) := if (0 < v ∧ v < min t x) then 1 else 0

theorem gain (hx : x ≤ p+1) (hb : b ≤ p) (h : v = min x (t+x-(p+1))) :
    v + extra t x v ≤ price t x b := by
  unfold price
  split
  · have h1 := up (t:=t) (r:=x-1) (b:=b) (by omega)
    have h2 := stepB t (x-1)
    rw [show x-1+1=x by omega] at h2
    unfold extra
    split <;> omega
  · unfold extra
    split <;> omega

theorem overlap (h : r ≥ x + 1 + b) (e : l ≤ p + b + 1 - r)
    (hx : x ≤ p) :
    price t x p ≤ min x (t-l) := by
  simp only [price, if_neg (by omega : ¬ p < x)]
  omega

theorem marked (h : i < r-c) (hc : t ≤ c) (hs : x ≤ c)
    (hp : r ≤ p+1+i) (hv : v = min x (t+x-(p+1))) (pos : 0 < v) :
    extra t x v = 1 := by
  unfold extra
  split <;> omega

theorem columnLoss (d : Nat) : total d (fun i => d-i) = tri d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have e : total d (fun i => d+1-i) = total d (fun i => d-i) + total d (fun _ => 1) := by
      rw [← splitSum]
      exact Twin.congr fun i hi => by omega
    have one (n : Nat) : total n (fun _ => 1) = n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [step, ih]
    rw [step,e,one,ih]
    change _ = tri d + (d+1)
    omega

theorem pay (s p v : Row) (h : ∀ i, i<r-t →
    r ≤ p i + 1 + i ∧ v i + (p i+1-t) = s i) :
    tri (r-t) ≤ total (r-t) (fun i => s i - v i) := by
  rw [← columnLoss]
  refine mono ?_
  intro i hi
  have := h i hi
  omega

theorem below (hc : c ≤ r) (hr : 1 ≤ r) (h : w ≤ band t (r-1)) :
    w + min t (r-c) ≤ band t r := by
  have := stepB t (r-1)
  rw [show r-1+1=r by omega] at this
  omega

theorem low (cap : x + (r-c) ≤ tri r) (loss : w + tri (r-t) ≤ x) :
    w + min t (r-c) ≤ band t r := by
  have := identity t r
  omega

theorem high (deficit : w + (r-c) ≤ band t r) :
    w + min t (r-c) ≤ band t r := by omega

end StrongArcs
