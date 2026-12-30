import ShortLoss
import TwoSides
/-! Boundary estimates for the case M = t+6. -/
open Pressure
open Twin (step total)
namespace SixLayers
variable {a b v t x y m n r z s : Nat}

theorem large (ht : 4 ≤ t) (ha : 5 ≤ a) (hb : 5 ≤ b)
    (ham : a ≤ t+6) (hbm : b ≤ t+6) (hv : 7+v ≤ a+b) :
    21+v ≤ area a b (t+6) := by
  have first : 25+(b-5) ≤ area 5 b (t+6) := by
    have lb : 5*b ≤ area 5 b (t+6) + 10 := by
      simp only [area, total]
      omega
    by_cases g : b ≤ t+2
    · simp only [area, total]; omega
    · by_cases h : b ≤ 7
      · simp only [area, total]; omega
      · omega
  have := TwoSides.up ha (Nat.le_refl b) (Nat.le_refl (t+6)) ham (by omega)
  omega

theorem root (ht : 4 ≤ t) (hv : 1 ≤ v) (hvt : v ≤ t)
    (ha : 2 ≤ a) (ha' : a ≤ 4) :
    tri a + v + (6-a)/2 ≤ area a (v+2) (t+a) := by
  rcases (show a=2 ∨ a=3 ∨ a=4 by omega) with rfl|rfl|rfl
  all_goals simp only [area, tri, total]
  all_goals omega

theorem locked (ht : 4 ≤ t) (hs : a+b = 7+v)
    (ha : 1 ≤ a) (h4 : a ≤ 4) (hab : a ≤ b)
    (hv : 1 ≤ v) (hvt : v ≤ t) :
    21+v ≤ area a b (t+6) + tri (6-a) + tri (6-b) := by
  have hb : 4 ≤ b := by omega
  rcases (show b=4 ∨ b=5 ∨ 6 ≤ b by omega) with h|h|h
  · subst b
    have : a=4 := by omega
    subst a
    simp only [area, tri, total]; omega
  · subst b
    rcases (show a=3 ∨ a=4 by omega) with rfl|rfl
    all_goals simp only [area, tri, total]
    all_goals omega
  · rw [show 6-b=0 by omega]
    rcases (show a=1 ∨ a=2 ∨ a=3 ∨ a=4 by omega) with rfl|rfl|rfl|rfl
    all_goals simp only [area, tri, total]
    all_goals omega

theorem saturated (hz : z ≤ 6) (h : z < s) (hx : s ≤ x) (hy : 7 ≤ y+z)
    (hs : x+y = 7+(s-z) ∨ min x y = 1) :
    (x<6 → x=s) ∧ (y<6 → y+z=7) := by omega

theorem stepLoss (h : r ≤ m) : tri r + tri (m-t) ≤ tri m + tri (r-t) := by
  induction m with
  | zero => simp [show r=0 by omega]
  | succ m ih =>
    by_cases e : r=m+1
    · subst r; omega
    specialize ih (by omega)
    unfold tri at *
    rw [step (n:=m) (f:=fun i => i+1)]
    by_cases k : t ≤ m
    · rw [show m+1-t=m-t+1 by omega, step (n:=m-t) (f:=fun i => i+1)]
      omega
    · rw [show m+1-t=m-t by omega]
      omega

/-- Combine the abstract level payment, the expanded triangle bound
    and the adjusted area of the first block. -/
theorem finish {G P Q V : Nat} (ht : 4 ≤ t)
    (hv : 1 ≤ v) (hvt : v ≤ t) (ha : 2 ≤ a) (ha' : a ≤ 4)
    (hr : r ≤ t+6)
    (hp : tri (r-t) ≤ tri a + G + (6-a)/2 + P)
    (hh : area a (v+2) (t+a) + V + P + G ≤ tri r)
    (he : Q = v+V) :
    Q + 21 ≤ tri (t+6) := by
  have h := root ht hv hvt ha ha'
  have step1 := stepLoss (t:=t) hr
  rw [show t+6-t=6 by omega, show tri 6=21 by decide] at step1
  omega

end SixLayers
