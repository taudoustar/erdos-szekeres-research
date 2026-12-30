import SixLayers
/-! Spacing of positive losses and the numerical estimates for M=t+7. -/
open Pressure
open Twin (Row total step)
namespace SevenLayers

variable {n a b v t f e c : Nat}

/-- A mark with a positive excess fits into a three-slot interval
    (two charges and a gap) among the five layers and an end gap. -/
theorem pairs (x y start : Row) (hf : f ≤ 1)
    (limit : ∀ i, i<n → y i < x i → x i ≤ y i + 1 ∧ f ≤ start i ∧ start i ≤ 3)
    (space : ∀ i j, i<j → j<n → y i < x i → y j < x j → start i+3 ≤ start j) :
    f + total n x ≤ 2 + total n y := by
  have aux (k p : Nat) (hk : k ≤ n) (hp : f ≤ p)
      (cap : ∀ i, i<k → y i < x i → start i+3 ≤ p) :
      3*total k x + f ≤ 3*total k y + p := by
    induction k generalizing p with
    | zero => simp [hp]
    | succ k ih =>
      rw [step,step]
      by_cases more : y k < x k
      · obtain ⟨unit,small,_⟩ := limit k hk more
        have bound := cap k (by omega) more
        have h := ih (start k) (by omega) small
          (fun i hi e => space i k hi hk e more)
        omega
      · have := ih p (by omega) hp (fun i hi => cap i (by omega))
        omega
  have g := aux n 6 (by omega) (by omega) (by
    intro i hi h
    have := limit i hi h
    omega)
  omega

theorem three (h2 : e+3 ≤ 5)
    (hf : f ≤ 1) {p q x y : Nat}
    (loss : x ≤ 6) (first : e=0 → f+x ≤ 6)
    (pay : 3 ≤ p) (tail : 2 ≤ q) (later : y+e ≤ 1 ∨ y=0) :
    f+x+y ≤ p+q+2 := by omega

theorem separated {a b c d : Nat}
    (ha : 2 ≤ a) (hc : 2 ≤ c) (hb : 2 ≤ b) (hd : 2 ≤ d)
    (gap : a+b+1 ≤ c) (hi : c+d ≤ 7) :
    a=2 ∧ b=2 ∧ c=5 ∧ d=2 := by omega

theorem areaExtra (ht : 5 ≤ t) (hv : 1 ≤ v) (hvt : v ≤ t)
    (ha : 2 ≤ a) (ha' : a ≤ 4) :
    tri a + v + (if a=4 then 1 else 2) ≤ area a (v+2) (t+a) := by
  rcases (show a=2 ∨ a=3 ∨ a=4 by omega) with rfl|rfl|rfl
  all_goals simp [area, tri, total]
  all_goals omega

theorem equal (ht : 5 ≤ t) :
    area 5 3 (t+5) + 1 = tri 5 + 1 := by
  simp only [area,tri,total]
  omega

theorem square (ht : 5 ≤ t) (ha : 5 ≤ a) (hb : 6 ≤ b)
    (ham : a ≤ t+7) (hbm : b ≤ t+7) :
    a+b+19 ≤ area a b (t+7) := by
  have first : 30+(b-6) ≤ area 5 b (t+7) := by
    simp only [area,total]
    omega
  have := TwoSides.up ha (Nat.le_refl b) (Nat.le_refl (t+7)) ham (by omega)
  omega

theorem locked (ht : 5 ≤ t) (hs : a+b = 8+v)
    (ha : 1 ≤ a) (h4 : a ≤ 5) (hab : a ≤ b)
    (hv : 1 ≤ v) (hvt : v ≤ t) :
    28+v ≤ area a b (t+7) + tri (7-a) + tri (7-b) := by
  have hb : 5 ≤ b := by omega
  rcases (show b=5 ∨ b=6 ∨ 7 ≤ b by omega) with h|h|h
  · subst b
    rcases (show a=4 ∨ a=5 by omega) with rfl|rfl
    all_goals simp only [area,tri,total]
    all_goals omega
  · subst b
    rcases (show a=3 ∨ a=4 ∨ a=5 by omega) with rfl|rfl|rfl
    all_goals simp only [area, tri, total]
    all_goals omega
  · rw [show 7-b=0 by omega]
    rcases (show a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 by omega) with rfl|rfl|rfl|rfl|rfl
    all_goals simp only [area, tri, total]
    all_goals omega

end SevenLayers
