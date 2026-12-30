import TwoSides
/-! Numerical part of 五层缺口与首标前的选择.md. Lean 4.24.0, Std. -/
open Twin Pressure TwoSides
namespace FiveLayers

def debt (z s A E : Nat) : Nat := 15+(s-z)-area A E 9
def afterCut (z s A E : Nat) :=
  if x 5 z E > y 5 s A then debt z s A (E+1) else debt z s (A+1) E
def check (z s A E : Nat) : Bool :=
  let j := max (x 5 z E) (y 5 s A)
  let k := min (x 5 z E) (y 5 s A)
  let D := debt z s A E
  if D = 0 then true
  else if j = 0 then decide
    (((z,s,A,E)=(0,1,2,6) ∨ (z,s,A,E)=(5,6,6,2)) ∧ D=4 ∨
     ((z,s,A,E)=(1,2,3,5) ∨ (z,s,A,E)=(4,5,5,3)) ∧ D=1)
  else decide
    (k ≤ 1 ∧ j ≤ 4 ∧ D ≤ tri j + k ∧ (j = 4 → k = 0) ∧
     afterCut z s A E ≤ (if j = 4 then 4 else if j = 3 then 1 else 0))

def cases5 : Bool :=
  (List.range 6).all fun z =>
    (List.range 7).all fun s =>
      (List.range 7).all fun A =>
        (List.range 7).all fun E =>
          if valid 5 z s A E then check z s A E else true

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem enumeration : cases5 = true := by decide

variable {z s A E j k m X Y W n : Nat}

theorem table (v : valid 5 z s A E) : check z s A E = true := by
  have t := enumeration
  unfold valid at v
  simp only [cases5, List.all_eq_true, List.mem_range] at t
  specialize t z (by omega) s (by omega) A (by omega) E (by omega)
  rwa [if_pos (show valid 5 z s A E from v)] at t

theorem combine (hm : 9 ≤ m) (hz : z ≤ 5) (hs : z < s)
    (hX : s ≤ X) (hmX : X ≤ m) (hY : 6 ≤ Y+z)
    (hAX : A ≤ X) (hEY : E ≤ Y) (hA6 : A ≤ 6)
    (hw : debt z (min s 6) A E ≤ W)
    (hn : area X Y m + n + W ≤ tri m) :
    s-z+n+tri 5 ≤ tri m := by
  have b := up hAX hEY hm hmX (by omega)
  have t : tri 5 = 15 := by decide
  unfold debt at hw
  omega

/-- A positive loss with at most three units spent must use one mark
    of cost 2 and a later one of cost 1, saturating both bounds. -/
theorem small {a b c e f g : Nat}
    (ha : 2 ≤ a) (hb : b ≤ a) (ht : a+c+e ≤ 3)
    (hl : a+c+e < f+g) (hf : f ≤ tri b) (hg : g ≤ c+e)
    (hn : a=b → a ≤ c+1) :
    a = 2 ∧ b = 2 ∧ c = 1 ∧ e = 0 ∧ f = 3 ∧ g = 1 := by
  rcases (show b=0 ∨ b=1 ∨ b=2 ∨ b=3 by omega) with q|q|q|q
  all_goals rw [q] at hf
  all_goals simp only [show tri 0=0 by decide, show tri 1=1 by decide,
    show tri 2=3 by decide, show tri 3=6 by decide] at hf
  all_goals omega

/-- The second chosen level occurs strictly later. Its intervening
    F-prefix together with h then exceeds the maximal weight B. -/
theorem prefixWeight {a b t H K u w : Nat} (hu : 3 ≤ u)
    (hh : H = t+2+a) (hk : K = t+1+b)
    (ho : H < K) (hm : K ≤ t+5)
    (hw : b ≤ a+w) (hb : u+w ≤ b) : False := by omega

end FiveLayers
