import Std
/-!
# Weight and number of maximal convex subsets
Lean 4.24.0, Std only. See 极大凸子集的权重.md.
The geometric input is FanProperty. For each nonconvex restriction it gives
a cover by sublists with sizes given by one of the five plans. The first
three come from the directions around an interior point. The last two use
a pair of overlapping forbidden triples. The geometry, product case and
attaining examples are in the accompanying text.
Theorems weight, top_two, count and count_gap prove the weighted induction
and the numeric estimates from this input without divisions.
-/


namespace Facets
noncomputable section
open Classical
variable {α β : Type} {n a b c d e t u m : Nat}

def tally : List α → (α → Nat) → Nat
| [], _ => 0
| x::L, f => f x + tally L f

theorem tal_plus (L : List α) (f g : α → Nat) :
    tally L (fun x => f x + g x) = tally L f + tally L g := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [tally,ih]; omega

theorem tal_const (L : List α) (n : Nat) :
    tally L (fun _ => n) = L.length * n := by
  induction L with
  | nil => simp [tally]
  | cons x L ih => simp [tally,ih,Nat.add_mul,Nat.add_comm]

theorem tal_zero (L : List α) : tally L (fun _ => 0) = 0 := by simp [tal_const]

theorem tal_mul (n : Nat) (L : List α) (f : α → Nat) :
    tally L (fun x => n * f x) = n * tally L f := by
  induction L with
  | nil => simp [tally]
  | cons x L ih => simp [tally,ih,Nat.mul_add]

theorem tal_app (A B : List α) (f : α → Nat) :
    tally (A++B) f = tally A f + tally B f := by
  induction A with
  | nil => simp [tally]
  | cons x A h => simp [tally,h,Nat.add_assoc]

theorem tal_le (L : List α) {f g : α → Nat}
    (p : ∀ x ∈ L, f x ≤ g x) : tally L f ≤ tally L g := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons x L ih =>
    exact Nat.add_le_add (p _ (by simp)) (ih fun y hy => p y (by simp [hy]))

theorem tal_eq (L : List α) {f g : α → Nat}
    (p : ∀ x ∈ L, f x = g x) : tally L f = tally L g :=
  Nat.le_antisymm (tal_le L fun x hx => Nat.le_of_eq (p x hx))
    (tal_le L fun x hx => Nat.le_of_eq (p x hx).symm)

theorem tal_swap (L : List α) (K : List β) (f : α → β → Nat) :
    tally L (fun x => tally K (f x)) =
    tally K (fun y => tally L (fun x => f x y)) := by
  induction L with
  | nil => simp only [tally,tal_zero]
  | cons x L ih =>
    simp only [tally]
    rw [ih,tal_plus]

theorem tal_hit {x : α} {L : List α} (f : α → Nat)
    (m : x ∈ L) : f x ≤ tally L f := by
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp m
  rw [tal_app,tally]
  omega

def val (u x : Nat) : Nat := if u ≤ x then 3^x else 0

theorem val_le (u x : Nat) : val u x ≤ 3 ^ x := by
  unfold val; split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem vcost (h : a + t ≤ n) : val u a * 3^t ≤ 3^n :=
  Nat.le_trans (Nat.mul_le_mul_right _ (val_le u a)) (by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) h)

theorem cost1 (h : a < n) : 3 * val u a ≤ 3^n := by
  have := vcost (a:=a) (t:=1) (u:=u) (n:=n) h
  omega

theorem cost2 (h : a + 2 ≤ n) : 9 * val u a ≤ 3^n := by
  have := vcost (a:=a) (t:=2) (u:=u) (n:=n) h
  omega

theorem cost3 (h : a + 3 ≤ n) : 27 * val u a ≤ 3^n := by
  have := vcost (a:=a) (t:=3) (u:=u) (n:=n) h
  omega

theorem largeT (h : t ≥ 3) : 3 * (2*t+1) ≤ 3^t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases q : t ≥ 3
    · have := ih q
      rw [Nat.pow_succ]
      omega
    have : t=2 := by omega
    subst t; decide

/-- The head is the size left on discarding the pivot. Other entries are the
sizes left on discarding a consecutive block of groups. -/
inductive Plan (n : Nat) : List Nat → Prop
  | three {a b c : Nat} : 0 < a → a ≤ b → b ≤ c → 1+a+b+c=n →
      Plan n [n-1,n-a,n-b,n-c]
  | five {a b c d e : Nat} :
      a+2≤n → b+2≤n → c+2≤n → d+2≤n → e+2≤n →
      (7≤n → d+3≤n ∧ e+3≤n) → Plan n [n-1,a,b,c,d,e]
  | many {t : Nat} {L : List Nat} : 3 ≤ t → L.length=2*t+1 →
      (∀ z ∈ L, z+t≤n) → 4≤n → Plan n ((n-1)::L)
  | meetOne : 2≤n → Plan n [n-1,n-2,n-2,n-2,n-2]
  | meetTwo : 2≤n → Plan n [n-1,n-1,n-2]

theorem plan_lt {L : List Nat} (h : Plan n L) : ∀ z ∈ L, z < n := by
  intro z hz
  cases h <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hz <;> grind

theorem costMany {L : List Nat} (ht : 3 ≤ t) (len : L.length=2*t+1)
    (h : ∀ z ∈ L, z+t ≤ n) :
    3 * tally L (val u) ≤ 3^n := by
  have p : 3*tally L (val u) ≤ 3* (L.length*3^(n-t)) := by
    apply Nat.mul_le_mul_left
    rw [← tal_const L]
    exact tal_le L (fun z m => Nat.le_trans (val_le u z) (Nat.pow_le_pow_right
      (by decide) (by have := h z m; omega)))
  rw [len, ← Nat.mul_assoc] at p
  have tn : t ≤ n := by
    cases L with
    | nil => simp at len
    | cons a L => have := h a (by simp); omega
  refine Nat.le_trans p (Nat.le_trans (Nat.mul_le_mul_right _ (largeT ht)) ?_)
  rw [← Nat.pow_add, Nat.add_sub_of_le tn]
  exact Nat.le_refl _

end
end Facets


namespace Facets
noncomputable section
open Classical
variable {α β : Type} {n a b c d e t u m : Nat}


def Loose (n : Nat) (L : List Nat) := L = [n-1,n-1,n-1,3]

theorem gap {L : List Nat} (pl : Plan n L) (hu : 4 ≤ u) (hx : ¬ Loose n L) :
    9 * tally L (val u) ≤ 7 * 3^n + 9 * val u 4 := by
  cases pl with
  | @three a b c ha hb hc eq =>
    have bb : 2≤b := by
      apply Classical.byContradiction
      intro h
      apply hx
      unfold Loose
      have x : a=1 := by omega
      have y : b=1 := by omega
      have z : n-c=3 := by omega
      rw [x,y,z]
    have p := cost1 (a:=n-1) (u:=u) (n:=n) (by omega)
    have q := cost1 (a:=n-a) (u:=u) (n:=n) (by omega)
    have r := cost2 (a:=n-b) (u:=u) (n:=n) (by omega)
    simp only [tally]
    by_cases a2 : 2≤a
    · have v := cost2 (a:=n-a) (u:=u) (n:=n) (by omega)
      have w := cost2 (a:=n-c) (u:=u) (n:=n) (by omega)
      omega
    by_cases b3 : 3≤b
    · have v := cost3 (a:=n-b) (u:=u) (n:=n) (by omega)
      have w := cost3 (a:=n-c) (u:=u) (n:=n) (by omega)
      omega
    have z : n-c=4 := by omega
    rw [z]; omega
  | @five a b c d e ha hb hc hd he extra =>
    have p := cost1 (a:=n-1) (u:=u) (n:=n) (by omega)
    have q := cost2 (u:=u) ha
    have r := cost2 (u:=u) hb
    have s := cost2 (u:=u) hc
    simp only [tally]
    by_cases en : 7≤n
    · have v := cost3 (u:=u) (extra en).1
      have w := cost3 (u:=u) (extra en).2
      omega
    have small : ∀ x, x+2≤n → val u x ≤ val u 4 := by
      intro x h
      by_cases xl : x=4
      · subst x; exact Nat.le_refl _
      simp [val,show ¬u≤x by omega]
    have v := small d hd
    have w := cost2 (u:=u) he
    omega
  | @many t L ht len cond hn =>
    have p := cost1 (a:=n-1) (u:=u) (n:=n) (by omega)
    have q := costMany (u:=u) ht len cond
    rw [tally]
    omega
  | meetOne h | meetTwo h =>
    have p := cost1 (a:=n-1) (u:=u) (n:=n) (by omega)
    have q := cost2 (a:=n-2) (u:=u) (n:=n) (by omega)
    simp only [tally]
    omega

theorem plan_bound {L : List Nat} (pl : Plan n L) (hu : 4 ≤ u) :
    tally L (val u) ≤ 3^n := by
  by_cases h : Loose n L
  · have hn : n>0 := by cases pl <;> omega
    have p := cost1 (a:=n-1) (u:=u) (n:=n) (by omega)
    unfold Loose at h
    rw [h]
    have e : val u 3=0 := if_neg (by omega)
    simp only [tally,e]
    omega
  by_cases en : 6≤n
  · have g := gap pl hu h
    have v : val u 4 ≤ 81 := val_le u 4
    have l : 729 ≤ 3^n := Nat.pow_le_pow_right (n:=3) (i:=6) (by decide) en
    omega
  cases pl with
  | @three a b c ha hb hc eq =>
    have p := cost1 (a:=n-1) (u:=u) (n:=n) (by omega)
    have q := cost1 (a:=n-a) (u:=u) (n:=n) (by omega)
    have r := cost1 (a:=n-b) (u:=u) (n:=n) (by omega)
    have e : val u (n-c)=0 := if_neg (by omega)
    simp only [tally,e]
    omega
  | @five a b c d e ha hb hc hd he extra =>
    have p := cost1 (a:=n-1) (u:=u) (n:=n) (by omega)
    have small : ∀ x, x+2≤n → val u x=0 := fun x h0 => if_neg (by omega)
    simp only [tally,small a ha,small b hb,small c hc,small d hd,small e he]
    omega
  | @many t L ht len cond hn =>
    have p := cost1 (a:=n-1) (u:=u) (n:=n) (by omega)
    have q := costMany (u:=u) ht len cond
    rw [tally]
    omega
  | meetOne g | meetTwo g =>
    have p := cost1 (a:=n-1) (u:=u) (n:=n) (by omega)
    have q := cost2 (a:=n-2) (u:=u) (n:=n) (by omega)
    simp only [tally]
    omega

end
end Facets


namespace Facets
noncomputable section
open Classical
variable {α β : Type} {n a b c d e t u m : Nat}


variable {U V X : List α} {F B : List (List α)} {G : List α → Prop}

def contrib (V X : List α) := if X.Sublist V then 3^X.length else (0 : Nat)
def mass (F : List (List α)) (V : List α) := tally F (contrib V)

structure Admissible (G : List α → Prop) (U : List α) (u : Nat)
    (F : List (List α)) : Prop where
  distinct : F.Nodup
  large : ∀ X ∈ F, u ≤ X.length
  inside : ∀ X ∈ F, X.Sublist U
  good : ∀ X ∈ F, G X
  maximal : ∀ X ∈ F, ∀ V, X.Sublist V → V.Sublist U → G V → X=V

structure Cover (G : List α → Prop) (V : List α) (B : List (List α)) : Prop where
  parts : ∀ Y ∈ B, Y.Sublist V
  sizes : Plan V.length (B.map List.length)
  covered : ∀ X, X.Sublist V → G X → 4 ≤ X.length → ∃ Y ∈ B, X.Sublist Y

def FanProperty (G : List α → Prop) (U : List α) :=
    ∀ V, V.Sublist U → ¬G V → ∃ B, Cover G V B

theorem terminal_one (F : List (List α)) (V : List α) (nd : F.Nodup)
    (hx : ∀ X ∈ F, X.Sublist V → X = V) : mass F V ≤ 3^V.length := by
  induction F with
  | nil => exact Nat.zero_le _
  | cons X L ih =>
    obtain ⟨ne,hL⟩ := List.nodup_cons.mp nd
    have localh : ∀ Y ∈ L, Y.Sublist V → Y=V :=
      fun Y m => hx Y (List.mem_cons_of_mem _ m)
    change contrib V X + mass L V ≤ _
    by_cases sub : X.Sublist V
    · obtain rfl := hx X (by simp) sub
      have e : mass L X = 0 := by
        unfold mass
        rw [← tal_zero L]
        apply tal_eq
        intro Y m
        exact if_neg fun h => ne (localh Y m h ▸ m)
      rw [e,contrib,if_pos sub,Nat.add_zero]
      exact Nat.le_refl _
    rw [contrib,if_neg sub,Nat.zero_add]
    exact ih hL localh

theorem small_zero (f : Admissible G U u F) (h : V.length < u) : mass F V = 0 := by
  unfold mass
  rw [← tal_zero F]
  apply tal_eq
  intro X m
  have l := f.large _ m
  exact if_neg fun sub => by have := sub.length_le; omega

theorem sum_bound (f : Admissible G U u F) (hu : 4≤u) (y : Cover G V B) :
    mass F V ≤ tally B (mass F) := by
  have goal : mass F V ≤ tally F (fun X => tally B (fun Y => contrib Y X)) := by
    apply tal_le
    intro X m
    by_cases sub : X.Sublist V
    · obtain ⟨Z,mZ,s⟩ := y.covered X sub (f.good _ m) (Nat.le_trans hu (f.large _ m))
      have g := tal_hit (fun Y => contrib Y X) mZ
      simpa [contrib,sub,s] using g
    rw [contrib,if_neg sub]
    exact Nat.zero_le _
  rw [tal_swap] at goal
  exact goal

theorem sizesum (B : List (List α)) (g : Nat → Nat) :
    tally B (fun Y => g Y.length) = tally (B.map List.length) g := by
  induction B with
  | nil => rfl
  | cons Y B ih => simp only [List.map_cons,tally,ih]

theorem cover_weight (f : Admissible G U u F) (hu : 4 ≤ u) (y : Cover G V B)
    (ih : ∀ Y ∈ B, mass F Y ≤ val u Y.length) :
    mass F V ≤ tally (B.map List.length) (val u) := by
  rw [← sizesum]
  exact Nat.le_trans (sum_bound f hu y) (tal_le B ih)

theorem on_restriction (geom : FanProperty G U) (f : Admissible G U u F) (hu : 4≤u)
    (hV : V.Sublist U) : mass F V ≤ val u V.length := by
  generalize eq : V.length = n
  induction n using Nat.strongRecOn generalizing V with
  | ind n ih =>
    subst n
    by_cases l : u ≤ V.length
    · rw [val,if_pos l]
      by_cases ok : G V
      · exact terminal_one F V f.distinct fun X m sub => f.maximal _ m V sub hV ok
      obtain ⟨B,y⟩ := geom V hV ok
      refine Nat.le_trans (cover_weight f hu y ?_) (plan_bound y.sizes hu)
      intro Y m
      have p := plan_lt y.sizes Y.length (List.mem_map.mpr ⟨Y,m,rfl⟩)
      exact ih _ p ((y.parts _ m).trans hV) rfl
    rw [val,if_neg l,small_zero f (Nat.lt_of_not_le l)]
    exact Nat.le_refl _

theorem total_eq (f : Admissible G U u F) :
    tally F (fun X => 3^X.length) = mass F U :=
  tal_eq F (fun X h => (if_pos (f.inside X h)).symm)

theorem weight (geom : FanProperty G U) (f : Admissible G U u F) (hu : 4≤u) :
    tally F (fun X => 3^X.length) ≤ 3^U.length := by
  rw [total_eq f]
  exact Nat.le_trans (on_restriction geom f hu (List.Sublist.refl _)) (val_le _ _)

theorem weight_gap (geom : FanProperty G U) (f : Admissible G U u F) (hu : 4≤u)
    (y : Cover G U B) (hx : ¬ Loose U.length (B.map List.length)) :
    9 * tally F (fun X => 3^X.length) ≤ 7 * 3^U.length + 9 * val u 4 := by
  rw [total_eq f]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (cover_weight f hu y ?_)) (gap y.sizes hu hx)
  exact fun Y m => on_restriction geom f hu (y.parts Y m)

end
end Facets


namespace Facets
noncomputable section
open Classical
variable {α β : Type} {n a b c d e t u m : Nat}


variable {U : List α} {G : List α → Prop} {F B : List (List α)}

theorem uniform_weight (F : List (List α)) (hk : ∀ X ∈ F, X.length=u) :
    tally F (fun X => 3^X.length) = F.length*3^u := by
  rw [← tal_const]
  exact tal_eq F (fun X h => congrArg (fun j => 3^j) (hk X h))

theorem count (geom : FanProperty G U) (f : Admissible G U u F) (hu : 4≤u)
    (hl : u≤U.length) (hk : ∀ X ∈ F, X.length=u) : F.length ≤ 3^(U.length-u) := by
  have p := weight geom f hu
  rw [uniform_weight F hk] at p
  apply Nat.le_of_mul_le_mul_right _ (show 3^u > 0 from Nat.pow_pos (by decide))
  rw [← Nat.pow_add, Nat.sub_add_cancel hl]
  exact p

theorem count_gap (geom : FanProperty G U) (f : Admissible G U u F) (hu : 5≤u)
    (hl : u≤U.length) (hk : ∀ X ∈ F, X.length=u) (y : Cover G U B)
    (hx : ¬ Loose U.length (B.map List.length)) :
    9*F.length ≤ 7*3^(U.length-u) := by
  have p := weight_gap geom f (by omega) y hx
  have z : val u 4 = 0 := if_neg (by omega)
  rw [uniform_weight F hk,z,Nat.mul_zero,Nat.add_zero] at p
  apply Nat.le_of_mul_le_mul_right _ (show 3^u > 0 from Nat.pow_pos (by decide))
  rw [Nat.mul_assoc,Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel hl]
  exact p

theorem top_two (geom : FanProperty G U) (f : Admissible G U 4 F)
    (y : Cover G U B) (hx : ¬ Loose U.length (B.map List.length)) (n6 : 6≤U.length) :
    tally F (fun X => 3^X.length) ≤ 7 * 3^(U.length-2) + 81 ∧
    7 * 3^(U.length-2) + 81 < 3^U.length := by
  have p := weight_gap geom f (by decide) y hx
  have z : val 4 4 = 81 := rfl
  have e : 3^(U.length-2)*9 = 3^U.length := by
    change 3^(U.length-2)*3^2 = _
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have l : 81 ≤ 3^(U.length-2) :=
    Nat.pow_le_pow_right (n:=3) (i:=4) (by decide) (by omega)
  rw [z] at p
  omega

#print axioms weight
#print axioms count
#print axioms count_gap
#print axioms top_two
end
end Facets

