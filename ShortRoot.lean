import Std
/-!
# Three groups and a prescribed hull vertex

Lean 4.24, Std only. See 指定顶点与奇数子集.md, sections 4 and 5.
Frame.count proves the bound on interior points of a triangular hull
from the colour, cup and cap rules. The passage from planar geometry
to the hypotheses, the four-vertex hull case and the constructions
are not formalized in this file.
-/


namespace ShortRoot
variable {α : Type} {r : Nat}

/-- Red and blue are edge colours 1 and 2. The relation Z a b n asserts
that an all-zero chain with n vertices from a to b exists. -/
structure Frame (α : Type) (r : Nat) where
  lt : α → α → Prop
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  irr : ∀ x, ¬ lt x x
  total : ∀ {x y}, x ≠ y → lt x y ∨ lt y x
  red : α → α → Prop
  blue : α → α → Prop
  nr : ∀ {x y z}, lt x y → lt y z → ¬ red x y → ¬ red y z → ¬ red x z
  nb : ∀ {x y z}, lt x y → lt y z → ¬ blue x y → ¬ blue y z → ¬ blue x z
  f : α → Prop
  g : α → Prop
  flags : ∀ {x y}, lt x y → (red x y → g x ∧ ¬ g y) ∧ (blue x y → f y ∧ ¬ f x)
  order : ∀ {x y}, lt x y → f x → g y → False
  Z : α → α → Nat → Prop
  one : ∀ x, Z x x 1
  start : ∀ {a b x n}, Z a b n → lt x a → ¬ red x a → ¬ blue x a → Z x b (n+1)
  stop : ∀ {a b x n}, Z a b n → lt b x → ¬ red b x → ¬ blue b x → Z a x (n+1)
  cap : ∀ {a b n}, Z a b n → n ≤ r
  right : ∀ {a b z p}, Z a b r → lt b z → blue b z → lt p z → red p z → False
  left : ∀ {a b z p}, Z a b r → lt z a → red z a → lt z p → blue z p → False
  both : ∀ {u v a b z}, Z u v r → lt a u → lt v b → red a u → blue v b →
           lt a z → lt z b → (¬ red z b) ∧ (¬ blue a z)

namespace Frame
variable (S : Frame α r) {x y z p a b u v : α}

def rev : Frame α r where
  lt x y := S.lt y x
  trans i j := S.trans j i
  irr := S.irr
  total h := S.total (Ne.symm h)
  red x y := S.blue y x
  blue x y := S.red y x
  nr i j e h := S.nb j i h e
  nb i j e h := S.nr j i h e
  f := S.g
  g := S.f
  flags h := (S.flags h).symm
  order h a b := S.order h b a
  Z x y n := S.Z y x n
  one := S.one
  start h i e t := S.stop h i t e
  stop h i e t := S.start h i t e
  cap := S.cap
  right h i e j t := S.left h i e j t
  left h i e j t := S.right h i e j t
  both h i j e t m n := (S.both h j i t e n m).symm

def A (x : α) := S.g x ∧ ¬ S.f x
def B (x : α) := S.f x ∧ ¬ S.g x
def C (x : α) := ¬ S.f x ∧ ¬ S.g x
def D (x : α) := S.f x ∧ S.g x

theorem gf (i : S.g x) (j : S.f y) (d : x ≠ y) : S.lt x y :=
  (S.total d).resolve_right (fun h => S.order h j i)

theorem ab (a : S.A x) (b : S.B y) : S.lt x y :=
  S.gf a.1 b.1 (by rintro rfl; exact a.2 b.1)

theorem noStop (h : S.Z a b r) (i : S.lt b x) (e : ¬ S.red b x) (t : ¬ S.blue b x) :
    False := by
  have := S.cap (S.stop h i e t)
  omega

theorem noStart (h : S.Z a b r) (i : S.lt x a) (e : ¬ S.red x a) (t : ¬ S.blue x a) :
    False := S.rev.noStop h i t e

theorem forceRed (h : S.Z a b r) (i : S.lt b x) (j : S.lt p x)
    (e : S.red p x) : S.red b x := by
  apply Classical.byContradiction
  intro hy
  exact S.noStop h i hy (fun t => S.right h i t j e)

theorem forceBlue (h : S.Z a b r) (i : S.lt x a) (j : S.lt x p)
    (e : S.blue x p) : S.blue x a := S.rev.forceRed h i j e

theorem cross (h : S.Z a x r) (t : S.Z u v r) (ha : S.A a) (hu : S.C u)
    (hv : S.C v) (j : S.lt v b) :
    ∀ z, S.lt a z → S.lt z b → (¬ S.red z b) ∧ (¬ S.blue a z) := by
  have ne : a ≠ u := by rintro rfl; exact hu.2 ha.1
  have au : S.lt a u := by
    apply (S.total ne).resolve_right
    intro i
    exact S.noStart h i (fun d => hu.2 ((S.flags i).1 d).1)
                       (fun d => ha.2 ((S.flags i).2 d).1)
  have e : S.red a u := by
    apply Classical.byContradiction
    intro l
    exact S.noStart t au l (fun d => hu.1 ((S.flags au).2 d).1)
  have q : S.blue v b := by
    apply Classical.byContradiction
    intro l
    exact S.noStop t j (fun d => hv.2 ((S.flags j).1 d).1) l
  exact fun _ i l => S.both t au j e q i l

theorem vBefore (t : S.Z y b r) (hb : S.B b) (hv : S.C v) : S.lt v b := by
  have ne : v ≠ b := by rintro rfl; exact hv.1 hb.1
  apply (S.total ne).resolve_right
  intro i
  exact S.noStop t i (fun d => hb.2 ((S.flags i).1 d).1)
                    (fun d => hv.1 ((S.flags i).2 d).1)

theorem fullRed (h : S.Z a x r) (t : S.Z u v r) (l : S.Z y b r)
    (ha : S.A a) (hx : S.A x) (hu : S.C u) (hv : S.C v)
    (hy : S.B y) (hb : S.B b) (ax : S.lt a x) (c : S.red x y) : False := by
  have xb := S.ab hx hb
  have e : ¬ S.blue x b := fun d => S.left l (S.ab hx hy) c xb d
  exact S.noStop h xb ((S.cross h t ha hu hv (S.vBefore l hb hv) _ ax xb).1) e

theorem three (h : S.Z a x r) (t : S.Z u v r) (l : S.Z y b r)
    (ha : S.A a) (hx : S.A x) (hu : S.C u) (hv : S.C v)
    (hy : S.B y) (hb : S.B b) (ax : S.lt a x) (yb : S.lt y b) : False := by
  apply S.noStop h (S.ab hx hy) (S.fullRed h t l ha hx hu hv hy hb ax)
  exact S.rev.fullRed l t h hb hy hv.symm hu.symm hx ha yb

theorem special (h : S.Z a x r) (hx : S.A x) (hp : S.D p) :
    S.lt x p ∧ S.blue x p := by
  have i := S.gf hx.1 hp.1 (by rintro rfl; exact hx.2 hp.1)
  refine ⟨i, ?_⟩
  apply Classical.byContradiction
  intro l
  exact S.noStop h i (fun d => ((S.flags i).1 d).2 hp.2) l

theorem two (h : S.Z a x r) (l : S.Z y b r)
    (hx : S.A x) (hy : S.B y) (hp : S.D p) : False := by
  have i := S.ab hx hy
  obtain ⟨j,e⟩ := S.special h hx hp
  obtain ⟨l',d⟩ := S.rev.special l hy hp.symm
  exact S.left l i (S.forceRed h i l' d) j e

theorem almost (hr : 2 ≤ r) (h : S.Z a x r) (t : S.Z u v r)
    (l : S.Z y b (r-1)) (ha : S.A a) (hx : S.A x) (hu : S.C u) (hv : S.C v)
    (hy : S.B y) (hb : S.B b) (ax : S.lt a x)
    (yb : S.lt y b ∨ y = b) (hp : S.D p) : False := by
  obtain ⟨xp,e⟩ := S.special h hx hp
  have py := S.gf hp.2 hy.1 (by rintro rfl; exact hy.2 hp.2)
  have pb := S.gf hp.2 hb.1 (by rintro rfl; exact hb.2 hp.2)
  have ap := S.trans ax xp
  have xy := S.ab hx hy
  have xb := S.ab hx hb
  have w : r-1+1=r := by omega
  by_cases d : S.red p y
  · have c := S.forceRed h xy py d
    have ne : v ≠ b := by rintro rfl; exact hv.1 hb.1
    have vb : S.lt v b := by
      apply (S.total ne).resolve_right
      intro i
      have z := S.stop l i (fun q => hb.2 ((S.flags i).1 q).1)
                           (fun q => hv.1 ((S.flags i).2 q).1)
      rw [w] at z
      exact S.left z xy c xp e
    have nb : ¬ S.blue x b := by
      have u' : ¬ S.blue x y := fun q => S.right h xy q xy c
      rcases yb with ord|rfl
      · exact S.nb xy ord u' (fun q => ((S.flags ord).2 q).2 hy.1)
      · exact u'
    exact S.noStop h xb (S.cross h t ha hu hv vb _ ax xb).1 nb
  · have z := S.start l py d (fun q => ((S.flags py).2 q).2 hp.1)
    rw [w] at z
    have np := (S.cross h t ha hu hv (S.vBefore z hb hv) _ ap pb).2
    exact S.noStart z ap (fun q => ((S.flags ap).1 q).2 hp.2) np

def Block (P : α → Prop) (n : Nat) :=
  n=0 ∨ ∃ a b, P a ∧ P b ∧ S.Z a b n ∧ (S.lt a b ∨ (n=1 ∧ a=b))

theorem block {P : α → Prop}
    (blank : ∀ {x y}, S.lt x y → P x → P y → (¬ S.red x y) ∧ (¬ S.blue x y))
    (V : List α) (inc : V.Pairwise S.lt) (inP : ∀ x ∈ V, P x) :
    S.Block P V.length := by
  have aux : ∀ a : α, ∀ T : List α, (a::T).Pairwise S.lt → (∀ x ∈ a::T, P x) →
      ∃ b, P b ∧ S.Z a b (T.length+1) ∧ (S.lt a b ∨ (T.length+1=1 ∧ a=b)) := by
    intro a T
    induction T generalizing a with
    | nil =>
      intro _ h
      exact ⟨a, h a (by simp), S.one a, .inr ⟨rfl,rfl⟩⟩
    | cons y T ih =>
      intro s h
      obtain ⟨j,q⟩ := List.pairwise_cons.mp s
      have ay := j y (by simp)
      obtain ⟨b,hb,t,v⟩ := ih y q (fun x w => h x (.tail _ w))
      obtain ⟨e,d⟩ := blank ay (h a (by simp)) (h y (by simp))
      refine ⟨b,hb,S.start t ay e d,.inl ?_⟩
      exact v.elim (fun g => S.trans ay g) (fun i => i.2 ▸ ay)
  cases V with
  | nil => exact .inl rfl
  | cons a T =>
    obtain ⟨b,hb,t,v⟩ := aux a T inc inP
    exact .inr ⟨a,b,inP a (by simp),hb,t,v⟩

theorem rowLimit {P : α → Prop} {n : Nat} (h : S.Block P n) : n ≤ r := by
  rcases h with h|⟨_,_,_,_,z,_⟩
  · omega
  · exact S.cap z

theorem full {P : α → Prop} (hr : 2 ≤ r) (h : S.Block P r) :
    ∃ a b, P a ∧ P b ∧ S.Z a b r ∧ S.lt a b := by
  rcases h with h|⟨a,b,e,d,z,t|t⟩
  · omega
  · exact ⟨a,b,e,d,z,t⟩
  · have := t.1
    omega

theorem threeBound (hr : 2 ≤ r) {i j t d : Nat}
    (A' : S.Block S.A i) (B' : S.Block S.B j) (C' : S.Block S.C t)
    (D' : d=0 ∨ (d=1 ∧ ∃ p, S.D p)) :
    i+j+t+d < 3*r := by
  have ai := S.rowLimit A'
  have bj := S.rowLimit B'
  have ct := S.rowLimit C'
  apply Classical.byContradiction
  intro h
  rcases D' with hd|⟨hd,p,hp⟩
  · have hi : i=r := by omega
    have hj : j=r := by omega
    have ht : t=r := by omega
    subst i j t
    obtain ⟨a,x,ha,hx,z,ax⟩ := S.full hr A'
    obtain ⟨y,b,hy,hb,l,yb⟩ := S.full hr B'
    obtain ⟨u,v,hu,hv,q,_⟩ := S.full hr C'
    exact S.three z q l ha hx hu hv hy hb ax yb
  by_cases hi : i=r
  · subst i
    obtain ⟨a,x,ha,hx,z,ax⟩ := S.full hr A'
    by_cases hj : j=r
    · subst j
      obtain ⟨y,b,hy,_,l,_⟩ := S.full hr B'
      exact S.two z l hx hy hp
    have ht : t=r := by omega
    have qj : j=r-1 := by omega
    subst t j
    obtain ⟨u,v,hu,hv,q,_⟩ := S.full hr C'
    rcases B' with b0|⟨y,b,hy,hb,l,yb⟩
    · omega
    exact S.almost hr z q l ha hx hu hv hy hb ax (yb.imp_right And.right) hp
  have hj : j=r := by omega
  have ht : t=r := by omega
  have qi : i=r-1 := by omega
  subst j t i
  obtain ⟨y,b,hy,hb,l,yb⟩ := S.full hr B'
  obtain ⟨u,v,hu,hv,q,_⟩ := S.full hr C'
  rcases A' with a0|⟨a,x,ha,hx,z,ax⟩
  · omega
  exact S.rev.almost hr l q z hb hy hv.symm hu.symm hx ha yb
    (ax.imp_right (fun w => w.2.symm)) hp.symm

theorem count (hr : 2 ≤ r) (V : List α) (inc : V.Pairwise S.lt) :
    V.length < 3*r := by
  classical
  let T := fun P : α → Prop => V.filter (fun x => decide (P x))
  have sub : ∀ P, (T P).Pairwise S.lt := fun _ => inc.filter _
  have all : ∀ P, ∀ x ∈ T P, P x := by
    intro P x h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  have ha : S.Block S.A (T S.A).length := by
    apply S.block _ _ (sub _) (all _)
    intro x y i _ h
    exact ⟨fun e => ((S.flags i).1 e).2 h.1, fun e => h.2 ((S.flags i).2 e).1⟩
  have hb : S.Block S.B (T S.B).length := by
    apply S.block _ _ (sub _) (all _)
    intro x y i h _
    exact ⟨fun e => h.2 ((S.flags i).1 e).1, fun e => ((S.flags i).2 e).2 h.1⟩
  have hc : S.Block S.C (T S.C).length := by
    apply S.block _ _ (sub _) (all _)
    intro x y i h j
    exact ⟨fun e => h.2 ((S.flags i).1 e).1, fun e => j.1 ((S.flags i).2 e).1⟩
  have hd : (T S.D).length=0 ∨ ((T S.D).length=1 ∧ ∃ p, S.D p) := by
    have q := sub S.D
    have z := all S.D
    generalize T S.D = W at q z ⊢
    cases W with
    | nil => exact .inl rfl
    | cons x w =>
      cases w with
      | nil => exact .inr ⟨rfl,x,z x (by simp)⟩
      | cons y u =>
        have xy := (List.pairwise_cons.mp q).1 y (by simp)
        exact False.elim (S.order xy (z x (by simp)).1 (z y (by simp)).2)
  have eq : (T S.A).length + (T S.B).length + (T S.C).length + (T S.D).length =
      V.length := by
    dsimp [T]
    clear ha hb hc hd sub all T inc
    induction V with
    | nil => rfl
    | cons x w ih =>
      by_cases f : S.f x <;> by_cases g : S.g x <;>
        simp [A, B, C, D, f, g] at ih ⊢ <;> omega
  rw [← eq]
  exact S.threeBound hr ha hb hc hd

#print axioms count
end Frame
end ShortRoot

