/-
  Interweaved laced cups. A proof of Baek, arXiv:2206.04260v2, Conjecture 5.
  Check with Lean 4.24.0, standard library only.
      lean -DwarningAsError=true Weave.lean
  The main theorem is Weave.baek_conjecture_5. The last theorem
  Weave.four_cap_bound also covers the application to a common chord.
  See Weave.Cup, Weave.NoCap4, Weave.NoLong, Weave.Laced and Weave.Family
  for the definitions. The first point is numbered 0.
  The parameter n denotes the number of points. The forbidden cup size
  in the conjecture is r and the desired cup size is r-1.
-/
import Std


/- Part 1 of 6. Integral dual prices and an ordered permutation -/

/-
  Integer assignment duality and a tie-breaking permutation.
  Lean 4.24.0, standard library.
-/
namespace Weave

section Families
variable {α : Type}

def InjOn (f : α → β) (X : List α) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, f u = f v → u = v

theorem nodupImage {f : α → β} {X : List α} (h : X.Nodup) (q : InjOn f X) :
    (X.map f).Nodup := by
  induction X with
  | nil => simp
  | cons a X ih =>
    obtain ⟨e,g⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro t
      obtain ⟨b,hb,fb⟩ := List.mem_map.mp t
      have := q b (by simp [hb]) a (by simp) fb
      subst b
      exact e hb
    · exact ih g (fun u hu v hv => q u (by simp [hu]) v (by simp [hv]))

variable [DecidableEq α]

theorem sublen {X Y : List α} (h : X.Nodup) (sub : X ⊆ Y) :
    X.length ≤ Y.length := by
  induction X generalizing Y with
  | nil => simp
  | cons x X ih =>
    have m := sub (a:=x) (by simp)
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    have q : X ⊆ Y.erase x := by
      intro u hu
      have t : u ≠ x := fun a => ne (a ▸ hu)
      exact (List.mem_erase_of_ne t).mpr (sub (List.mem_cons_of_mem _ hu))
    have r := ih nd q
    rw [List.length_erase_of_mem m] at r
    rw [List.length_cons]
    cases Y with
    | nil => simp at m
    | cons y Y => simp at r; simp; omega

theorem perm_of_sub {X Y : List α} (h : X.Nodup) (sub : X ⊆ Y)
    (len : X.length = Y.length) : X.Perm Y := by
  induction X generalizing Y with
  | nil => cases Y <;> simp_all
  | cons x X ih =>
    have m := sub (a:=x) (by simp)
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    have q : X ⊆ Y.erase x := by
      intro u hu
      have t : u ≠ x := fun a => ne (a ▸ hu)
      exact (List.mem_erase_of_ne t).mpr (sub (List.mem_cons_of_mem _ hu))
    have r := ih nd q (by rw [List.length_erase_of_mem m, ← len]; simp)
    exact (List.Perm.cons _ r).trans (List.perm_cons_erase m).symm

def minus (X A : List α) := X.filter (fun v => decide (v ∉ A))

@[simp] theorem mem_minus {v : α} {X A : List α} :
    v ∈ minus X A ↔ v ∈ X ∧ v ∉ A := by simp [minus]

theorem nd_minus {X : List α} (h : X.Nodup) (A : List α) : (minus X A).Nodup :=
  h.sublist (List.filter_sublist)

theorem len_minus {X A : List α} (h : X.Nodup) (d : A.Nodup) (l : A ⊆ X) :
    (minus X A).length + A.length = X.length := by
  have perm := List.filter_append_perm (fun v => decide (v ∉ A)) X
  have e : (X.filter (fun v => !decide (v ∉ A))).length = A.length := by
    apply Nat.le_antisymm
    · apply sublen (h.sublist List.filter_sublist)
      intro u hu
      simp at hu
      exact hu.2
    · apply sublen d
      intro u hu
      simp [hu,l hu]
  have x := perm.length_eq
  rw [List.length_append,e] at x
  exact x

def Hall (R : α → α → Prop) (X Y : List α) : Prop :=
  ∀ A B : List α, A.Nodup → B.Nodup → A ⊆ X → B ⊆ Y →
    (∀ i ∈ A, ∀ j ∈ B, ¬ R i j) → A.length + B.length ≤ Y.length

def Matches (R : α → α → Prop) (X Y : List α) (f : α → α) : Prop :=
  InjOn f X ∧ (∀ i ∈ X, f i ∈ Y ∧ R i (f i))

theorem mins {P : Nat → Prop} (h : ∃ n, P n) : ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  obtain ⟨n,h⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ j, P j ∧ j < n
    · obtain ⟨j,m,s⟩ := e
      exact ih j s m
    · exact ⟨n,h,fun j m => Nat.le_of_not_gt (fun l => e ⟨j,m,l⟩)⟩

theorem long_split {X Y A B : List α} {R : α → α → Prop}
    (hy : Y.Nodup) (h : Hall R X Y)
    (ha : A.Nodup) (hb : B.Nodup)
    (ax : A ⊆ X) (byy : B ⊆ Y) (len : A.length + B.length = Y.length)
    (free : ∀ i ∈ A, ∀ j ∈ B, ¬ R i j) :
    Hall R A (minus Y B) ∧ Hall R (minus X A) B := by
  constructor
  · intro C D hc hd ca dy bad
    have u : (D ++ B).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hd,hb,?_⟩
      intro i hi j hj eq
      subst j
      exact (mem_minus.mp (dy hi)).2 hj
    have v : D ++ B ⊆ Y := by
      intro i hi
      rcases List.mem_append.mp hi with p|p
      · exact (mem_minus.mp (dy p)).1
      · exact byy p
    have k := h C (D ++ B) hc u (fun _ p => ax (ca p)) v (by
      intro i hi j hj
      rcases List.mem_append.mp hj with p|p
      · exact bad i hi j p
      · exact free i (ca hi) j p)
    have r := len_minus hy hb byy
    rw [List.length_append] at k
    omega
  · intro C D hc hd cx db bad
    have u : (C ++ A).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hc,ha,?_⟩
      intro i hi j hj eq
      subst j
      exact (mem_minus.mp (cx hi)).2 hj
    have v : C ++ A ⊆ X := by
      intro i hi
      rcases List.mem_append.mp hi with p|p
      · exact (mem_minus.mp (cx p)).1
      · exact ax p
    have k := h (C ++ A) D u hd v (fun _ p => byy (db p)) (by
      intro i hi j hj
      rcases List.mem_append.mp hi with p|p
      · exact bad i p j hj
      · exact free i p j (db hj))
    rw [List.length_append] at k
    omega

theorem matching {X Y : List α} {R : α → α → Prop}
    (hx : X.Nodup) (hy : Y.Nodup) (len : X.length = Y.length) (h : Hall R X Y) :
    ∃ f : α → α, Matches R X Y f := by
  generalize ndef : X.length = n
  induction n using Nat.strongRecOn generalizing X Y with
  | ind n ih =>
    cases X with
    | nil => exact ⟨id, by simp [Matches, InjOn]⟩
    | cons x X =>
      obtain ⟨nx,hd⟩ := List.nodup_cons.mp hx
      have hit : ∃ y ∈ Y, R x y := by
        apply Classical.byContradiction
        intro e
        have k := h [x] Y (by simp) hy (by simp) (by simp) (by
          intro a ha b hb
          simp at ha
          subst a
          exact fun r => e ⟨b,hb,r⟩)
        simp at k
        omega
      obtain ⟨y,my,rxy⟩ := hit
      have hsub : Y.erase y ⊆ Y := by
        intro a ha
        exact List.mem_of_mem_erase ha
      have hlen := List.length_erase_of_mem my
      have hsmall : X.length + 1 = Y.length := len
      have hn : X.length + 1 = n := ndef
      by_cases good : Hall R X (Y.erase y)
      · obtain ⟨f,inj,pr⟩ := ih X.length (by omega) hd (hy.erase y)
          (by omega) good rfl
        let F (t : α) := if t=x then y else f t
        have Fx : F x = y := by simp [F]
        have Fu : ∀ t ∈ X, F t = f t ∧ F t ≠ y := by
          intro t ht
          have ne : t ≠ x := fun e => nx (e ▸ ht)
          have q := (pr t ht).1
          have nr : f t ≠ y := by
            intro eq
            rw [eq] at q
            exact hy.not_mem_erase q
          simp [F,ne,nr]
        refine ⟨F,?_,?_⟩
        · intro a ha b hb q
          rcases List.mem_cons.mp ha with rfl|m
          · rcases List.mem_cons.mp hb with rfl|t
            · rfl
            · exact False.elim ((Fu b t).2 (q.symm.trans Fx))
          · rcases List.mem_cons.mp hb with rfl|t
            · exact False.elim ((Fu a m).2 (q.trans Fx))
            · rw [(Fu a m).1, (Fu b t).1] at q
              exact inj a m b t q
        · intro i hi
          rcases List.mem_cons.mp hi with rfl|m
          · exact Fx.symm ▸ (show y ∈ Y ∧ R _ y from ⟨my,rxy⟩)
          · rw [(Fu i m).1]
            exact ⟨hsub (pr i m).1, (pr i m).2⟩
      · have ex : ∃ A B : List α, A.Nodup ∧ B.Nodup ∧ A ⊆ X ∧ B ⊆ Y.erase y ∧
            (∀ i ∈ A, ∀ j ∈ B, ¬ R i j) ∧ (Y.erase y).length < A.length+B.length := by
          apply Classical.byContradiction
          intro e
          apply good
          intro A B ha hb ax byy t
          exact Nat.le_of_not_gt (fun k => e ⟨A,B,ha,hb,ax,byy,t,k⟩)
        obtain ⟨A,B,ha,hb,ax,byy,t,k⟩ := ex
        have ax' : A ⊆ x::X := fun _ p => List.mem_cons_of_mem _ (ax p)
        have by' : B ⊆ Y := fun _ p => hsub (byy p)
        have g := h A B ha hb ax' by' t
        have la := sublen ha ax
        have lb := sublen hb byy
        have l1 := len_minus hx ha ax'
        have l2 := len_minus hy hb by'
        obtain ⟨s1,s2⟩ := long_split hy h ha hb ax' by' (by omega) t
        obtain ⟨f,inj,pr⟩ := ih A.length (by omega) ha (nd_minus hy B) (by omega) s1 rfl
        obtain ⟨g,inj',pr'⟩ := ih (minus (x::X) A).length (by omega) (nd_minus hx A) hb
          (by omega) s2 rfl
        let F (t : α) := if t ∈ A then f t else g t
        have use : ∀ i ∈ x::X, i ∉ A → i ∈ minus (x::X) A :=
          fun _ p q => mem_minus.mpr ⟨p,q⟩
        refine ⟨F,?_,?_⟩
        · intro a m b n eq
          dsimp only [F] at eq
          split at eq <;> split at eq
          · exact inj a (by assumption) b (by assumption) eq
          · rename_i e d
            have p := (mem_minus.mp (pr a e).1).2
            rw [eq] at p
            exact False.elim (p (pr' b (use b n d)).1)
          · rename_i e d
            have p := (mem_minus.mp (pr b d).1).2
            rw [← eq] at p
            exact False.elim (p (pr' a (use a m e)).1)
          · exact inj' a (use a m (by assumption)) b (use b n (by assumption)) eq
        · intro i hi
          dsimp only [F]
          split
          · rename_i e
            exact ⟨(mem_minus.mp (pr i e).1).1,(pr i e).2⟩
          · rename_i e
            have p := pr' i (use i hi e)
            exact ⟨by' p.1,p.2⟩

end Families

section Totals
variable {α : Type}

def amount : List α → (α → Nat) → Nat
  | [], _ => 0
  | v::V, f => f v + amount V f

theorem eqAmount {X : List α} {f g : α → Nat} (he : ∀ x ∈ X, f x = g x) :
    amount X f = amount X g := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    rw [amount, amount, he a (by simp), ih (fun x p => he x (by simp [p]))]

theorem leAmount {X : List α} {f g : α → Nat} (he : ∀ x ∈ X, f x ≤ g x) :
    amount X f ≤ amount X g := by
  induction X with
  | nil => exact Nat.le_refl _
  | cons a X ih =>
    have s := he a (by simp)
    have t := ih (fun x p => he x (by simp [p]))
    rw [amount, amount]
    omega

theorem addAmount (X : List α) (f g : α → Nat) :
    amount X (fun i => f i + g i) = amount X f + amount X g := by
  induction X with
  | nil => rfl
  | cons x X ih => rw [amount,ih,amount,amount]; omega

theorem permAmount {X Y : List α} (p : X.Perm Y) (f : α → Nat) :
    amount X f = amount Y f := by
  induction p with
  | nil => rfl
  | cons a h ih => rw [amount,amount,ih]
  | swap => simp only [amount]; omega
  | trans a b ha hb => exact ha.trans hb

theorem mapAmount {β : Type} (X : List α) (p : α → β) (f : β → Nat) :
    amount (X.map p) f = amount X (fun v => f (p v)) := by
  induction X with
  | nil => rfl
  | cons a X ih => rw [List.map_cons,amount,amount,ih]

theorem appendAmount (X Y : List α) (f : α → Nat) :
    amount (X++Y) f = amount X f + amount Y f := by
  induction X with
  | nil => simp [amount]
  | cons a X ih => rw [List.cons_append,amount,ih,amount]; omega

theorem filterAmount (X : List α) (p : α → Bool) :
    (X.filter p).length = amount X (fun v => if p v then 1 else 0) := by
  induction X with
  | nil => rfl
  | cons x X ih => cases e : p x <;> simp [e,amount,ih,Nat.add_comm]

variable [DecidableEq α]
def unitCost (A : List α) (i : α) : Nat := if i ∈ A then 1 else 0

theorem units {X A : List α} (hx : X.Nodup) (ha : A.Nodup) (sub : A ⊆ X) :
    amount X (unitCost A) = A.length := by
  have k : amount X (unitCost A) = (X.filter (fun u => decide (u ∈ A))).length := by
    rw [filterAmount]
    apply eqAmount
    intro x _
    simp [unitCost]
  rw [k]
  apply Nat.le_antisymm
  · apply sublen (hx.sublist List.filter_sublist)
    intro i hi
    simpa using (List.mem_filter.mp hi).2
  · apply sublen ha
    intro x h
    simp [h,sub h]

theorem permCosts {R : α → α → Prop} {X : List α} {p : α → α}
    (h : X.Nodup) (m : Matches R X X p) (f : α → Nat) :
    amount X (fun i => f (p i)) = amount X f := by
  rw [← mapAmount]
  apply permAmount
  apply perm_of_sub (nodupImage h m.1)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact (m.2 x hx).1
  · simp

def Feas (X : List α) (R : α → α → Prop) (w : α → α → Nat) (s h : α → Nat) :=
  ∀ i ∈ X, ∀ j ∈ X, R i j → h i + w i j ≤ s i + h j

def Tight (R : α → α → Prop) (w : α → α → Nat) (s h : α → Nat) (i j : α) :=
  R i j ∧ h i + w i j = s i + h j

theorem price {X : List α} {R : α → α → Prop} {w : α → α → Nat} {s h : α → Nat}
    (hd : X.Nodup) (re : ∀ i ∈ X, R i i) (fe : Feas X R w s h)
    (opt : ∀ s' h', Feas X R w s' h' → amount X s ≤ amount X s') :
    Hall (Tight R w s h) X X := by
  intro A B ha hb ax bx bad
  let N := minus X B
  have nn : N.Nodup := nd_minus hd B
  have nx : N ⊆ X := fun _ p => (mem_minus.mp p).1
  have len : N.length+B.length=X.length := len_minus hd hb bx
  let t := fun i => s i + unitCost N i - unitCost A i
  let g := fun i => h i + unitCost N i
  have exactT : ∀ i ∈ X, t i + unitCost A i = s i + unitCost N i := by
    intro i hi
    by_cases a : i ∈ A
    · by_cases b : i ∈ B
      · have m := fe i hi i hi (re i hi)
        have ne : h i + w i i ≠ s i + h i := fun e => bad i a i b ⟨re i hi,e⟩
        simp only [t,unitCost,a,if_true]
        omega
      · have n : i ∈ N := mem_minus.mpr ⟨hi,b⟩
        simp [t,unitCost,n,a]
    · simp [t,unitCost,a]
  have fg : Feas X R w t g := by
    intro i hi j hj hit
    have k := fe i hi j hj hit
    have d := exactT i hi
    dsimp only [g]
    by_cases e : h i + w i j = s i + h j
    · by_cases a : i ∈ A
      · have n : j ∈ N := mem_minus.mpr ⟨hj,fun b => bad i a j b ⟨hit,e⟩⟩
        have x : unitCost A i = 1 := by simp [unitCost,a]
        have y : unitCost N j = 1 := by simp [unitCost,n]
        omega
      · have x : unitCost A i = 0 := by simp [unitCost,a]
        omega
    · have r : unitCost A i ≤ 1 := by unfold unitCost; split <;> omega
      omega
  have L : amount X t + amount X (unitCost A) = amount X s + amount X (unitCost N) := by
    rw [← addAmount,← addAmount]
    exact eqAmount exactT
  rw [units hd ha ax,units hd nn nx] at L
  have l := opt t g fg
  omega

theorem optimum {X : List α} {R : α → α → Prop} {w : α → α → Nat}
    (hd : X.Nodup) (re : ∀ i ∈ X, R i i)
    (bounded : ∀ i ∈ X, ∀ j ∈ X, R i j → w i j ≤ 1)
    (cost : α → α → Nat) :
    ∃ (p : α → α) (s h : α → Nat), Feas X R w s h ∧
      Matches (Tight R w s h) X X p ∧ amount X s = amount X (fun v => w v (p v)) ∧
      ∀ g, Matches (Tight R w s h) X X g →
        amount X (fun i => cost i (p i)) ≤ amount X (fun i => cost i (g i)) := by
  have ex : ∃ n, ∃ s h, Feas X R w s h ∧ n = amount X s := by
    refine ⟨_,fun _ => 1,fun _ => 0,?_,rfl⟩
    intro i hi j hj t
    simpa using bounded i hi j hj t
  obtain ⟨_,⟨s,h,fe,rfl⟩,best⟩ := mins ex
  have hall := price hd re fe (fun x y h => best _ ⟨x,y,h,rfl⟩)
  obtain ⟨q,qn⟩ := matching hd hd rfl hall
  have eq : ∃ n, ∃ p, Matches (Tight R w s h) X X p ∧ n = amount X (fun i => cost i (p i)) :=
    ⟨_,q,qn,rfl⟩
  obtain ⟨_,⟨p,pn,rfl⟩,best'⟩ := mins eq
  refine ⟨p,s,h,fe,pn,?_,fun g h => best' _ ⟨g,h,rfl⟩⟩
  have r : amount X (fun i => h i + w i (p i)) = amount X (fun i => s i + h (p i)) :=
    eqAmount (fun i hi => (pn.2 i hi).2.2)
  rw [addAmount,addAmount,permCosts hd pn h] at r
  omega

omit [DecidableEq α] in
theorem exchange_rule {X : List α} {R : α → α → Prop} {w : α → α → Nat}
    {s h : α → Nat} {p : α → α} (fe : Feas X R w s h)
    (tight : Matches (Tight R w s h) X X p)
    {a b : α} (ma : a ∈ X) (mb : b ∈ X) (ab : R a (p b)) (ba : R b (p a))
    (eq : w a (p a) + w b (p b) = w a (p b) + w b (p a)) :
    Tight R w s h a (p b) ∧ Tight R w s h b (p a) := by
  have j := tight.2 a ma
  have k := tight.2 b mb
  have l := fe a ma (p b) k.1 ab
  have m := fe b mb (p a) j.1 ba
  have r := j.2.2
  have t := k.2.2
  exact ⟨⟨ab,by omega⟩,⟨ba,by omega⟩⟩

theorem optimal_pair {X : List α} {T : α → α → Prop} {p : α → α}
    {cost : α → α → Nat}
    (hd : X.Nodup) (mat : Matches T X X p)
    (opt : ∀ g, Matches T X X g →
        amount X (fun i => cost i (p i)) ≤ amount X (fun i => cost i (g i)))
    {a b : α} (ma : a ∈ X) (mb : b ∈ X)
    (ab : T a (p b)) (ba : T b (p a)) :
    cost a (p a) + cost b (p b) ≤ cost a (p b) + cost b (p a) := by
  by_cases e : a=b
  · subst a; omega
  let flip (z : α) := if z=a then b else if z=b then a else z
  have fa : flip a=b := by simp [flip]
  have fb : flip b=a := by simp [flip, Ne.symm e]
  have other : ∀ z, z ≠ a → z ≠ b → flip z=z :=
    fun z h g => by simp [flip,h,g]
  have inv : ∀ z, flip (flip z) = z := by
    intro z
    by_cases u : z=a
    · subst z; rw [fa,fb]
    by_cases v : z=b
    · subst z; rw [fb,fa]
    rw [other _ u v,other _ u v]
  have mem : ∀ z ∈ X, flip z ∈ X := by
    intro z hz
    unfold flip
    split <;> try assumption
    split <;> assumption
  let g (x : α) := p (flip x)
  have gm : Matches T X X g := by
    constructor
    · intro i hi j hj eq
      have z := mat.1 _ (mem _ hi) _ (mem _ hj) eq
      exact (inv i).symm.trans ((congrArg flip z).trans (inv j))
    · intro i hi
      refine ⟨(mat.2 _ (mem i hi)).1,?_⟩
      by_cases u : i=a
      · subst i; simp [g,fa,ab]
      by_cases v : i=b
      · subst i; simp [g,fb,ba]
      rw [show g i=p i by simp [g,other i u v]]
      exact (mat.2 i hi).2
  have m2 := (List.mem_erase_of_ne (Ne.symm e)).mpr mb
  let L := (X.erase a).erase b
  have pe : X.Perm (a::b::L) :=
    (List.perm_cons_erase ma).trans (List.Perm.cons a (List.perm_cons_erase m2))
  have h := opt g gm
  rw [permAmount pe,permAmount pe,amount,amount,amount,amount] at h
  have le : amount L (fun i => cost i (p i)) = amount L (fun i => cost i (g i)) := by
    apply eqAmount
    intro z hz
    have za : z ≠ a := fun q => hd.not_mem_erase (q ▸ List.mem_of_mem_erase hz)
    have zb : z ≠ b := fun q => (hd.erase a).not_mem_erase (q ▸ hz)
    simp [g,other z za zb]
  rw [le,show g a=p b by simp [g,fa],show g b=p a by simp [g,fb]] at h
  omega

theorem strict_cross {a b c d : Nat} (ab : a < b) (cd : c < d) :
    a*d+b*c < b*d+a*c := by
  have e := Nat.mul_lt_mul_of_pos_left cd (show 0<b-a by omega)
  have s : (b-a)*d + a*d = b*d := by rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have t : (b-a)*c + a*c = b*c := by rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  omega

def Ordered (X : List α) (R : α → α → Prop) (w : α → α → Nat) (pos : α → Nat)
    (p : α → α) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, pos a < pos b → R a (p b) → R b (p a) →
    w a (p a) + w b (p b) = w a (p b) + w b (p a) →
    pos (p a) ≤ pos (p b)

/-- Maximize reward by minimizing the integer dual price, then break ties
    to prevent any admissible strict crossing. -/
theorem assignment {X : List α} {R : α → α → Prop} {w : α → α → Nat}
    {pos : α → Nat} {limit : Nat}
    (hd : X.Nodup) (re : ∀ i ∈ X, R i i)
    (bounded : ∀ i ∈ X, ∀ j ∈ X, R i j → w i j ≤ 1)
    (below : ∀ i ∈ X, pos i ≤ limit) :
    ∃ (p : α → α) (s h : α → Nat), Feas X R w s h ∧ Matches R X X p ∧
      amount X s = amount X (fun v => w v (p v)) ∧ Ordered X R w pos p := by
  let cost := fun i j => (limit - pos i) * pos j
  obtain ⟨p,s,h,f,m,w',o⟩ := optimum hd re bounded cost
  refine ⟨p,s,h,f,⟨m.1,fun i hi => ⟨(m.2 i hi).1,(m.2 i hi).2.1⟩⟩,w',?_⟩
  intro a ha b hb t ab ba eq
  obtain ⟨c,d⟩ := exchange_rule f m ha hb ab ba eq
  have l := optimal_pair hd m o ha hb c d
  apply Nat.le_of_not_gt
  intro u
  have k := below b hb
  have i := strict_cross (show limit-pos b < limit-pos a by omega) u
  unfold cost at l
  omega

end Totals
end Weave

/- Part 2 of 6. Grid compression and the count of returns -/

namespace Weave

/-! Triangular arrays and admissible assignments. -/
abbrev State := Nat × Bool
abbrev red (u : Nat) : State := (u,false)
abbrev blue (u : Nat) : State := (u,true)

def nodes (n : Nat) := (List.range n).map red ++ (List.range n).map blue

@[simp] theorem node_mem {n : Nat} {v : State} : v ∈ nodes n ↔ v.1 < n := by
  obtain ⟨v,c⟩ := v
  cases c <;> simp [nodes,red,blue]

theorem nd_nodes (n : Nat) : (nodes n).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨nodupImage List.nodup_range ?_,nodupImage List.nodup_range ?_,?_⟩
  · intro i hi j hj e
    exact congrArg Prod.fst e
  · intro i hi j hj e
    exact congrArg Prod.fst e
  · intro a ha b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    simp [red,blue]

structure Board (n m : Nat) where
  i : Nat → Nat
  j : Nat → Nat
  color : Nat → Nat → Bool
  tariff : Nat := 0  -- extra length required on every return
  low : ∀ x, x<n → 1 ≤ i x
  ij : ∀ x, x<n → i x ≤ j x
  high : ∀ x, x<n → j x ≤ m
  incR : ∀ x y, x<y → y<n → color x y = false → i x < i y
  incB : ∀ x y, x<y → y<n → color x y = true → j x < j y

variable {n m : Nat}
namespace Board
variable (Q : Board n m)

def close (a b : Nat) := a ≤ b+1 ∧ b ≤ a+1

inductive Arc : State → State → Prop
  | idle (s) : Arc s s
  | r {v u} (vu : v<u) (clr : Q.color v u = false)
      (next : Q.i u = Q.i v+1) (cl : close (Q.j v) (Q.j u)) : Arc (red v) (red u)
  | b {v u} (vu : v<u) (clr : Q.color v u = true)
      (next : Q.j u = Q.j v+1) (cl : close (Q.i v) (Q.i u)) : Arc (blue v) (blue u)
  | turn {v} (diag : Q.i v = Q.j v) : Arc (red v) (blue v)
  | back {u v} (last : Q.j u = m) (first : Q.i v=1)
      (gap : Q.i u + Q.tariff ≤ Q.j v+1) : Arc (blue u) (red v)

def reward (s t : State) : Nat := if s.2 = true ∧ t.2 = false then 1 else 0
def pos (s : State) := if s.2 then Q.i s.1 else Q.j s.1

structure Flow where
  p : State → State
  cost : State → Nat
  ht : State → Nat
  feas : Feas (nodes n) Q.Arc reward cost ht
  mat : Matches Q.Arc (nodes n) (nodes n) p
  count : amount (nodes n) cost = amount (nodes n) (fun v => reward v (p v))
  sorted : Ordered (nodes n) Q.Arc reward Q.pos p

theorem existence : Nonempty Q.Flow := by
  have h : ∀ i ∈ nodes n, Q.pos i ≤ m := by
    intro v hv
    have g := Q.high v.1 (node_mem.mp hv)
    have d := Q.ij v.1 (node_mem.mp hv)
    unfold pos
    split <;> omega
  have small : ∀ i ∈ nodes n, ∀ j ∈ nodes n, Q.Arc i j → reward i j ≤ 1 := by
    intros
    unfold reward
    split <;> omega
  obtain ⟨p,s,g,r,t,l,k⟩ := assignment (nd_nodes n) (fun i _ => Arc.idle i) small h
  exact ⟨⟨p,s,g,r,t,l,k⟩⟩

end Board

namespace Board.Flow
variable {Q : Board n m} (f : Q.Flow)

def Good (x : Nat) := x<n ∧ f.cost (red x) = 0 ∧ f.cost (blue x) = 0

def Above (z t : Nat) := ∀ w, f.Good w → Q.j w = m → Q.i w ≤ t → f.ht (blue w) < z

theorem above_mono {r s i j : Nat} (l : r ≤ s) (k : i ≤ j) (q : f.Above r j) :
    f.Above s i :=
  fun w hw e v => Nat.lt_of_lt_of_le (q w hw e (Nat.le_trans v k)) l

theorem turn_price {u : Nat} (h : f.Good u) (e : Q.i u = Q.j u) :
    f.ht (red u) ≤ f.ht (blue u) := by
  have r := f.feas (red u) (node_mem.mpr h.1) (blue u) (node_mem.mpr h.1) (.turn e)
  rw [h.2.1] at r
  omega

theorem first_above (free : Q.tariff = 0) {u : Nat} (h : f.Good u) (e : Q.i u = 1) :
    f.Above (f.ht (red u)) (Q.j u+1) := by
  intro w hw last k
  have r := f.feas (blue w) (node_mem.mpr hw.1) (red u) (node_mem.mpr h.1)
     (.back last e (by omega))
  rw [hw.2.2, show reward (blue w) (red u)=1 by rfl] at r
  omega

theorem last_below {u : Nat} (h : f.Good u) (e : Q.j u=m) :
    ¬ f.Above (f.ht (blue u)) (Q.i u) := by
  intro a
  exact Nat.lt_irrefl _ (a u h e (Nat.le_refl _))

def Fits (u x y : Nat) :=
  (x=Q.i u ∨ x+1=Q.i u) ∧ (y=Q.j u ∨ y+1=Q.j u) ∧ x≤y ∧
  (x=Q.i u ↔ f.Above (f.ht (red u)) (y+1)) ∧
  (y=Q.j u ↔ f.Above (f.ht (blue u)) (x+1))

theorem compress {u} (h : f.Good u) : ∃ x y, f.Fits u x y := by
  have hi := Q.low u h.1
  have ij := Q.ij u h.1
  have i : Q.i u - 1+1 = Q.i u := by omega
  have j : Q.j u - 1+1 = Q.j u := by omega
  by_cases b : f.Above (f.ht (blue u)) (Q.i u)
  · by_cases a : f.Above (f.ht (red u)) (Q.j u+1)
    · by_cases d : f.Above (f.ht (blue u)) (Q.i u+1)
      · exact ⟨Q.i u,Q.j u,Or.inl rfl,Or.inl rfl,ij,iff_of_true rfl a,iff_of_true rfl d⟩
      · have t := f.above_mono (Nat.le_refl _) (Nat.le_succ _) a
        have ne : Q.i u ≠ Q.j u := by
          intro e
          exact d (f.above_mono (f.turn_price h e) (by omega) a)
        refine ⟨Q.i u,Q.j u-1,Or.inl rfl,Or.inr j,by omega,?_,iff_of_false (by omega) d⟩
        rw [j]
        exact iff_of_true rfl t
    · refine ⟨Q.i u-1,Q.j u,Or.inr i,Or.inl rfl,by omega,iff_of_false (by omega) a,?_⟩
      rw [i]
      exact iff_of_true rfl b
  · by_cases a : f.Above (f.ht (red u)) (Q.j u)
    · have ne : Q.i u ≠ Q.j u := by
        intro e
        exact b (f.above_mono (f.turn_price h e) (by omega) a)
      refine ⟨Q.i u,Q.j u-1,Or.inl rfl,Or.inr j,by omega,?_,?_⟩
      · rw [j]
        exact iff_of_true rfl a
      · exact iff_of_false (by omega) (fun e => b (f.above_mono (Nat.le_refl _) (Nat.le_succ _) e))
    · refine ⟨Q.i u-1,Q.j u-1,Or.inr i,Or.inr j,by omega,?_,?_⟩
      · rw [j]
        exact iff_of_false (by omega) a
      · rw [i]
        exact iff_of_false (by omega) b

theorem inside (free : Q.tariff = 0) {u x y} (h : f.Good u) (q : f.Fits u x y) :
    1 ≤ x ∧ x≤y ∧ y<m := by
  obtain ⟨i,j,l,r,s⟩ := q
  have hi := Q.low u h.1
  have hj := Q.high u h.1
  refine ⟨?_,l,?_⟩
  · by_cases a : Q.i u=1
    · have k := r.mpr (f.above_mono (Nat.le_refl _) (by omega) (f.first_above free h a))
      omega
    · omega
  · by_cases a : y=Q.j u
    · have k := f.above_mono (Nat.le_refl _) (show Q.i u ≤ x+1 by omega) (s.mp a)
      have ne : Q.j u ≠ m := fun e => f.last_below h e k
      omega
    · omega

theorem unique {v u x y} (hv : f.Good v) (hu : f.Good u) (lt : v<u)
    (pv : f.Fits v x y) (pu : f.Fits u x y) : False := by
  obtain ⟨iv,jv,_,rv,bv⟩ := pv
  obtain ⟨iu,ju,_,ru,bu⟩ := pu
  cases e : Q.color v u with
  | false =>
    have t := Q.incR v u lt hu.1 e
    have h : Q.Arc (red v) (red u) := .r lt e (by omega) (by unfold Board.close; omega)
    have l := f.feas (red v) (node_mem.mpr hv.1) (red u) (node_mem.mpr hu.1) h
    rw [hv.2.1] at l
    have d := ru.mpr (f.above_mono (r:=f.ht (red v)) (by omega) (Nat.le_refl _) (rv.mp (by omega)))
    omega
  | true =>
    have t := Q.incB v u lt hu.1 e
    have h : Q.Arc (blue v) (blue u) := .b lt e (by omega) (by unfold Board.close; omega)
    have l := f.feas (blue v) (node_mem.mpr hv.1) (blue u) (node_mem.mpr hu.1) h
    rw [hv.2.2] at l
    have d := bu.mpr (f.above_mono (r:=f.ht (blue v)) (by omega) (Nat.le_refl _) (bv.mp (by omega)))
    omega

def triangle : Nat → List (Nat × Nat)
  | 0 => []
  | k+1 => triangle k ++ (List.range k).map (fun x => (x+1,k))

theorem tri_size (k : Nat) : 2*(triangle k).length=k*(k-1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [triangle,List.length_append,List.length_map,List.length_range]
    have d : k*(k-1)+k=k*k := by
      cases k with
      | zero => rfl
      | succ n =>
        rw [Nat.add_sub_cancel]
        have p := Nat.mul_add (n+1) n 1
        rw [Nat.mul_one] at p
        exact p.symm
    rw [Nat.add_sub_cancel,Nat.add_mul,Nat.one_mul]
    omega

theorem tri_mem {k x y : Nat} (h : 1≤x ∧ x≤y ∧ y<k) :
    (x,y) ∈ triangle k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [triangle,List.mem_append]
    by_cases v : y=k
    · subst y
      exact Or.inr (List.mem_map.mpr ⟨x-1,List.mem_range.mpr (by omega),by simp [show x-1+1=x by omega]⟩)
    · exact Or.inl (ih (by omega))

theorem good_count (free : Q.tariff = 0) (G : List Nat) (h : G.Nodup) (sub : ∀ v ∈ G, f.Good v) :
    2*G.length ≤ m*(m-1) := by
  have ex : ∀ u, ∃ r : Nat × Nat, u ∈ G → f.Fits u r.1 r.2 := by
    intro u
    by_cases e : u ∈ G
    · obtain ⟨x,y,k⟩ := f.compress (sub u e)
      exact ⟨(x,y),fun _ => k⟩
    · exact ⟨(0,0),fun k => False.elim (e k)⟩
  let a := fun u => Classical.choose (ex u)
  have fit : ∀ u ∈ G, f.Fits u (a u).1 (a u).2 := fun u => Classical.choose_spec (ex u)
  have inj : InjOn a G := by
    intro u hu v hv e
    have h1 := fit u hu
    have h2 := fit v hv
    rw [e] at h1
    rcases Nat.lt_trichotomy u v with l|l|l
    · exact False.elim (f.unique (sub u hu) (sub v hv) l h1 h2)
    · exact l
    · exact False.elim (f.unique (sub v hv) (sub u hu) l h2 h1)
  have in_grid : G.map a ⊆ triangle m := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact tri_mem (f.inside free (sub u hu) (fit u hu))
  have b := sublen (nodupImage h inj) in_grid
  rw [List.length_map] at b
  have r := tri_size m
  omega

/-- Returning blue states index the selected paths by their last vertex. -/
def returns := (List.range n).filter (fun v => !(f.p (blue v)).2)

theorem quota (r : Nat)
    (price : ∀ G : List Nat, G.Nodup → (∀ v ∈ G, f.Good v) → 2*G.length ≤ r) :
    2*n ≤ 2*f.returns.length + r := by
  let V := List.range n
  let keep := fun i => decide (f.cost (red i) + f.cost (blue i) = 0)
  let G := V.filter keep
  let D := V.filter (fun i => !(keep i))
  have c : G.length + D.length = n := by
    have eq := (List.filter_append_perm keep V).length_eq
    rw [List.length_append] at eq
    exact eq.trans List.length_range
  have ok : ∀ v ∈ G, f.Good v := by
    intro v hv
    simp [G,V,keep] at hv
    exact ⟨hv.1,hv.2⟩
  have k := price G (List.nodup_range.sublist List.filter_sublist) ok
  have l : D.length ≤ amount (nodes n) f.cost := by
    unfold nodes D V
    rw [filterAmount,appendAmount,mapAmount,mapAmount,← addAmount]
    apply leAmount
    intro x _
    unfold keep
    simp
    split <;> omega
  have g : amount (nodes n) f.cost = f.returns.length := by
    rw [f.count]
    unfold nodes returns
    rw [appendAmount,mapAmount,mapAmount,filterAmount]
    have er : amount (List.range n) (fun i => Board.reward (red i) (f.p (red i))) = 0 := by
      induction List.range n with
      | nil => rfl
      | cons a L ih => rw [amount,ih]; rfl
    rw [er,Nat.zero_add]
    apply eqAmount
    intro i _
    simp [Board.reward,blue]
  omega

theorem count_returns (free : Q.tariff = 0) :
    2*n ≤ 2*f.returns.length + m*(m-1) := f.quota _ (f.good_count free)

end Board.Flow
end Weave

/- Part 3 of 6. Path order and endpoint alignment -/

namespace Weave
variable {n m : Nat}

namespace Board
variable (Q : Board n m)

def layer (s : State) := if s.2 then Q.j s.1 else Q.i s.1
def order (s : State) := 2*Q.pos s + if s.2 then 0 else 1

theorem distinct {u v : Nat} (um : u<n) (vm : v<n)
    (i : Q.i u=Q.i v) (j : Q.j u=Q.j v) : u=v := by
  rcases Nat.lt_trichotomy u v with lt|eq|gt
  · cases c : Q.color u v with
    | false => have := Q.incR u v lt vm c; omega
    | true => have := Q.incB u v lt vm c; omega
  · exact eq
  · cases c : Q.color v u with
    | false => have := Q.incR v u gt um c; omega
    | true => have := Q.incB v u gt um c; omega

theorem directR {u v : Nat} (um : u<n) (vm : v<n)
    (i : Q.i u+1=Q.i v) (j : Q.j u=Q.j v) :
    Q.Arc (red u) (red v) := by
  rcases Nat.lt_trichotomy u v with lt|eq|gt
  · cases c : Q.color u v with
    | false => exact .r lt c i.symm (by unfold close; omega)
    | true => have := Q.incB u v lt vm c; omega
  · subst v; omega
  · cases c : Q.color v u with
    | false => have := Q.incR v u gt um c; omega
    | true => have := Q.incB v u gt um c; omega

theorem directB {u v : Nat} (um : u<n) (vm : v<n)
    (i : Q.i u=Q.i v) (j : Q.j u+1=Q.j v) :
    Q.Arc (blue u) (blue v) := by
  rcases Nat.lt_trichotomy u v with lt|eq|gt
  · cases c : Q.color u v with
    | false => have := Q.incR u v lt vm c; omega
    | true => exact .b lt c j.symm (by unfold close; omega)
  · subst v; omega
  · cases c : Q.color v u with
    | false => have := Q.incR v u gt um c; omega
    | true => have := Q.incB v u gt um c; omega

theorem end_order {u v : Nat} (um : u<n) (vm : v<n)
    (u' : Q.j u=m) (v' : Q.j v=m) : u<v ↔ Q.i u<Q.i v := by
  constructor
  · intro lt
    cases c : Q.color u v with
    | false => exact Q.incR u v lt vm c
    | true => have := Q.incB u v lt vm c; omega
  · intro r
    rcases Nat.lt_trichotomy u v with lt|eq|gt
    · exact lt
    · subst v; omega
    · cases c : Q.color v u with
      | false => have := Q.incR v u gt um c; omega
      | true => have := Q.incB v u gt um c; omega

theorem start_order {u v : Nat} (um : u<n) (vm : v<n)
    (u' : Q.i u=1) (v' : Q.i v=1) (r : Q.j u<Q.j v) : u<v := by
  rcases Nat.lt_trichotomy u v with lt|eq|gt
  · exact lt
  · subst v; omega
  · cases c : Q.color v u with
    | false => have := Q.incR v u gt um c; omega
    | true => have := Q.incB v u gt um c; omega

end Board

namespace Board.Flow
variable {Q : Board n m} (f : Q.Flow)

def start (e : Nat) := (f.p (blue e)).1

theorem return_data {e} (me : e ∈ f.returns) :
    e<n ∧ Q.j e=m ∧ f.start e<n ∧ Q.i (f.start e)=1 ∧
    Q.i e + Q.tariff ≤ Q.j (f.start e)+1 ∧ f.p (blue e) = red (f.start e) := by
  have j := List.mem_filter.mp me
  have en := List.mem_range.mp j.1
  have h := f.mat.2 (blue e) (node_mem.mpr en)
  have a : f.start e<n := node_mem.mp h.1
  have eq : f.p (blue e)=red (f.start e) := by
    have k := j.2
    simp at k
    exact Prod.ext rfl k
  have b := h.2
  rw [eq] at b
  have q : ∀ x, Q.Arc (blue e) (red x) → Q.j e=m ∧ Q.i x=1 ∧ Q.i e + Q.tariff ≤ Q.j x+1 := by
    intro x arc
    cases arc with
    | back last first gap => exact ⟨last,first,gap⟩
  have t := q _ b
  exact ⟨en,t.1,a,t.2.1,t.2.2,eq⟩

theorem start_lt {a b} (ma : a ∈ f.returns) (mb : b ∈ f.returns) (lt : a < b) :
    Q.j (f.start a) < Q.j (f.start b) ∧ f.start a < f.start b := by
  obtain ⟨an,al,xn,xf,ga,ax⟩ := f.return_data ma
  obtain ⟨bn,bl,yn,yf,gb,byy⟩ := f.return_data mb
  have t := (Q.end_order an bn al bl).mp lt
  have a' : blue a ∈ nodes n := node_mem.mpr an
  have b' : blue b ∈ nodes n := node_mem.mpr bn
  have s : Q.j (f.start a) < Q.j (f.start b) := by
    rcases Nat.lt_trichotomy (Q.j (f.start a)) (Q.j (f.start b)) with q|e|r
    · exact q
    · have k := Q.distinct xn yn (by omega) e
      have d := f.mat.1 (blue a) a' (blue b) b' (by rw [ax,byy,k])
      have v : a=b := congrArg Prod.fst d
      omega
    · have z := f.sorted (blue a) a' (blue b) b' t
          (by rw [byy]; exact .back al yf (by omega))
          (by rw [ax]; exact .back bl xf (by omega)) (by rw [ax,byy]; rfl)
      rw [ax,byy] at z
      change Q.j (f.start a) ≤ Q.j (f.start b) at z
      omega
  exact ⟨s,Q.start_order xn yn xf yf s⟩

inductive Trip : State → Nat → List Nat → Prop
  | stop {v} (me : v ∈ f.returns) : Trip (blue v) v []
  | turn {v e l} (diag : Q.i v = Q.j v) (eq : f.p (red v)=blue v)
      (tail : Trip (blue v) e l) : Trip (red v) e l
  | r {u v e l} (uv : u<v) (clr : Q.color u v=false)
      (next : Q.i v=Q.i u+1) (cl : Board.close (Q.j u) (Q.j v))
      (eq : f.p (red u)=red v) (tail : Trip (red v) e l) : Trip (red u) e (v::l)
  | b {u v e l} (uv : u<v) (clr : Q.color u v=true)
      (next : Q.j v=Q.j u+1) (cl : Board.close (Q.i u) (Q.i v))
      (eq : f.p (blue u)=blue v) (tail : Trip (blue v) e l) : Trip (blue u) e (v::l)

theorem active {u v} (hu : u ∈ nodes n) (eq : f.p u=v) (ne : u ≠ v) :
    v ∈ nodes n ∧ f.p v ≠ v := by
  have vm : v ∈ nodes n := eq ▸ (f.mat.2 u hu).1
  exact ⟨vm,fun q => ne (f.mat.1 u hu v vm (eq.trans q.symm))⟩

def timeLeft (Q : Board n m) (s : State) :=
  2*(m-Q.layer s) + if s.2 then 0 else 1

theorem trip_exists {s : State} (mem : s ∈ nodes n) (act : f.p s≠s) :
    ∃ e l, f.Trip s e l := by
  generalize eq : timeLeft Q s = k
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    have hh : ∃ v, f.p s=v ∧ Q.Arc s v := ⟨_,rfl,(f.mat.2 s mem).2⟩
    obtain ⟨v,pe,arc⟩ := hh
    have a := f.active mem pe (fun q => act (pe.trans q.symm))
    cases arc with
    | idle => contradiction
    | @r u v h c inc cl =>
      have vn : v<n := node_mem.mp a.1
      have l := Q.high v vn
      have t := Q.ij v vn
      have e : timeLeft Q (red v)<k := by
        simp [timeLeft,layer] at eq ⊢
        omega
      obtain ⟨w,L,ok⟩ := ih _ e a.1 a.2 rfl
      exact ⟨w,v::L,.r h c inc cl pe ok⟩
    | @b u v h c inc cl =>
      have vn : v<n := node_mem.mp a.1
      have l := Q.high v vn
      have e : timeLeft Q (blue v)<k := by
        simp [timeLeft,layer] at eq ⊢
        omega
      obtain ⟨w,L,ok⟩ := ih _ e a.1 a.2 rfl
      exact ⟨w,v::L,.b h c inc cl pe ok⟩
    | @turn v diag =>
      have e : timeLeft Q (blue v)<k := by
        simp [timeLeft,layer] at eq ⊢
        omega
      obtain ⟨w,L,ok⟩ := ih _ e a.1 a.2 rfl
      exact ⟨w,L,.turn diag pe ok⟩
    | @back u v last first gap =>
      have um : u<n := node_mem.mp mem
      have me : u ∈ f.returns := List.mem_filter.mpr ⟨List.mem_range.mpr um,by rw [pe]; rfl⟩
      exact ⟨u,[],.stop me⟩

theorem go {v} (mv : v∈f.returns) : ∃ e l, f.Trip (red (f.start v)) e l := by
  obtain ⟨vn,_,_,_,_,eq⟩ := f.return_data mv
  have h := f.active (u:=blue v) (node_mem.mpr vn) eq (by simp [red,blue])
  exact f.trip_exists h.1 h.2

theorem info {s v l} (h : f.Trip s v l) :
    s.1<n ∧ v ∈ f.returns ∧ Q.layer s + l.length = m := by
  induction h with
  | stop me =>
    have k := f.return_data me
    exact ⟨k.1,me,Nat.add_zero _ |>.trans k.2.1⟩
  | turn d _ _ ih =>
    refine ⟨ih.1,ih.2.1,?_⟩
    simp [layer] at ih ⊢
    omega
  | r xy _ eq _ _ _ ih =>
    refine ⟨Nat.lt_trans xy ih.1,ih.2.1,?_⟩
    simp [layer] at ih ⊢
    omega

  | b xy _ eq _ _ _ ih =>
    refine ⟨Nat.lt_trans xy ih.1,ih.2.1,?_⟩
    simp [layer] at ih ⊢
    omega

/-- An origin is remembered while following the permutation until the next return. -/
inductive From (v : Nat) : State → Prop
  | beginAt {s} (me : v ∈ f.returns) (eq : f.p (blue v)=s) : From v s
  | next {s t} (prev : From v s) (mem : s ∈ nodes n) (eq : f.p s=t)
      (w : Board.reward s t=0) : From v t

theorem no_origin_step {u s} (mu : u∈f.returns) (ms : s∈nodes n)
    (e : f.p s = red (f.start u)) (w : Board.reward s (red (f.start u))=0) : False := by
  obtain ⟨un,_,_,_,_,g⟩ := f.return_data mu
  have q := f.mat.1 _ ms (blue u) (node_mem.mpr un) (e.trans g.symm)
  rw [q] at w
  contradiction

theorem one_origin {u v s} (a : f.From u s) (b : f.From v s) : u=v := by
  induction a with
  | beginAt m e0 =>
    cases b with
    | beginAt m' e1 =>
      obtain ⟨un,_,_,_,_,g⟩ := f.return_data m
      obtain ⟨vn,_,_,_,_,h⟩ := f.return_data m'
      have q := f.mat.1 (blue u) (node_mem.mpr un) (blue v) (node_mem.mpr vn) (e0.trans e1.symm)
      exact congrArg Prod.fst q
    | next pr mem eq w =>
      rw [(e0.symm.trans (f.return_data m).2.2.2.2.2)] at w eq
      exact False.elim (f.no_origin_step m mem eq w)
  | next pr mem eq w ih =>
    cases b with
    | beginAt m' e1 =>
      rw [(e1.symm.trans (f.return_data m').2.2.2.2.2)] at w eq
      exact False.elim (f.no_origin_step m' mem eq w)
    | next pr' mem' eq' w' =>
      have k := f.mat.1 _ mem _ mem' (eq.trans eq'.symm)
      exact ih (k.symm ▸ pr')

theorem propagate {u s v l} (r : f.Trip s v l) (o : f.From u s) :
    f.From u (blue v) := by
  induction r with
  | stop => exact o
  | @turn v e l d eq t ih =>
    have vn : v<n := (f.info t).1
    exact ih (.next o (node_mem.mpr vn) eq rfl)
  | @r a b e l ab c h d eq t ih =>
    have bn : b<n := (f.info t).1
    exact ih (.next o (node_mem.mpr (Nat.lt_trans ab bn)) eq rfl)
  | @b a b e l ab c h d eq t ih =>
    have bn : b<n := (f.info t).1
    exact ih (.next o (node_mem.mpr (Nat.lt_trans ab bn)) eq rfl)

theorem cmp_r {a b u v : Nat}
    (an : a<n) (bn : b<n) (un : u<n) (vn : v<n)
    (eq : Q.i a=Q.i b) (ord : Q.j a ≤ Q.j b)
    (x : Q.i u=Q.i a+1) (y : Q.i v=Q.i b+1)
    (c : Board.close (Q.j a) (Q.j u)) (d : Board.close (Q.j b) (Q.j v))
    (p : f.p (red a)=red u) (q : f.p (red b)=red v) : Q.j u≤Q.j v := by
  by_cases e : Q.j a=Q.j b
  · have k := Q.distinct an bn eq e
    subst b
    rw [p] at q
    have j : u=v := congrArg Prod.fst q
    rw [j]
    exact Nat.le_refl _
  by_cases l : Q.j u≤Q.j v
  · exact l
  unfold Board.close at c d
  have lt : Q.j a<Q.j b := by omega
  have t := f.sorted (red a) (node_mem.mpr an) (red b) (node_mem.mpr bn) lt
     (by rw [q]; exact Q.directR an vn (by omega) (by omega))
     (by rw [p]; exact Q.directR bn un (by omega) (by omega))
     (by rw [p,q]; rfl)
  rw [p,q] at t
  exact t

theorem cmp_b {a b u v : Nat}
    (an : a<n) (bn : b<n) (un : u<n) (vn : v<n)
    (eq : Q.j a=Q.j b) (ord : Q.i a ≤ Q.i b)
    (x : Q.j u=Q.j a+1) (y : Q.j v=Q.j b+1)
    (c : Board.close (Q.i a) (Q.i u)) (d : Board.close (Q.i b) (Q.i v))
    (p : f.p (blue a)=blue u) (q : f.p (blue b)=blue v) : Q.i u≤Q.i v := by
  by_cases e : Q.i a=Q.i b
  · have k := Q.distinct an bn e eq
    subst b
    rw [p] at q
    have j : u=v := congrArg Prod.fst q
    rw [j]
    exact Nat.le_refl _
  by_cases l : Q.i u≤Q.i v
  · exact l
  unfold Board.close at c d
  have lt : Q.i a<Q.i b := by omega
  have t := f.sorted (blue a) (node_mem.mpr an) (blue b) (node_mem.mpr bn) lt
     (by rw [q]; exact Q.directB an vn (by omega) (by omega))
     (by rw [p]; exact Q.directB bn un (by omega) (by omega))
     (by rw [p,q]; rfl)
  rw [p,q] at t
  exact t

theorem final_pos {s v l} (r : f.Trip s v l) (q : l.length=0) : Q.pos s = Q.i v := by
  induction r with
  | stop => rfl
  | turn d _ _ ih =>
    simp only [pos] at ih ⊢
    simpa [d] using ih q
  | r => simp at q
  | b => simp at q

theorem ordered_end {s x l} (a : f.Trip s x l)
    {t y r} (b : f.Trip t y r) (same : Q.layer s=Q.layer t) (rank : Q.order s≤Q.order t) :
    Q.i x ≤ Q.i y := by
  induction a generalizing t y r with
  | @stop v mv =>
    have vl := (f.return_data mv).2.1
    have p := (f.info b).2.2
    change Q.j v=Q.layer t at same
    have z := f.final_pos b (by omega)
    change 2*Q.i v+0 ≤ 2*Q.pos t+(if t.2 then 0 else 1) at rank
    split at rank <;> omega
  | @turn v x l d eq tail ih =>
    apply ih b
    · change Q.j v=Q.layer t
      rw [← d]
      exact same
    · change 2*Q.j v+1≤Q.order t at rank
      change 2*Q.i v+0≤Q.order t
      omega
  | @r a u x l au c x1 c1 q rest ih =>
    have un : u<n := (f.info rest).1
    have an := Nat.lt_trans au un
    have hi := Q.ij a an
    have last := Q.high u un
    have low := Q.ij u un
    have tn := (f.info b).1
    cases b with
    | @stop v mv =>
      have h := (f.return_data mv).2.1
      change Q.i a=Q.j y at same
      omega
    | @turn v y l d eq oth =>
      have vn : v<n := tn
      change Q.i a=Q.i v at same
      change 2*Q.j a+1≤2*Q.j v+1 at rank
      have e := Q.distinct an vn same (by omega)
      subst v
      rw [q] at eq
      simp [red,blue] at eq
    | @r b v y L bv c2 z d p tail =>
      have vn : v<n := (f.info tail).1
      change Q.i a=Q.i b at same
      change 2*Q.j a+1≤2*Q.j b+1 at rank
      have l := f.cmp_r an (Nat.lt_trans bv vn) un vn same (by omega) x1 z c1 d q p
      exact ih tail (show Q.i u=Q.i v by omega) (show 2*Q.j u+1≤2*Q.j v+1 by omega)
    | @b b v y L bv c2 z d p tail =>
      have h := Q.ij b (Nat.lt_trans bv ((f.info tail).1))
      change Q.i a=Q.j b at same
      change 2*Q.j a+1 ≤ 2*Q.i b+0 at rank
      omega
  | @b a u x l au c x1 c1 q rest ih =>
    have un : u<n := (f.info rest).1
    have an := Nat.lt_trans au un
    have hi := Q.high u un
    have low := Q.ij u un
    have tn := (f.info b).1
    cases b with
    | @stop v mv =>
      have h := (f.return_data mv).2.1
      change Q.j a=Q.j y at same
      omega
    | @r b v y L bv c2 z d p tail =>
      have h := Q.ij v (f.info tail).1
      change Q.j a=Q.i b at same
      exact ih tail (show Q.j u=Q.i v by omega) (show 2*Q.i u+0 ≤ 2*Q.j v+1 by omega)
    | @b b v y L bv c2 z d p tail =>
      have vn : v<n := (f.info tail).1
      change Q.j a=Q.j b at same
      change 2*Q.i a+0≤2*Q.i b+0 at rank
      have l := f.cmp_b an (Nat.lt_trans bv vn) un vn same (by omega) x1 z c1 d q p
      exact ih tail (show Q.j u=Q.j v by omega) (show 2*Q.i u+0≤2*Q.i v+0 by omega)
    | @turn b y L diag eq oth =>
      change Q.j a=Q.i b at same
      change 2*Q.i a+0≤2*Q.j b+1 at rank
      cases oth with
      | stop mv =>
        have h := (f.return_data mv).2.1
        omega
      | @b _ v _ _ bv c2 z d p tail =>
        have vn : v<n := (f.info tail).1
        have l := f.cmp_b an (Nat.lt_trans bv vn) un vn (by omega) (by omega) x1 z c1 d q p
        exact ih tail (show Q.j u=Q.j v by omega) (show 2*Q.i u+0≤2*Q.i v+0 by omega)

theorem transport {u v a b l r}
    (mu : u ∈ f.returns) (mv : v ∈ f.returns) (uv : u<v)
    (x : f.Trip (red (f.start u)) a l) (y : f.Trip (red (f.start v)) b r) : a < b := by
  have ax := (f.info x).2.1
  have byy := (f.info y).2.1
  have ne : a ≠ b := by
    intro e
    subst b
    have p := f.propagate x (.beginAt mu (f.return_data mu).2.2.2.2.2)
    have q := f.propagate y (.beginAt mv (f.return_data mv).2.2.2.2.2)
    have := f.one_origin p q
    omega
  have cmp := f.ordered_end x y (by
    change Q.i (f.start u)=Q.i (f.start v)
    rw [(f.return_data mu).2.2.2.1,(f.return_data mv).2.2.2.1])
    (by
      change 2*Q.j (f.start u)+1 ≤ 2*Q.j (f.start v)+1
      have t := (f.start_lt mu mv uv).1
      omega)
  have a' := f.return_data ax
  have b' := f.return_data byy
  have e := (Q.end_order b'.1 a'.1 b'.2.1 a'.2.1).mp
  omega

/-- A nonidentity move would generate an unbounded monotone orbit. -/
theorem laced_return {u v l} (mu : u∈f.returns)
    (x : f.Trip (red (f.start u)) v l) : u=v := by
  have up : ∀ k, ∀ {a b l}, n-a=k → a ∈ f.returns → f.Trip (red (f.start a)) b l → ¬a<b := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro a b l eq ma h lt
      have mb := (f.info h).2.1
      have bn := (f.return_data mb).1
      obtain ⟨c,L,r⟩ := f.go mb
      have z := f.transport ma mb lt h r
      exact ih (n-b) (by omega) rfl mb r z
  have down : ∀ k, ∀ {b l}, k ∈ f.returns → f.Trip (red (f.start k)) b l → ¬b<k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro b l ma h lt
      have mb := (f.info h).2.1
      obtain ⟨c,L,r⟩ := f.go mb
      have z := f.transport mb ma lt r h
      exact ih b lt mb r z
  have h₁ := up _ rfl mu x
  have h₂ := down _ mu x
  omega

theorem aligned {u : Nat} (mu : u∈f.returns) : ∃ l, f.Trip (red (f.start u)) u l := by
  obtain ⟨v,l,g⟩ := f.go mu
  have e := f.laced_return mu g
  subst v
  exact ⟨l,g⟩

end Board.Flow
end Weave

/- Part 4 of 6. Paths and the two choices of coordinates -/

namespace Weave

/-! Reduction of an arbitrary coloring without four-caps.
    true means cup for triples. For derived edges false is red, true blue.
    In Cup n z u l the initial vertex u is stored separately from the list l.
    The number of vertices in this cup is l.length + 1. -/

abbrev Triples := Nat → Nat → Nat → Bool
abbrev Edges := Nat → Nat → Bool

def test (z : Triples) (u v : Nat) : List Nat → Prop
  | [] => True
  | w::_ => z u v w = true

def Cup (n : Nat) (z : Triples) (u : Nat) : List Nat → Prop
  | [] => u<n
  | v::l => u<v ∧ Cup n z v l ∧ test z u v l

def finish (u : Nat) : List Nat → Nat
  | [] => u
  | v::l => finish v l

def HasCup (n : Nat) (z : Triples) (u v k : Nat) :=
  ∃ l, Cup n z u l ∧ finish u l=v ∧ l.length+1=k

def NoCap4 (n : Nat) (z : Triples) :=
  ∀ a b c d, a<b → b<c → c<d → d<n → z a b c = true ∨ z b c d = true

def NoLong (n : Nat) (z : Triples) (m : Nat) :=
  ∀ u l, Cup n z u l → l.length ≠ m

def Laced (n : Nat) (z : Triples) (m u v : Nat) :=
  HasCup n z u v m ∧ ∃ a b x y, HasCup n z x u a ∧ HasCup n z v y b ∧ a+b=m

/-- List of distinct ends and a start for each end. The interweaving
    convention allows equality between the later start and earlier end. -/
def Family (n : Nat) (z : Triples) (m : Nat) (ends : List Nat) (starts : Nat → Nat) :=
  ends.Nodup ∧ (∀ v ∈ ends, Laced n z m (starts v) v) ∧
  ∀ u ∈ ends, ∀ v ∈ ends, u<v → starts u < starts v ∧ starts v ≤ u

variable {n m : Nat} {z : Triples} {c : Edges}

theorem cupBound {u l} (ok : Cup n z u l) : u + l.length < n := by
  induction l generalizing u with
  | nil => simpa [Cup] using ok
  | cons v l ih =>
    have h := ih ok.2.1
    have e := ok.1
    rw [List.length_cons]
    omega

theorem cup_first {u v l} (ok : Cup n z u (v::l)) : Cup n z u [v] := by
  have h := cupBound ok.2.1
  exact ⟨ok.1,show v<n by omega,trivial⟩

theorem shorten_end {u l} (ok : Cup n z u l) {k} (le : k≤l.length) :
    ∃ x, HasCup n z x (finish u l) (k+1) := by
  induction l generalizing u with
  | nil =>
    have h : k=0 := by simpa using le
    exact ⟨u,[],ok,rfl,by simp [h]⟩
  | cons v l ih =>
    by_cases t : k=(v::l).length
    · exact ⟨u,v::l,ok,rfl,by rw [t]⟩
    rw [List.length_cons] at t le
    exact ih ok.2.1 (by omega)

theorem shorten_start {u l} (ok : Cup n z u l) {k} (le : k≤l.length) :
    ∃ q, Cup n z u q ∧ q.length=k ∧ (∀ v, test z v u l → test z v u q) := by
  induction l generalizing k u with
  | nil =>
    have h : k=0 := by simpa using le
    exact ⟨[],ok,by simp [h],fun _ _ => trivial⟩
  | cons v l ih =>
    cases k with
    | zero =>
      have t := cupBound ok
      exact ⟨[],show u<n by omega,rfl,fun _ _ => trivial⟩
    | succ k =>
      rw [List.length_cons] at le
      obtain ⟨q,g,h,p⟩ := ih ok.2.1 (k:=k) (by omega)
      exact ⟨v::q,⟨ok.1,g,p u ok.2.2⟩,by simp [h],fun _ e => e⟩

open Classical

/-- The edge xy is blue precisely if it begins a three-cap. -/
noncomputable def mark (n : Nat) (z : Triples) : Edges :=
  fun x y => decide (∃ w, y<w ∧ w<n ∧ z x y w=false)

theorem turnOK (cap : NoCap4 n z) {u v w}
    (h : u<v) (g : v<w) (t : w<n) (l : mark n z u v ≤ mark n z v w) :
    z u v w=true := by
  cases e : z u v w with
  | true => rfl
  | false =>
    have a : mark n z u v = true := decide_eq_true ⟨w,g,t,e⟩
    have b : mark n z v w = false := by
      unfold mark
      apply decide_eq_false
      rintro ⟨x,k,b,r⟩
      have d := cap u v w x h g k b
      simp [e,r] at d
    rw [a,b] at l
    contradiction

/-- A path of k edges from u to v with colors nondecreasing
    between its lower and upper bounds p,q. -/
inductive Run (n : Nat) (c : Edges) (q : Bool) : Bool → Nat → Nat → Nat → Prop
  | stop {u p} (mem : u<n) (le : p≤q) : Run n c q p u u 0
  | step {u x v k p} (inc : u<x) (le : p≤c u x)
      (rest : Run n c q (c u x) x v k) : Run n c q p u v (k+1)

namespace Run
variable {r p q : Bool} {u v x k j : Nat}

theorem range (h : Run n c q p u v k) : u+k ≤ v ∧ v<n ∧ p≤q := by
  induction h with
  | stop m l => exact ⟨by omega,m,l⟩
  | step e l rest ih => exact ⟨by omega,ih.2.1,Bool.le_trans l ih.2.2⟩

theorem mono (h : Run n c q p u v k) (le : r≤p) : Run n c q r u v k := by
  cases h with
  | stop m l => exact .stop m (Bool.le_trans le l)
  | step e l t => exact .step e (Bool.le_trans le l) t

theorem upper (h : Run n c q p u v k) (le : q≤r) : Run n c r p u v k := by
  induction h with
  | stop m l => exact .stop m (Bool.le_trans l le)
  | step e l _ ih => exact .step e l ih

theorem join (a : Run n c q p u v k) (b : Run n c r q v x j) :
    Run n c r p u x (k+j) := by
  induction a with
  | stop m l => rw [Nat.zero_add]; exact b.mono l
  | step e l _ ih =>
    rw [Nat.succ_add]
    exact .step e l (ih b)

theorem makeCup (cap : NoCap4 n z) (r : Run n (mark n z) q p u v k) :
    ∃ l, Cup n z u l ∧ finish u l=v ∧ l.length=k ∧
      ∀ x, x<u → mark n z x u ≤ p → test z x u l := by
  induction r with
  | stop m l => exact ⟨[],m,rfl,rfl,fun _ _ _ => trivial⟩
  | @step x y v d p xy le t ih =>
    obtain ⟨l,h,e,g,b⟩ := ih
    have yn : y<n := by have q := t.range; omega
    exact ⟨y::l,⟨xy,h,b x xy (by exact Bool.le_refl _)⟩,e,by simp [g],
      fun a ax ae => turnOK cap ax xy yn (Bool.le_trans ae le)⟩

theorem cup (cap : NoCap4 n z) (r : Run n (mark n z) q p u v k) :
    HasCup n z u v (k+1) := by
  obtain ⟨l,h,e,g,_⟩ := makeCup cap r
  exact ⟨l,h,e,by omega⟩

theorem small (cap : NoCap4 n z) (cup : NoLong n z m) (r : Run n (mark n z) q p u v k) :
    k < m := by
  obtain ⟨l,h,e,g,_⟩ := makeCup cap r
  apply Nat.lt_of_not_ge
  intro le
  obtain ⟨s,⟨t,ok,_,len⟩⟩ := shorten_end h (k:=m) (by omega)
  exact cup s t ok (by omega)

end Run

/-- The least upper bound of edge counts, used only with a finite bound. -/
def Limit (D : Nat → Prop) (v : Nat) :=
  ∀ k, D k → k ≤ v

noncomputable def longest (D : Nat → Prop) (b : Nat) :=
  Classical.choose (mins (P:=fun t => ∀ k, k≤b → D k → k≤t)
    ⟨b,fun _ h _ => h⟩)

theorem longestRule (D : Nat → Prop) (b : Nat) (zero : D 0) (bound : Limit D b) :
    Limit D (longest D b) ∧ D (longest D b) := by
  have g := Classical.choose_spec (mins (P:=fun t => ∀ k, k≤b → D k → k≤t)
    ⟨b,fun _ h _ => h⟩)
  let L := longest D b
  have t : Limit D L := fun k dk => g.1 k (bound k dk) dk
  refine ⟨t,?_⟩
  change D L
  by_cases a : L=0
  · rw [a]; exact zero
  apply Classical.byContradiction
  intro neg
  have m : L≤L-1 := g.2 (L-1) (by
    intro k _ h
    have n : k ≠ L := fun e => neg (e ▸ h)
    have v := t k h
    omega)
  omega

noncomputable def ending (n : Nat) (c : Edges) (q : Bool) (v : Nat) :=
  longest (fun k => ∃ u, Run n c q false u v k) n

noncomputable def starting (n : Nat) (c : Edges) (p : Bool) (u : Nat) :=
  longest (fun k => ∃ v, Run n c true p u v k) n

theorem end_rule (n : Nat) (c : Edges) (q : Bool) {v : Nat} (hv : v<n) :
    Limit (fun k => ∃ u, Run n c q false u v k) (ending n c q v) ∧
    ∃ u, Run n c q false u v (ending n c q v) := by
  apply longestRule
  · exact ⟨v,.stop hv (Bool.false_le _)⟩
  · rintro k ⟨u,h⟩
    have p := h.range
    omega

theorem start_rule (n : Nat) (c : Edges) (p : Bool) {u : Nat} (hu : u<n) :
    Limit (fun k => ∃ v, Run n c true p u v k) (starting n c p u) ∧
    ∃ v, Run n c true p u v (starting n c p u) := by
  apply longestRule
  · exact ⟨u,.stop hu (Bool.le_true _)⟩
  · rintro k ⟨v,h⟩
    have e := h.range
    omega

theorem rank_order (n : Nat) (c : Edges) {v} (mem : v<n) :
    ending n c false v ≤ ending n c true v ∧ starting n c true v ≤ starting n c false v := by
  obtain ⟨u,L⟩ := (end_rule n c false mem).2
  obtain ⟨w,R⟩ := (start_rule n c true mem).2
  exact ⟨(end_rule n c true mem).1 _ ⟨u,L.upper (Bool.le_true _)⟩,
    (start_rule n c false mem).1 _ ⟨w,R.mono (Bool.false_le _)⟩⟩

theorem rank_sum (cap : NoCap4 n z) (cup : NoLong n z m) (p : Bool) {u} (mem : u<n) :
    ending n (mark n z) p u + starting n (mark n z) p u < m := by
  obtain ⟨a,h⟩ := (end_rule n (mark n z) p mem).2
  obtain ⟨b,g⟩ := (start_rule n (mark n z) p mem).2
  exact Run.small cap cup (h.join g)

theorem grow {a b : Nat} (ab : a<b) (bn : b<n) {p : Bool} (eq : c a b=p) :
    ending n c p a < ending n c p b ∧ starting n c p b < starting n c p a := by
  have an := Nat.lt_trans ab bn
  obtain ⟨u,r⟩ := (end_rule n c p an).2
  obtain ⟨v,s⟩ := (start_rule n c p bn).2
  have edge : Run n c p p a b 1 :=
    .step ab (by rw [eq]; exact Bool.le_refl _) (.stop bn (by rw [eq]; exact Bool.le_refl _))
  have h := (end_rule n c p bn).1 _ ⟨u,r.join edge⟩
  have g := (start_rule n c p an).1 _ ⟨v,edge.join s⟩
  omega

/-- All possible starts of a full-length run precede all possible ends. -/
theorem separate (cap : NoCap4 n z) (cup : NoLong n z m) {u v}
    (un : u<n) (vn : v<n)
    (first : starting n (mark n z) false u + 1=m)
    (last : ending n (mark n z) true v + 1=m) : u≤v := by
  apply Nat.le_of_not_gt
  intro t
  cases e : mark n z v u with
  | false =>
    have h := (grow t un e).2
    have b := rank_sum cap cup false vn
    omega
  | true =>
    have h := (grow t un e).1
    have b := rank_sum cap cup true un
    omega

def Early (n m : Nat) (c : Edges) (u : Nat) :=
  ∃ v, u≤v ∧ v<n ∧ starting n c false v + 1=m

noncomputable def slot (n m : Nat) (c : Edges) (p : Bool) (u : Nat) :=
  if Early n m c u then ending n c p u + 1 else m - starting n c p u

theorem slot_less (cap : NoCap4 n z) (cup : NoLong n z m)
    {a b : Nat} (ab : a<b) (bn : b<n) {p : Bool} (eq : mark n z a b=p) :
    slot n m (mark n z) p a < slot n m (mark n z) p b := by
  have r := grow ab bn eq
  have x := rank_sum cap cup p (Nat.lt_trans ab bn)
  have y := rank_sum cap cup p bn
  have h : Early n m (mark n z) b → Early n m (mark n z) a := by
    rintro ⟨v,k,l,z⟩
    exact ⟨v,by omega,l,z⟩
  unfold slot
  split <;> split <;> first | omega | contradiction | solve_by_elim

theorem slot_range (cap : NoCap4 n z) (cup : NoLong n z m) {u} (un : u<n) :
    1 ≤ slot n m (mark n z) false u ∧
    slot n m (mark n z) false u ≤ slot n m (mark n z) true u ∧
    slot n m (mark n z) true u ≤ m := by
  have a := rank_sum cap cup false un
  have b := rank_sum cap cup true un
  have t := rank_order n (mark n z) un
  unfold slot
  by_cases h : Early n m (mark n z) u
  · simp only [if_pos h]; omega
  · simp only [if_neg h]; omega

noncomputable def layout (cap : NoCap4 n z) (cup : NoLong n z m) : Board n m where
  color := mark n z
  i := slot n m (mark n z) false
  j := slot n m (mark n z) true
  low := fun _ h => (slot_range cap cup h).1
  ij := fun _ h => (slot_range cap cup h).2.1
  high := fun _ h => (slot_range cap cup h).2.2
  incR := fun _ _ h hn e => slot_less cap cup h hn e
  incB := fun _ _ h hn e => slot_less cap cup h hn e

theorem first_coord (cap : NoCap4 n z) (cup : NoLong n z m)
    {v} (vn : v<n) (a : (layout cap cup).i v=1) :
    (layout cap cup).j v=ending n (mark n z) true v + 1 := by
  change slot n m (mark n z) false v=1 at a
  change slot n m (mark n z) true v=_
  unfold slot at a ⊢
  by_cases t : Early n m (mark n z) v
  · rw [if_pos t]
  · rw [if_neg t] at a
    exact False.elim (t ⟨v,Nat.le_refl _,vn,by omega⟩)

theorem last_coord (cap : NoCap4 n z) (cup : NoLong n z m)
    {v} (vn : v<n) (b : (layout cap cup).j v=m) :
    (layout cap cup).i v + starting n (mark n z) false v=m := by
  change slot n m (mark n z) true v=m at b
  change slot n m (mark n z) false v+_=_
  have r := rank_sum cap cup false vn
  unfold slot at b ⊢
  by_cases t : Early n m (mark n z) v
  · rw [if_pos t] at b ⊢
    obtain ⟨a,h,k,l⟩ := t
    have u := separate cap cup k vn l b
    have e : v=a := by omega
    subst a
    omega
  · rw [if_neg t]
    omega

end Weave

/- Part 5 of 6. Construction of the family -/

namespace Weave
variable {n m : Nat} {z : Triples}

theorem follow {Q : Board n m} {f : Q.Flow} {s v l}
    (r : f.Trip s v l) : Run n Q.color true s.2 s.1 v l.length := by
  induction r with
  | stop me => exact .stop (f.return_data me).1 (Bool.le_true _)
  | turn d eq t ih => exact ih.mono (Bool.false_le _)
  | r xy c _ _ _ _ ih =>
    exact .step xy (Bool.false_le _) (by rw [c]; exact ih)
  | b xy c _ _ _ _ ih =>
    exact .step xy (by rw [c]; exact Bool.le_true _) (by rw [c]; exact ih)

theorem enough (cap : NoCap4 n z) (cup : NoLong n z m) (hm : 2 ≤ m)
    {u v} (un : u<n) (vn : v<n) (x : (layout cap cup).i u=1)
    (y : (layout cap cup).j v=m) (gap : (layout cap cup).i v ≤ (layout cap cup).j u+1) :
    ∃ a b i j, HasCup n z i u a ∧ HasCup n z v j b ∧ a+b=m := by
  have A := first_coord cap cup un x
  have B := last_coord cap cup vn y
  let k := ending n (mark n z) true u
  let d := starting n (mark n z) false v
  have q : m ≤ k+d+2 := by unfold k d; omega
  obtain ⟨i,l⟩ := (end_rule n (mark n z) true un).2
  obtain ⟨j,r⟩ := (start_rule n (mark n z) false vn).2
  obtain ⟨L,cl,eL,zL⟩ := Run.cup cap l
  obtain ⟨R,cr,eR,zR⟩ := Run.cup cap r
  have pl : L.length=k := by unfold k; omega
  have pr : R.length=d := by unfold d; omega
  let a := min k (m-2)
  let b := m-2-a
  have la : a≤L.length := by unfold a; omega
  have lb : b≤R.length := by unfold b a; omega
  obtain ⟨x',l'⟩ := shorten_end cl la
  obtain ⟨R',h',e',_⟩ := shorten_start cr lb
  rw [eL] at l'
  exact ⟨a+1,b+1,x',finish v R',l',⟨R',h',rfl,by omega⟩,by unfold b a; omega⟩

theorem full {u} (cap : NoCap4 n z) (cup : NoLong n z m)
    (f : (layout cap cup).Flow) (mu : u∈f.returns) :
    Run n (mark n z) true false (f.start u) u (m-1) := by
  obtain ⟨l,q⟩ := f.aligned mu
  have k := (f.info q).2.2
  have a := (f.return_data mu).2.2.2.1
  change (layout cap cup).i (f.start u) + l.length=m at k
  rw [show m-1=l.length by omega]
  exact follow q

theorem full_starts {u} (cap : NoCap4 n z) (cup : NoLong n z m)
    (f : (layout cap cup).Flow) (mu : u∈f.returns) :
    starting n (mark n z) false (f.start u)+1=m ∧ ending n (mark n z) true u+1=m := by
  have r := full cap cup f mu
  obtain ⟨un,_,xn,_,_,_⟩ := f.return_data mu
  have e := (start_rule n (mark n z) false xn).1 _ ⟨_,r⟩
  have d := (end_rule n (mark n z) true un).1 _ ⟨_,r⟩
  have s := rank_sum cap cup false xn
  have t := rank_sum cap cup true un
  omega

theorem construct (hm : 2≤m) (cap : NoCap4 n z) (cup : NoLong n z m)
    (f : (layout cap cup).Flow) : Family n z m f.returns f.start := by
  refine ⟨List.nodup_range.sublist List.filter_sublist,?_,?_⟩
  · intro u mu
    obtain ⟨un,y,xn,x,g,_⟩ := f.return_data mu
    have p := Run.cup cap (full cap cup f mu)
    rw [show m-1+1=m by omega] at p
    exact ⟨p,enough cap cup hm xn un x y (by simpa [layout] using g)⟩
  · intro u hu v hv t
    have a := (f.return_data hv).2.2.1
    have b := (f.return_data hu).1
    have c := (full_starts cap cup f hv).1
    have d := (full_starts cap cup f hu).2
    exact ⟨(f.start_lt hu hv t).2,separate cap cup a b c d⟩

/-- At least n - m(m-1)/2 mutually interweaved, laced m-cups in every
    instance with n vertices, no four-cap and no (m+1)-cup. -/
theorem interweaved (n m : Nat) (z : Triples) (hm : 2≤m)
    (cap : NoCap4 n z) (cup : NoLong n z m) :
    ∃ ends starts, Family n z m ends starts ∧ n ≤ ends.length + m*(m-1)/2 := by
  obtain ⟨f⟩ := (layout cap cup).existence
  have k := f.count_returns rfl
  exact ⟨f.returns,f.start,construct hm cap cup f,by omega⟩

/-- Conjecture 5 in the arXiv version. Here r=m+1 is the forbidden
    cup size. We allow an arbitrary number of extra points. -/
theorem baek_conjecture_5 (n r k : Nat) (z : Triples) (hr : 3≤r)
    (cap : NoCap4 n z) (cup : NoLong n z (r-1))
    (size : (r-1)*(r-2)/2+k ≤ n) :
    ∃ ends starts, Family n z (r-1) ends starts ∧ k ≤ ends.length := by
  obtain ⟨e,s,h,q⟩ := interweaved n (r-1) z (by omega) cap cup
  rw [show r-1-1=r-2 by omega] at q
  exact ⟨e,s,h,by omega⟩

#print axioms interweaved
#print axioms baek_conjecture_5
end Weave

/- Part 6 of 6. Two interweaved laced cups and a common chord -/

namespace Weave
open Classical
variable {n m : Nat} {z : Triples}

/-! Recovering the four-cap case of the Erdős--Tuza--Valtr problem.
    The two interweaving arguments follow Baek, Lemmas 5.1 and 5.2. -/

def Chord (n : Nat) (z : Triples) (m : Nat) :=
  ∃ p q r, p<q ∧ q<r ∧ z p q r=false ∧ HasCup n z p r m

theorem cupEnds {u l} (ok : Cup n z u l) : u≤finish u l ∧ finish u l<n := by
  induction l generalizing u with
  | nil => exact ⟨Nat.le_refl _,ok⟩
  | cons v l ih =>
    have p := ih ok.2.1
    exact ⟨Nat.le_trans (Nat.le_of_lt ok.1) p.1,p.2⟩

theorem orderedCup {a b k} (p : HasCup n z a b k) :
    a<n ∧ b<n ∧ (2≤k → a<b) := by
  obtain ⟨l,h,rfl,rfl⟩ := p
  have q := cupEnds h
  refine ⟨by omega,q.2,?_⟩
  cases l with
  | nil => simp
  | cons v l =>
    intro _
    exact Nat.lt_of_lt_of_le h.1 (cupEnds h.2.1).1

theorem rightBlue (cap : NoCap4 n z) {p q} (pq : p<q)
    (b : mark n z p q=true) : ∀ y, y<p → z y p q=true := by
  unfold mark at b
  obtain ⟨w,qw,wn,h⟩ := of_decide_eq_true b
  intro y yp
  rcases cap y p q w yp pq qw wn with l|l
  · exact l
  · rw [h] at l; contradiction

theorem leftRed {u v l} (h : Cup n z v l) (uv : u<v) (r : mark n z u v=false) :
    Cup n z u (v::l) := by
  refine ⟨uv,h,?_⟩
  cases l with
  | nil => trivial
  | cons w g =>
    have wn := cupBound h.2.1
    change z u v w=true
    cases q : z u v w with
    | true => rfl
    | false =>
      have t : mark n z u v=true := by
        unfold mark
        exact decide_eq_true ⟨w,h.1,by omega,q⟩
      rw [r] at t
      contradiction

theorem splice {u v w l g} (a : Cup n z u l) (e : finish u l=v)
    (b : Cup n z v (w::g)) (good : ∀ x, x<v → z x v w = true) :
    Cup n z u (l++(w::g)) := by
  induction l generalizing u with
  | nil =>
    change u=v at e
    subst v
    exact b
  | cons t l ih =>
    rw [List.cons_append]
    refine ⟨a.1,ih a.2.1 e,?_⟩
    cases l with
    | nil =>
      change t=v at e
      subst v
      exact good u a.1
    | cons x l => exact a.2.2

theorem firstBlue (cup : NoLong n z m) {p q s} (pq : p<q)
    (h : HasCup n z q s m) : mark n z p q=true := by
  obtain ⟨l,t,e,L⟩ := h
  cases c : mark n z p q with
  | true => rfl
  | false => exact False.elim (cup p (q::l) (leftRed t pq c) L)

theorem lastRed (cap : NoCap4 n z) (cup : NoLong n z m) {p r s}
    (rs : r<s) (sn : s<n) (h : HasCup n z p r m) : mark n z r s=false := by
  obtain ⟨l,t,e,L⟩ := h
  cases c : mark n z r s with
  | false => rfl
  | true =>
    have ext := splice t e (w:=s) (g:=[]) ⟨rs,sn,trivial⟩ (rightBlue cap rs c)
    exact False.elim (cup _ _ ext (by simpa using L))

theorem bracket (cap : NoCap4 n z) (cup : NoLong n z m) {p q r}
    (pq : p<q) (qr : q<r) (lace : Laced n z m p r)
    (left : mark n z p q = true) (right : mark n z q r = false) : Chord n z m := by
  cases g : z p q r with
  | false => exact ⟨p,q,r,pq,qr,g,lace.1⟩
  | true =>
    obtain ⟨a,b,x,y,⟨l,h,el,k⟩,⟨u,t,er,j⟩,size⟩ := lace.2
    have hq := leftRed t qr right
    have e : Cup n z p (q::r::u) := ⟨pq,hq,g⟩
    have bad := splice h el e (rightBlue cap pq left)
    apply False.elim
    apply cup _ _ bad
    rw [List.length_append,List.length_cons,List.length_cons]
    omega

theorem finish_append (a : Nat) (l g : List Nat) :
    finish a (l++g) = finish (finish a l) g := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => exact ih x

theorem dropLast {p l r} (ok : Cup n z p (l++[r])) :
    Cup n z p l ∧ finish p l<r := by
  induction l generalizing p with
  | nil =>
    have pn := cupBound ok
    exact ⟨show p<n by omega,ok.1⟩
  | cons x l ih =>
    have t := ih ok.2.1
    refine ⟨⟨ok.1,t.1,?_⟩,t.2⟩
    cases l with
    | nil => trivial
    | cons w g => exact ok.2.2

theorem extendAt {p l r s} (ok : Cup n z p (l++[r]))
    (rs : r<s) (sn : s<n) (t : z (finish p l) r s=true) :
    Cup n z p (l++[r,s]) := by
  induction l generalizing p with
  | nil => exact ⟨ok.1,⟨rs,sn,trivial⟩,t⟩
  | cons a l ih =>
    refine ⟨ok.1,ih ok.2.1 t,?_⟩
    cases l <;> exact ok.2.2

theorem remove_last {l : List Nat} (h : l ≠ []) : ∃ t r, l=t++[r] := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    by_cases g : l=[]
    · subst l; exact ⟨[],x,rfl⟩
    obtain ⟨t,r,e⟩ := ih g
    exact ⟨x::t,r,by rw [e];rfl⟩

theorem touching (cap : NoCap4 n z) (cup : NoLong n z m) (hm : 2 ≤ m)
    {p r s} (P : HasCup n z p r m) (Q : HasCup n z r s m) : Chord n z m := by
  have pr := (orderedCup P).2.2 hm
  have rs := (orderedCup Q).2.2 hm
  have sn := (orderedCup Q).2.1
  obtain ⟨l,H,e,k⟩ := P
  have ne : l ≠ [] := by intro x; rw [x] at k; simp at k; omega
  obtain ⟨l',r',rfl⟩ := remove_last ne
  rw [finish_append] at e
  change r'=r at e
  subst r'
  have T := dropLast H
  obtain ⟨g,F,f,j⟩ := Q
  cases g with
  | nil => simp at j; omega
  | cons b g =>
    have ab := Nat.lt_trans T.2 F.1
    have bn := cupBound F.2.1
    have bnd : b<n := by omega
    cases col : mark n z (finish p l') b with
    | false =>
      have R := leftRed F.2.1 ab col
      have S : z (finish p l') r s=false := by
        cases h : z (finish p l') r s with
        | false => rfl
        | true =>
          have W := extendAt H rs sn h
          exact False.elim (cup _ _ W (by simp at k ⊢; omega))
      exact ⟨_,r,s,T.2,rs,S,b::g,R,f,j⟩
    | true =>
      have R := splice T.1 rfl (w:=b) (g:=[]) ⟨ab,bnd,trivial⟩ (rightBlue cap ab col)
      have S : z p r b=false := by
        cases h : z p r b with
        | false => rfl
        | true =>
          have W : Cup n z p (r::b::g) := ⟨pr,F,h⟩
          exact False.elim (cup _ _ W j)
      refine ⟨_,r,b,pr,F.1,S,l'++[b],R,?_,by simpa using k⟩
      rw [finish_append]; rfl

theorem two_laces (cap : NoCap4 n z) (cup : NoLong n z m) (hm : 2≤m)
    {p q r s} (pq : p<q) (qr : q≤r) (rs : r<s)
    (P : Laced n z m p r) (Q : Laced n z m q s) : Chord n z m := by
  rcases Nat.eq_or_lt_of_le qr with h|h
  · subst q; exact touching cap cup hm P.1 Q.1
  have L := firstBlue cup pq Q.1
  have R := lastRed cap cup rs (orderedCup Q.1).2.1 P.1
  cases c : mark n z q r with
  | false => exact bracket cap cup pq h P L c
  | true => exact bracket cap cup h rs Q c R

/-- In ordinary point sets the first alternative is an r-gon and the second
    gives a lower chain and an upper chain with the same endpoints.
    This combinatorial implication needs no realizability assumption. -/
theorem four_cap_bound (n r : Nat) (z : Triples) (hr : 3≤r)
    (cap : NoCap4 n z) (size : (r-1)*(r-2)/2+2 ≤ n) :
    (∃ p q, HasCup n z p q r) ∨ Chord n z (r-1) := by
  by_cases cup : NoLong n z (r-1)
  · right
    obtain ⟨ends,starts,⟨nd,lac,ord⟩,sz⟩ := baek_conjecture_5 n r 2 z hr cap cup size
    have get : ∀ u ∈ ends, ∀ v ∈ ends, u<v → Chord n z (r-1) := by
      intro u mu v mv uv
      have d := ord u mu v mv uv
      exact two_laces cap cup (by omega) d.1 d.2 uv (lac u mu) (lac v mv)
    cases ends with
    | nil => simp at sz
    | cons u tail =>
      cases tail with
      | nil => simp at sz
      | cons v tail =>
        have ne : u≠v := by
          intro e
          subst v
          simp at nd
        rcases Nat.lt_or_gt_of_ne ne with uv|vu
        · exact get u (by simp) v (by simp) uv
        · exact get v (by simp) u (by simp) vu
  · left
    apply Classical.byContradiction
    intro bad
    apply cup
    intro p l ok k
    exact bad ⟨p,finish p l,l,ok,rfl,by omega⟩

#print axioms four_cap_bound
end Weave
