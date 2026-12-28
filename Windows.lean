import Std
/-! Monotone cuts hitting all longest cups. See separated_cups and Wings.three_layers for the theorem starting from the four-sign rule. A cup with n edges has n+1 points. -/


namespace PrefixETV

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

def box : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 0
  | d+1, h+1 => box d (h+1) + box (d+1) h

theorem choose_small (n k : Nat) (lt : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose, ih k (by omega), ih (k+1) (by omega)]

theorem box_val (d h : Nat) (pos : 1 ≤ d+h) :
    box d h = choose (d+h-1) d := by
  induction d generalizing h with
  | zero => rw [box, choose]
  | succ d ih =>
    induction h with
    | zero => rw [box, choose_small (lt := by omega)]
    | succ h inner =>
      rw [box, ih (h+1) (by omega), inner (by omega),
        show d+1+(h+1)-1 = d+h+1 by omega,
        show d+(h+1)-1 = d+h by omega,
        show d+1+h-1 = d+h by omega]
      rfl

abbrev Row := Nat → Nat

def Good (d h : Nat) (f : Row) :=
  (∀ i, 1 ≤ i → i ≤ d → 1 ≤ f i ∧ f i ≤ h) ∧
  ∀ i j, 1 ≤ i → i ≤ j → j ≤ d → f i ≤ f j

def Diff (d : Nat) (f g : Row) :=
  ∃ i, 1 ≤ i ∧ i ≤ d ∧ f i ≠ g i

theorem cut_len {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun a => !(p a)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases q : p x <;> simp only [List.filter_cons, q, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

theorem count_grid (d h : Nat) (L : List Row)
    (ok : ∀ v ∈ L, Good d h v) (nd : L.Pairwise (Diff d)) :
    L.length ≤ box d h := by
  induction d generalizing h L with
  | zero =>
    rw [box]
    cases L with
    | nil => decide
    | cons f L =>
      cases L with
      | nil => simp
      | cons g L =>
        obtain ⟨i,h₁,h₂,_⟩ := (List.pairwise_cons.mp nd).1 g (by simp)
        omega
  | succ d ih =>
    induction h generalizing L with
    | zero =>
      cases L with
      | nil => exact Nat.zero_le _
      | cons f L =>
        have u := (ok f (by simp)).1 1 (by decide) (by omega)
        omega
    | succ h inner =>
      let P := fun f : Row => decide (f 1 = 1)
      let A := L.filter P
      let B := L.filter fun a => !(P a)
      have ah : ∀ f ∈ A, f 1 = 1 := by
        intro f hf
        exact of_decide_eq_true (List.mem_filter.mp hf).2
      have bh : ∀ f ∈ B, 2 ≤ f 1 := by
        intro f hf
        obtain ⟨mem,test⟩ := List.mem_filter.mp hf
        have gt := (ok f mem).1 1 (by decide) (by omega)
        simp [P] at test
        omega
      let shift := fun (f : Row) (i : Nat) => f (i+1)
      let down := fun (f : Row) (i : Nat) => f i - 1
      have aa : (A.map shift).length ≤ box d (h+1) := by
        apply ih
        · intro u hu
          obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
          have ov := ok v (List.mem_filter.mp hv).1
          exact ⟨fun i _ hi => ov.1 (i+1) (by omega) (by omega),
            fun i j _ ij jd => ov.2 (i+1) (j+1) (by omega) (by omega) (by omega)⟩
        · apply List.pairwise_map.mpr
          apply List.Pairwise.imp_of_mem _ (nd.filter P)
          intro f g hf hg pair
          obtain ⟨i,hi,id',diff⟩ := pair
          have ne : i ≠ 1 := by
            intro eq
            subst i
            exact diff ((ah f hf).trans (ah g hg).symm)
          exact ⟨i-1, by omega, by omega, by simpa [shift, Nat.sub_add_cancel hi] using diff⟩
      have bb : (B.map down).length ≤ box (d+1) h := by
        apply inner
        · intro u hu
          obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
          have ov := ok v (List.mem_filter.mp hv).1
          constructor
          · intro i hi id'
            have h1 := bh v hv
            have h2 := ov.1 i hi id'
            have h3 := ov.2 1 i (by decide) hi id'
            unfold down
            omega
          · intro i j hi ij jd
            exact Nat.sub_le_sub_right (ov.2 i j hi ij jd) 1
        · apply List.pairwise_map.mpr
          apply List.Pairwise.imp_of_mem _ (nd.filter fun a => !(P a))
          intro f g hf hg pair
          obtain ⟨i,hi,id',diff⟩ := pair
          have h1 := (ok f (List.mem_filter.mp hf).1).1 i hi id'
          have h2 := (ok g (List.mem_filter.mp hg).1).1 i hi id'
          exact ⟨i,hi,id',by unfold down; omega⟩
      rw [List.length_map] at aa bb
      rw [box, ← cut_len P L]
      exact Nat.add_le_add aa bb

theorem cover (d h : Nat) (L : List Row)
    (ok : ∀ v ∈ L, Good d h v) (nd : L.Pairwise (Diff d))
    (full : L.length = box d h) (f : Row) (hf : Good d h f) :
    ∃ v ∈ L, ∀ i, 1 ≤ i → i ≤ d → v i = f i := by
  apply Classical.byContradiction
  intro hbad
  have diff : ∀ v ∈ L, Diff d f v := by
    intro v hv
    apply Classical.byContradiction
    intro no
    exact hbad ⟨v,hv,fun i hi hd => Classical.byContradiction fun ne =>
      no ⟨i,hi,hd,Ne.symm ne⟩⟩
  have le := count_grid d h (f::L) (by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hf
    · exact ok _ hv) (List.pairwise_cons.mpr ⟨diff,nd⟩)
  simp [full] at le
  omega

end PrefixETV

namespace PrefixETV

abbrev Sign := Nat → Nat → Nat → Bool
def flip (z : Sign) (a b c : Nat) : Bool := !(z a b c)

inductive Walk (z : Sign) : Nat → Nat → Nat → Nat → Nat → Prop where
  | one {a b} (lt : a < b) : Walk z a b a b 1
  | more {a b c e r f} (w : Walk z a b c e r) (lt : e < f)
    (turn : z c e f = true) : Walk z a b e f (r+1)

variable {z : Sign} {a b c e r f g N L d h lo i : Nat}

theorem Walk.order (w : Walk z a b c e r) :
    a < b ∧ b ≤ e ∧ c < e ∧ 1 ≤ r ∧ a ≤ c := by
  induction w with
  | one => omega
  | more _ _ _ ih => omega

theorem Walk.front (w : Walk z a b c e r) (lt : f < a)
    (p : z f a b = true) : Walk z f a c e (r+1) := by
  induction w with
  | one u => exact .more (.one lt) u p
  | more _ u t ih =>
    exact .more ih u t

def Short (z : Sign) (lower upper bound : Nat) :=
  ∀ ⦃a b c e r⦄, Walk z a b c e r → lower ≤ a → e < upper → r ≤ bound

def Separate (z : Sign) (N h d : Nat) :=
  ∀ ⦃a b c e f g⦄, Walk z a b c e h → Walk (flip z) a f g e d → e < N → False

theorem bounded (P : Nat → Prop) (B : Nat) :
    ∃ n, n ≤ B ∧ (n=0 ∨ P n) ∧ ∀ t, t ≤ B → P t → t ≤ n := by
  induction B with
  | zero => exact ⟨0,Nat.le_refl _,Or.inl rfl,fun _ h _ => h⟩
  | succ m ih =>
    by_cases hm : P (m+1)
    · exact ⟨m+1,Nat.le_refl _,Or.inr hm,fun _ h _ => h⟩
    obtain ⟨n,b,u,v⟩ := ih
    refine ⟨n,by omega,u,?_⟩
    intro t le pt
    have ne : t ≠ m+1 := fun eq => hm (eq ▸ pt)
    exact v t (by omega) pt

noncomputable def mx (P : Nat → Prop) (B : Nat) := Classical.choose (bounded P B)
theorem mx_le (P : Nat → Prop) (B : Nat) : mx P B ≤ B :=
  (Classical.choose_spec (bounded P B)).1
theorem mx_get {P : Nat → Prop} {B : Nat} (p : 0 < mx P B) : P (mx P B) :=
  (Classical.choose_spec (bounded P B)).2.1.resolve_left (Nat.ne_of_gt p)
theorem le_mx {P : Nat → Prop} {B : Nat} (le : r ≤ B) (pr : P r) :
    r ≤ mx P B := (Classical.choose_spec (bounded P B)).2.2 r le pr

end PrefixETV

namespace PrefixETV.Terminal.Turn
open PrefixETV
noncomputable section
open Classical
variable {N d m p q r s u v w x y k a b c t : Nat} {z : Sign}

def Rising (a b c d : Bool) :=
  (a=true → b=true) ∧ (b=true → c=true) ∧ (c=true → d=true)

def Four (z : Sign) (N : Nat) :=
  ∀ ⦃a b c d⦄, a<b → b<c → c<d → d<N →
    Rising (z a b c) (z a b d) (z a c d) (z b c d) ∨
    Rising (z b c d) (z a c d) (z a b d) (z a b c)

theorem four_flip (h : Four z N) : Four (flip z) N := by
  intro a b c d i j k l
  have := h i j k l
  unfold Rising at this ⊢
  simp only [flip] 
  grind

theorem both (h : Four z N) (i : a<b) (j : b<c) (k : c<d) (l : d<N)
    (u : z a b c=true) (v : z b c d=true) : z a b d=true ∧ z a c d=true := by
  rcases h i j k l with A|A
  · exact ⟨A.1 u,A.2.1 (A.1 u)⟩
  · exact ⟨A.2.1 (A.1 v),A.1 v⟩

theorem WalkUp (h : Four z N) (w : Walk z x y a b r) (j : b<c) (l : c<N)
    (u : z a b c=true) : ∃ g f, Walk z g f a c r := by
  cases w with
  | one i => exact ⟨_,_,.one (Nat.lt_trans i j)⟩
  | more w' i v => exact ⟨_,_,.more w' (Nat.lt_trans i j) (both h w'.order.2.2.1 i j l v u).1⟩

theorem WalkDown (h : Four z N) (w : Walk z x y a c r) (i : a<b) (j : b<c)
    (l : c<N) (u : z a b c=false) : ∃ g f, Walk z g f a b r := by
  cases w with
  | one => exact ⟨_,_,.one i⟩
  | more w' _ v =>
    have H := h w'.order.2.2.1 i j l
    unfold Rising at H
    exact ⟨_,_,.more w' i (by grind)⟩

def Arrow (z : Sign) (r p v : Nat) :=
  p<v ∧ ∃ u x y s, u≤p ∧ (u=p ∨ z u p v=true) ∧
    Walk z x y u v s ∧ r≤s

inductive Road (z : Sign) (r : Nat) : Nat → Nat → Prop where
 | one {a b} : Arrow z r a b → Road z r a b
 | cons {a b c} : Arrow z r a b → Road z r b c → Road z r a c

theorem Road.lt (w : Road z r a b) : a<b := by
  induction w with
  | one i => exact i.1
  | cons i _ ih => exact Nat.lt_trans i.1 ih

theorem Road.append (u : Road z r a b) (v : Road z r b c) : Road z r a c := by
  induction u with
  | one i => exact .cons i v
  | cons i _ ih => exact .cons i (ih v)

theorem Arrow.split (h : Four z N) (w : Arrow z r a c)
    (ab : a<b) (bc : b<c) (l : c<N) : Arrow z r a b ∨ Arrow z r b c := by
  obtain ⟨_,u,x,y,s,ua,lo,chain,top⟩ := w
  cases tt : z u b c with
  | true => exact Or.inr ⟨bc,u,x,y,s,by omega,Or.inr tt,chain,top⟩
  | false =>
    obtain ⟨g,f,dwn⟩ := WalkDown h chain (by omega) bc l tt
    refine Or.inl ⟨ab,u,g,f,s,ua,?_,dwn,top⟩
    rcases lo with e|q
    · exact Or.inl e
    by_cases e : u=a
    · exact Or.inl e
    have H := h (by omega : u<a) ab bc l
    unfold Rising at H
    exact Or.inr (by grind)

theorem Road.split (h : Four z N) (w : Road z r a c)
    (ab : a<b) (bc : b<c) (l : c<N) : Road z r a b ∨ Road z r b c := by
  induction w with
  | one i => exact (Arrow.split h i ab bc l).imp Road.one Road.one
  | @cons a t c i rest ih =>
    rcases Nat.lt_trichotomy t b with tb|tb|tb
    · rcases ih tb bc l with v|v
      · exact Or.inl (.cons i v)
      · exact Or.inr v
    · subst t;exact Or.inl (.one i)
    · rcases Arrow.split h i ab tb (by have := rest.lt;omega) with v|v
      · exact Or.inl (.one v)
      · exact Or.inr (.cons v rest)
end
end PrefixETV.Terminal.Turn

namespace PrefixETV.Terminal.Turn
open PrefixETV
noncomputable section
open Classical
variable {N d m p q r s u v w x y k a b c t : Nat} {z : Sign}

theorem Arrow.more (h : Four z N) (ar : Arrow z r a b)
    (bc : b<c) (cn : c<N) (cup : z a b c=true) :
    ∃ p q s, Walk z p q b c s ∧ r<s := by
  obtain ⟨ab,u,x,y,t,ua,e,W,top⟩ := ar
  have t' : z u b c=true := by
    by_cases d : u=a
    · rwa [d]
    exact (both h (by omega : u<a) ab bc cn (e.resolve_left d) cup).2
  exact ⟨x,y,t+1,W.more bc t',by omega⟩

theorem Arrow.up (h : Four z N) (ar : Arrow z r a b)
    (bc : b<c) (cn : c<N) (cup : z a b c=true) : Arrow z r a c := by
  obtain ⟨ab,u,x,y,t,ua,e,W,top⟩ := ar
  have t' : (u=a ∨ z u a c=true) ∧ z u b c=true := by
    by_cases d : u=a
    · exact ⟨Or.inl d,by rwa [d]⟩
    have new := both h (by omega : u<a) ab bc cn (e.resolve_left d) cup
    exact ⟨Or.inr new.1,new.2⟩
  obtain ⟨p,q,g⟩ := WalkUp h W bc cn t'.2
  exact ⟨by omega,u,p,q,t,ua,t'.1,g,top⟩

theorem Road.more (h : Four z N) (w : Road z r a b)
    (bc : b<c) (cn : c<N) (cup : z a b c=true) :
    ∃ p q s, Walk z p q b c s ∧ r<s := by
  induction w with
  | one i => exact Arrow.more h i bc cn cup
  | @cons x y b ar tail ih =>
    cases tt : z x y b with
    | true =>
      have A := Arrow.up h ar tail.lt (by omega) tt
      exact Arrow.more h A bc cn cup
    | false =>
      have t := h ar.1 tail.lt bc cn
      unfold Rising at t
      exact ih bc (by grind)

theorem Road.lower (sr : s≤r) (w : Road z r a b) : Road z s a b := by
  have drop : ∀ a b, Arrow z r a b → Arrow z s a b := by
    rintro a b ⟨ab,u,x,y,t,ua,e,W,top⟩
    exact ⟨ab,u,x,y,t,ua,e,W,by omega⟩
  induction w with
  | one a => exact .one (drop _ _ a)
  | cons a _ ih => exact .cons (drop _ _ a) ih

abbrev Paint := Nat → Nat → Nat
def rank (z : Sign) (d : Nat) : Paint := fun x y => mx (fun r => Road z r x y) d

def Bound (N d : Nat) (f : Paint) :=
  ∀ ⦃p q⦄, p<q → q<N → 1≤f p q ∧ f p q≤d
def Between (N : Nat) (f : Paint) :=
  ∀ ⦃p q r⦄, p<q → q<r → r<N →
    min (f p q) (f q r) ≤ f p r ∧ f p r ≤ max (f p q) (f q r)
def Growth (z : Sign) (N : Nat) (f : Paint) :=
  ∀ ⦃p q r⦄, p<q → q<r → r<N → z p q r=true → f p q < f q r

theorem lower_rank (w : Walk z p q a b s) (sd : s≤d) : s≤rank z d a b :=
  le_mx sd (.one ⟨w.order.2.2.1,a,p,q,s,by omega,Or.inl rfl,w,by omega⟩)

theorem range_rank (pd : 1≤d) : Bound N d (rank z d) := by
  intro p q lt _
  exact ⟨lower_rank (.one lt) pd,mx_le _ _⟩

theorem realizes (ab : a<b) (pd : 1≤d) : Road z (rank z d a b) a b :=
  mx_get (lower_rank (.one ab) pd)

theorem between_rank (h : Four z N) (pd : 1≤d) : Between N (rank z d) := by
  intro p q r pq qr rn
  constructor
  · have t := range_rank (z:=z) pd qr rn
    exact le_mx (by omega) ((Road.lower (Nat.min_le_left _ _) (realizes pq pd)).append
      (Road.lower (Nat.min_le_right _ _) (realizes qr pd)))
  · have t := range_rank (z:=z) pd (Nat.lt_trans pq qr) rn
    rcases Road.split h (realizes (Nat.lt_trans pq qr) pd) pq qr rn with u|u
    · exact Nat.le_trans (le_mx t.2 u) (Nat.le_max_left _ _)
    · exact Nat.le_trans (le_mx t.2 u) (Nat.le_max_right _ _)

theorem growth_rank (h : Four z N) (pd : 1≤d) (ss : Short z 0 N d) :
    Growth z N (rank z d) := by
  intro a b c ab bc cn t
  obtain ⟨p,q,s,u,v⟩ := Road.more h (realizes ab pd) bc cn t
  exact Nat.lt_of_lt_of_le v (lower_rank u (ss u (Nat.zero_le _) cn))
end
end PrefixETV.Terminal.Turn

namespace PrefixETV.Terminal
noncomputable section
open Classical
variable {L : List Row} {k m p c e i j b n : Nat} {x y l r : Row}

def sumN : Nat → (Nat → Nat) → Nat
 | 0,_ => 0
 | n+1,f => sumN n f + f n

theorem sumLe {f g : Nat → Nat} (le : ∀ i, i<n → f i ≤ g i) :
    sumN n f ≤ sumN n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [sumN,sumN]
    exact Nat.add_le_add (ih (fun _ b => le _ (by omega))) (le n (by omega))

theorem sumAdd (n : Nat) (f g : Nat → Nat) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN,ih]; omega

theorem sumConst (n c : Nat) : sumN n (fun _ => c) = n*c := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,ih,Nat.succ_mul]

def bit (B : Prop) := if B then 1 else 0

theorem bitLe {A B : Prop} (e : A → B) : bit A ≤ bit B := by
  unfold bit;split <;> split <;> grind

theorem strictSum {f g : Nat → Nat} (le : ∀ i, i<n → f i ≤ g i)
    (w : ∃ j, j<n ∧ f j < g j) : sumN n f < sumN n g := by
  induction n with
  | zero => obtain ⟨j,h,_⟩ := w;omega
  | succ n ih =>
    have a : ∀ i, i<n → f i ≤ g i := fun i l => le i (by omega)
    rw [sumN,sumN]
    obtain ⟨i,l,lt⟩ := w
    by_cases q : i=n
    · subst i;have := sumLe a;omega
    have := le n (by omega)
    have := ih a ⟨i,by omega,lt⟩
    omega

end
end PrefixETV.Terminal

namespace PrefixETV.Terminal.Turn
open PrefixETV
noncomputable section
open Classical
variable {N d m p q r s u v w x y k a b c t : Nat} {z : Sign}

variable {f g : Paint}

def ahead (f : Paint) (j a b : Nat) :=
  (a<b ∧ j<f a b) ∨ (b<a ∧ f b a ≤ j)

theorem trans {j : Nat} (be : Between N f) (an : a<N) (bn : b<N) (cn : c<N)
    (ab : ahead f j a b) (bc : ahead f j b c) : ahead f j a c := by
  unfold ahead at *
  rcases ab with ⟨u,i⟩|⟨u,i⟩ <;> rcases bc with ⟨v,k⟩|⟨v,k⟩
  · have := be u v cn;omega
  · rcases Nat.lt_trichotomy a c with e|e|e
    · have := be e v bn;omega
    · subst c;omega
    · have := be e u bn;omega
  · rcases Nat.lt_trichotomy a c with e|e|e
    · have := be u e cn;omega
    · subst c;omega
    · have := be v e an;omega
  · have := be v u an;omega

def order (f : Paint) (N j a : Nat) := sumN N (fun b => bit (ahead f j b a))

theorem less {j : Nat} (be : Between N f) (an : a<N) (bn : b<N) (ab : ahead f j a b) :
    order f N j a < order f N j b := by
  apply strictSum
  · intro i hi
    exact bitLe (fun ia => trans be hi an bn ia ab)
  · exact ⟨a,an,by simp [bit,ab,show ¬ ahead f j a a by simp [ahead]]⟩

def rev (d : Nat) (f : Paint) : Paint := fun a b => d+1-f a b
theorem rev_bounds (b : Bound N d f) : Bound N d (rev d f) := by
  intro x y i j
  have := b i j
  unfold rev; omega

theorem rev_between (h : Between N f) : Between N (rev d f) := by
  intro x y t i j k
  have := h i j k
  unfold rev;omega

theorem step_rev (bd : Bound N d f) (g : Growth (flip z) N f)
    (ab : a<b) (bc : b<c) (cn : c<N)
    (le : rev d f a b ≤ rev d f b c) : z a b c=true := by
  cases q : z a b c with
  | false =>
    have := g ab bc cn (by simp [flip,q])
    have := bd bc cn
    unfold rev at le;omega
  | true => rfl

def label (f g : Paint) (m p : Nat) : Row :=
  fun i => mx (fun r => ∃ x, x<p ∧ f x p ≤ i ∧ r=g x p) (m-1) + 1

theorem label_good (f g : Paint) (pm : 1≤m) (p : Nat) : Good d m (label f g m p) := by
  unfold label
  constructor
  · intro i _ _
    have := mx_le (fun r => ∃ x, x<p ∧ f x p≤i ∧ r=g x p) (m-1)
    exact ⟨Nat.succ_pos _,Nat.le_trans (Nat.succ_le_succ this) (Nat.le_of_eq (Nat.sub_add_cancel pm))⟩
  · intro i j _ ij _
    apply Nat.succ_le_succ
    by_cases pos : 0<mx (fun r => ∃ x, x<p ∧ f x p≤i ∧ r=g x p) (m-1)
    · obtain ⟨x,xp,h,t⟩ := mx_get pos
      exact le_mx (mx_le _ _) ⟨x,xp,by omega,t⟩
    omega

theorem label_step (s : Bound N (m-1) g) (up : Growth z N g)
    (bt : Bound N d f) (tg : Growth (flip z) N f)
    (ab : a<b) (bn : b<N) :
    label (rev d f) g m a (rev d f a b) ≤ g a b ∧
    g a b < label (rev d f) g m b (rev d f a b) := by
  have B := s ab bn
  unfold label
  constructor
  · by_cases pos : 0<mx (fun r => ∃ x, x<a ∧ rev d f x a≤rev d f a b ∧ r=g x a) (m-1)
    · obtain ⟨x,xa,h,t⟩ := mx_get pos
      have := up xa ab bn (step_rev bt tg xa ab bn h)
      omega
    omega
  · exact Nat.lt_succ_of_le (le_mx B.2 ⟨a,ab,by omega,rfl⟩)
end
end PrefixETV.Terminal.Turn


namespace CupBridge

/-- Vertex names are the indices 0,...,N-1 in the original order.  Colors
are 1,...,d.  Step j gives the ranks of the vertices after j swaps of
sets of pairs, with every pair swapping at its own color. -/
structure Sweep (N d : Nat) where
  color : Nat → Nat → Nat
  pos : Nat → Nat → Nat
  range : ∀ {x y}, x < y → y < N → 1 ≤ color x y ∧ color x y ≤ d
  forward : ∀ {x y j}, x < y → y < N → j < color x y → pos j x < pos j y
  reverse : ∀ {x y j}, x < y → y < N → color x y ≤ j → j ≤ d → pos j y < pos j x

variable {N n d : Nat} {S : Sweep N d} {x y : Nat → Nat}

def col (S : Sweep N d) (x : Nat → Nat) (r : Nat) := S.color (x r) (x (r+1))

/-- A chain on n+1 vertices with nondecreasing colors. -/
structure Chain (S : Sweep N d) (n : Nat) (x : Nat → Nat) : Prop where
  mem : ∀ r, r ≤ n → x r < N
  inc : ∀ r, r < n → x r < x (r+1)
  rise : ∀ r, r+1 < n → col S x r ≤ col S x (r+1)

/-- A rank bound: traversing an edge strictly increases the rank of its
own color, and the rank at a vertex is nondecreasing in the color. -/
structure Labels (S : Sweep N d) (n : Nat) where
  val : Nat → Nat → Nat
  bound : ∀ {a i}, a < N → 1 ≤ i → i ≤ d → val a i ≤ n
  mono : ∀ {a i j}, a < N → 1 ≤ i → i ≤ j → j ≤ d → val a i ≤ val a j
  advance : ∀ {a b}, a < b → b < N → val a (S.color a b) < val b (S.color a b)

variable {i r j a b : Nat}

theorem Chain.limits (X : Chain S n x) (h : r<n) : 1 ≤ col S x r ∧ col S x r ≤ d :=
  S.range (X.inc r h) (X.mem _ h)

theorem Chain.before (X : Chain S n x) (h : r<n) (hst : j < col S x r) :
    S.pos j (x r) < S.pos j (x (r+1)) :=
  S.forward (X.inc r h) (X.mem _ h) hst

theorem Chain.after (X : Chain S n x) (h : r<n) (hst : col S x r ≤ j) (jd : j ≤ d) :
    S.pos j (x (r+1)) < S.pos j (x r) :=
  S.reverse (X.inc r h) (X.mem _ h) hst jd

theorem Labels.left (T : Labels S n) (X : Chain S n x) (h : r<n) :
    r ≤ T.val (x r) (col S x r) := by
  induction r with
  | zero => omega
  | succ r ih =>
    obtain ⟨l,_⟩ := X.limits (by omega : r<n)
    have hl := ih (by omega)
    have ha : T.val (x r) (col S x r) < T.val (x (r+1)) (col S x r) :=
      T.advance (X.inc r (by omega)) (X.mem _ (by omega))
    have hm := T.mono (X.mem (r+1) (by omega)) l (X.rise r h) (X.limits h).2
    omega

theorem Labels.right (T : Labels S n) (X : Chain S n x) {r : Nat} (h : r<n) :
    T.val (x (r+1)) (col S x r) ≤ r+1 := by
  by_cases e : r+1=n
  · exact Nat.le_trans (T.bound (X.mem (r+1) h) (X.limits h).1 (X.limits h).2) (by omega)
  have h' : r+1<n := by omega
  have hb := right T X h'
  have ha : T.val (x (r+1)) (col S x (r+1)) < T.val (x (r+1+1)) (col S x (r+1)) :=
    T.advance (X.inc _ h') (X.mem _ h')
  have hm := T.mono (X.mem (r+1) h) (X.limits h).1 (X.rise _ h') (X.limits h').2
  omega
termination_by n-r

end CupBridge


namespace CupBridge
open PrefixETV

/-- Protected endpoints. All longest cups have this property, including
those which are not chains of the auxiliary colors. -/
structure Span (S : Sweep N d) (a b : Nat) : Prop where
  lt : a < b
  mem : b < N
  left : ∀ p, p < a → 1 < S.color p a
  right : ∀ q, b < q → q < N → S.color b q < d

variable {N d n : Nat} {S : Sweep N d} {a b c x y : Nat}

def middle (T : Labels S n) (v : Nat) : Row := fun i => T.val v (i+1) + 1

def Below (k : Nat) (f g : Row) := ∀ i, 1 ≤ i → i ≤ k → f i ≤ g i

theorem Below.refl (k : Nat) (f : Row) : Below k f f := fun _ _ _ => Nat.le_refl _

theorem Below.trans {k : Nat} {f g h : Row} (a : Below k f g) (b : Below k g h) :
    Below k f h := fun i l u => Nat.le_trans (a i l u) (b i l u)

theorem middle_good (T : Labels S n) (hx : x < N) :
    Good (d-2) (n+1) (middle T x) := by
  constructor
  · intro i l u
    have h := T.bound hx (by omega : 1 ≤ i+1) (by omega)
    unfold middle; omega
  · intro i j l ij u
    exact Nat.succ_le_succ (T.mono hx (by omega : 1 ≤ i+1) (by omega : i+1 ≤ j+1) (by omega))

theorem extreme (T : Labels S n) (ab : a < b) (hb : b < N)
    (le : Below (d-2) (middle T b) (middle T a)) :
    S.color a b = 1 ∨ S.color a b = d := by
  have lim := S.range ab hb
  by_cases e : S.color a b = 1
  · exact Or.inl e
  by_cases f : S.color a b = d
  · exact Or.inr f
  have x := le (S.color a b-1) (by omega) (by omega)
  unfold middle at x
  rw [show S.color a b - 1 + 1 = S.color a b by omega] at x
  have := T.advance ab hb
  omega

theorem low_pair (ab : a<b) (bc : b<c) (hc : c<N)
    (u : 1 < S.color a b) (v : 1 < S.color b c) : 1 < S.color a c := by
  have h₁ := S.forward ab (by omega) u
  have h₂ := S.forward bc hc v
  by_cases w : S.color a c ≤ 1
  · have := S.reverse (by omega : a<c) hc w (by have := S.range bc hc; omega)
    omega
  omega

theorem high_pair (ab : a<b) (bc : b<c) (hc : c<N)
    (u : S.color a b < d) (v : S.color b c < d) : S.color a c < d := by
  have h₁ := S.reverse ab (by omega) (by omega : S.color a b ≤ d-1) (by omega)
  have h₂ := S.reverse bc hc (by omega : S.color b c ≤ d-1) (by omega)
  by_cases w : d ≤ S.color a c
  · have := S.forward (by omega : a<c) hc (by omega : d-1 < S.color a c)
    omega
  omega

def WindowCuts (T : Labels S n) (f : Row → Nat) :=
  (∀ g h, Below (d-2) g h → f g ≤ f h) ∧
  ∀ v, v < N →
    (f (middle T v) < v → ∃ p, p ≤ f (middle T v) ∧ p < v ∧ S.color p v = 1) ∧
    (v < f (middle T v) → ∃ q, f (middle T v) ≤ q ∧ v < q ∧ q < N ∧ S.color v q = d)

open Classical
noncomputable section

def peak (p : Nat → Prop) : Nat → Nat
  | 0 => 0
  | r+1 => if p (r+1) then r+1 else peak p r

theorem peak_spec (p : Nat → Prop) (r : Nat) :
    peak p r ≤ r ∧ (0 < peak p r → p (peak p r)) ∧ (∀ i, i ≤ r → p i → i ≤ peak p r) := by
  induction r with
  | zero => simp [peak]
  | succ r ih =>
    rw [peak]
    split
    next h => exact ⟨Nat.le_refl _,fun _ => h,fun _ b _ => b⟩
    next h =>
      refine ⟨by omega,ih.2.1,?_⟩
      intro i hi pi
      by_cases e : i=r+1
      · exact False.elim (h (e ▸ pi))
      exact ih.2.2 i (by omega) pi

def Base (T : Labels S n) (g : Row) (k : Nat) :=
  ∃ u, k ≤ u ∧ u < N ∧ Below (d-2) (middle T u) g ∧
    ∀ p, p < k → 1 < S.color p u

def front (T : Labels S n) (g : Row) := peak (Base T g) N

theorem front_mono (T : Labels S n) {g h : Row} (a : Below (d-2) g h) :
    front T g ≤ front T h := by
  have s := peak_spec (Base T g) N
  unfold front
  by_cases b : 0 < peak (Base T g) N
  · obtain ⟨u,hu,nu,e,p⟩ := s.2.1 b
    exact (peak_spec (Base T h) N).2.2 _ s.1 ⟨u,hu,nu,e.trans a,p⟩
  omega

theorem window_theorem (T : Labels S n) : WindowCuts T (front T) := by
  refine ⟨fun _ _ => front_mono T,?_⟩
  intro v hv
  have spec := peak_spec (Base T (middle T v)) N
  unfold front
  constructor
  · intro l
    apply Classical.byContradiction; intro miss
    have z := spec.2.2 (peak (Base T (middle T v)) N + 1) (by omega)
    have w : Base T (middle T v) (peak (Base T (middle T v)) N + 1) := by
      refine ⟨v,l,hv,Below.refl _ _,?_⟩
      intro p hp
      have k := S.range (by omega : p<v) hv
      by_cases h : S.color p v = 1
      · exact False.elim (miss ⟨p,by omega,by omega,h⟩)
      omega
    have := z w
    omega
  · intro h
    obtain ⟨u,hu,nu,e,p⟩ := spec.2.1 (by omega)
    have col := extreme T (by omega : v<u) nu e
    have := p v h
    exact ⟨u,hu,by omega,nu,by omega⟩

end
end CupBridge


namespace CupBridge
open PrefixETV
variable {N n d : Nat} {S : Sweep N d} {T : Labels S n} {a b c x y : Nat} {f : Row → Nat}

theorem Span.first (H : Span S a b) (F : WindowCuts T f) : a ≤ f (middle T a) := by
  by_cases z : f (middle T a) < a
  · obtain ⟨p,_,l,e⟩ := (F.2 a (by have := H.lt; have := H.mem; omega)).1 z
    have := H.left p l
    omega
  omega

theorem Span.last (H : Span S a b) (F : WindowCuts T f) : f (middle T b) ≤ b := by
  by_cases z : b < f (middle T b)
  · obtain ⟨q,_,l,r,e⟩ := (F.2 b H.mem).2 z
    have := H.right q l r
    omega
  omega

theorem Span.keep_left (H : Span S a b) (F : WindowCuts T f) (lt : S.color a b < d) :
    a ≤ f (middle T a) ∧ f (middle T a) < b := by
  have l := H.lt
  have r := H.mem
  refine ⟨H.first F,?_⟩
  by_cases z : b ≤ f (middle T a)
  · obtain ⟨q,u,v,w,e⟩ := (F.2 a (by omega)).2 (by omega)
    by_cases eq : q=b
    · subst q; omega
    have := high_pair l (by omega : b<q) w lt (H.right q (by omega) w)
    omega
  omega

theorem Span.keep_right (H : Span S a b) (F : WindowCuts T f) (lt : 1 < S.color a b) :
    a < f (middle T b) ∧ f (middle T b) ≤ b := by
  have l := H.lt
  have r := H.mem
  refine ⟨?_,H.last F⟩
  by_cases z : f (middle T b) ≤ a
  · obtain ⟨p,u,v,e⟩ := (F.2 b r).1 (by omega)
    by_cases eq : p=a
    · subst p; omega
    have := low_pair (by omega : p<a) l r (H.left p (by omega)) lt
    omega
  omega

theorem Span.every (H : Span S a b) (F : WindowCuts T f) (row : Row)
    (u : Below (d-2) (middle T a) row) (v : Below (d-2) row (middle T b)) :
    a ≤ f row ∧ f row ≤ b :=
  ⟨Nat.le_trans (H.first F) (F.1 _ _ u),Nat.le_trans (F.1 _ _ v) (H.last F)⟩

abbrev Pair := Nat × Nat

def picked (S : Sweep N d) (p : Pair) : List Nat :=
  if S.color p.1 p.2 = 1 then [p.1] else
    if S.color p.1 p.2 = d then [p.2] else [p.1,p.2]

theorem Span.picked_in (H : Span S a b) (F : WindowCuts T f) (hd : 2 ≤ d)
    (h : x ∈ picked S (a,b)) :
    a ≤ x ∧ x ≤ b ∧ a ≤ f (middle T x) ∧ f (middle T x) ≤ b := by
  have lim := S.range H.lt H.mem
  have l := H.lt
  have aux : (x=a ∧ S.color a b < d) ∨ (x=b ∧ 1 < S.color a b) := by
    simp only [picked] at h
    split at h
    · simp at h; omega
    split at h <;> simp at h <;> omega
  rcases aux with ⟨rfl,ok⟩ | ⟨rfl,ok⟩
  · have := H.keep_left F ok; omega
  · have := H.keep_right F ok; omega

theorem Span.local (H : Span S a b) (T : Labels S n) :
    ((picked S (a,b)).map (middle T)).Pairwise (Diff (d-2)) := by
  have lim := S.range H.lt H.mem
  simp only [picked]
  split
  · simp
  split
  · simp
  simp
  have w := T.advance H.lt H.mem
  refine ⟨S.color a b-1,by omega,by omega,?_⟩
  unfold middle
  rw [show S.color a b-1+1 = S.color a b by omega]
  omega

end CupBridge


namespace CupBridge
open PrefixETV

variable {N n d : Nat} {S : Sweep N d} {T : Labels S n} {a b c x y : Nat}
   {f : Row → Nat}

def coins (S : Sweep N d) (T : Labels S n) (p : Pair) : List Row :=
  (picked S p).map (middle T)

def twice (S : Sweep N d) (p : Pair) : Bool :=
  decide (S.color p.1 p.2 ≠ 1 ∧ S.color p.1 p.2 ≠ d)

theorem coins_len (S : Sweep N d) (T : Labels S n) (L : List Pair) :
    (L.flatMap (coins S T)).length = L.length + (L.filter (twice S)).length := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    by_cases h : S.color p.1 p.2 = 1
    · rw [List.flatMap_cons,List.length_append,ih]
      simp [coins,picked,twice,h];omega
    by_cases q : S.color p.1 p.2 = d
    · rw [List.flatMap_cons,List.length_append,ih]
      have neq : d ≠ 1 := fun he => h (q.trans he)
      simp [coins,picked,twice,q,neq];omega
    rw [List.flatMap_cons,List.length_append,ih]
    simp [coins,picked,twice,h,q];omega

theorem coins_good (F : WindowCuts T f) (hd : 2 ≤ d) {p : Pair}
    (H : Span S p.1 p.2) {g : Row} (hg : g ∈ coins S T p) :
    Good (d-2) (n+1) g ∧ p.1 ≤ f g ∧ f g ≤ p.2 := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
  obtain ⟨_,l,y,z⟩ := H.picked_in F hd hx
  exact ⟨middle_good T (Nat.lt_of_le_of_lt l H.mem),y,z⟩

theorem span_count (T : Labels S n) (hd : 2 ≤ d) (L : List Pair)
    (ok : ∀ p ∈ L, Span S p.1 p.2) (sep : L.Pairwise (fun p q => p.2 < q.1)) :
    L.length + (L.filter (twice S)).length ≤ choose (d-2+n) (d-2) := by
  have F := window_theorem T
  have h : (L.flatMap (coins S T)).length ≤ box (d-2) (n+1) := by
    apply count_grid
    · intro g hg
      obtain ⟨p,hp,hw⟩ := List.mem_flatMap.mp hg
      exact (coins_good F hd (ok p hp) hw).1
    · apply List.pairwise_flatMap.mpr
      refine ⟨fun p hp => (ok p hp).local T,?_⟩
      apply List.Pairwise.imp_of_mem _ sep
      intro p q hp hq lt g hg h hh
      have u := (coins_good F hd (ok p hp) hg).2.2
      have v := (coins_good F hd (ok q hq) hh).2.1
      apply Classical.byContradiction; intro diff
      have w := F.1 h g (by
        intro i hi u
        by_cases e : g i = h i
        · omega
        exact False.elim (diff ⟨i,hi,u,e⟩))
      omega
  rw [coins_len,box_val (pos:=by omega),show d-2+(n+1)-1 = d-2+n by omega] at h
  exact h

#print axioms window_theorem
#print axioms Span.keep_left
#print axioms Span.keep_right
#print axioms Span.every
#print axioms span_count

end CupBridge


namespace CupBridge
open PrefixETV PrefixETV.Terminal.Turn
noncomputable section

variable {N n d a b c e : Nat} {z : Sign}

def turnSweep (H : Four z N) (hd : 2 ≤ d) : Sweep N d :=
  let f := rank (PrefixETV.flip z) d
  have k : Bound N d f := range_rank (by omega)
  have h : Between N (rev d f) := rev_between (between_rank (four_flip H) (by omega))
  { color := rev d f
    pos := order (rev d f) N
    range := fun ab bn => rev_bounds k ab bn
    forward := fun ab bn lt => less h (by omega) bn (Or.inl ⟨ab,lt⟩)
    reverse := fun ab bn le _ => less h bn (by omega) (Or.inr ⟨ab,le⟩) }

def turnLabels (H : Four z N) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (cup : Short z 0 N n) (cap : Short (PrefixETV.flip z) 0 N d) : Labels (turnSweep H hd) n :=
  let f := rank (PrefixETV.flip z) d
  let g := rank z n
  let t := label (rev d f) g (n+1)
  have good : ∀ v, Good d (n+1) (t v) := label_good _ _ (by omega)
  { val := fun v i => t v i - 1
    bound := by
      intro v i _ l u
      have := (good v).1 i l u
      omega
    mono := by
      intro v i j _ l ij u
      have := (good v).2 i j l ij u
      omega
    advance := by
      intro x y xy yn
      have up : Growth z N g := growth_rank H hn cup
      have dn : Growth (PrefixETV.flip z) N f := growth_rank (four_flip H) (by omega) cap
      have k : Bound N ((n+1)-1) g := range_rank hn
      have h : Bound N d f := range_rank (by omega)
      have w : t x (rev d f x y) ≤ g x y ∧ g x y < t y (rev d f x y) :=
        label_step (m:=n+1) k up h dn xy yn
      have := k xy yn
      change t x (rev d f x y) - 1 < t y (rev d f x y) - 1
      omega }

theorem turn_span (H : Four z N) (hd : 2 ≤ d) (cup : Short z 0 N n)
    (cap : Short (PrefixETV.flip z) 0 N d) (w : Walk z a b c e n) (en : e < N) :
    Span (turnSweep H hd) a e := by
  have u := w.order
  have k : Bound N d (rank (PrefixETV.flip z) d) := range_rank (by omega)
  have g := growth_rank (four_flip H) (by omega : 1 ≤ d) cap
  have color : Bound N d (turnSweep H hd).color := rev_bounds k
  constructor
  · omega
  · exact en
  · intro p l
    by_cases h : (turnSweep H hd).color p a ≤ (turnSweep H hd).color a b
    · have b' := step_rev k g l u.1 (by omega) h
      have := cup (w.front l b') (by omega) en
      omega
    have := color u.1 (by omega)
    omega
  · intro q l qn
    by_cases h : (turnSweep H hd).color c e ≤ (turnSweep H hd).color e q
    · have b' := step_rev k g u.2.2.1 l qn h
      have := cup (.more w l b') (by omega) qn
      omega
    have := color u.2.2.1 en
    omega

theorem separated_cups (H : Four z N) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (cup : Short z 0 N n) (cap : Short (PrefixETV.flip z) 0 N d)
    (L : List Pair) (ok : ∀ p ∈ L, p.2 < N ∧ ∃ b c, Walk z p.1 b c p.2 n)
    (sep : L.Pairwise (fun p q => p.2 < q.1)) :
    L.length + (L.filter (twice (turnSweep H hd))).length ≤ choose (d-2+n) (d-2) := by
  apply span_count (turnLabels H hd hn cup cap) hd L _ sep
  intro p hp
  obtain ⟨en,b,c,w⟩ := ok p hp
  exact turn_span H hd cup cap w en

#print axioms turn_span
#print axioms separated_cups

end
end CupBridge

namespace CupBridge.Wings
open PrefixETV
variable {N n a b c e q r i : Nat} {z : Sign} {S : Sweep N 3}


theorem walk_seq {w : Sign} {d : Nat} (v : Nat → Nat) (pd : 1 ≤ d)
    (lt : ∀ i, i < d → v i < v (i+1))
    (turn : ∀ i, i+1 < d → w (v i) (v (i+1)) (v (i+2)) = true) :
    ∃ b, Walk w (v 0) b (v (d-1)) (v d) d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases z : d=0
    · subst d;exact ⟨v 1,.one (lt 0 (by decide))⟩
    obtain ⟨b,tr⟩ := ih (by omega) (fun _ l => lt _ (by omega)) (fun _ l => turn _ (by omega))
    have aux := turn (d-1) (by omega)
    rw [show d-1+1=d by omega,show d-1+2=d+1 by omega] at aux
    exact ⟨b,tr.more (lt d (by omega)) aux⟩


structure Board (z : Sign) (S : Sweep N 3) (n : Nat) : Prop where
  size : 2 ≤ n
  cup : Short z 0 N n
  safe : Separate z N n 3
  turn : ∀ {a b c}, a<b → b<c → c<N → S.color a b ≤ S.color b c → z a b c = true

structure Wing (z : Sign) (N n : Nat) where
  a : Nat
  b : Nat
  c : Nat
  e : Nat
  path : Walk z a b c e n
  last : e < N

variable {P Q : Wing z N n}

theorem Wing.ab (P : Wing z N n) : P.a<P.b := P.path.order.1
theorem Wing.ce (P : Wing z N n) : P.c<P.e := P.path.order.2.2.1
theorem Wing.ae (P : Wing z N n) : P.a<P.e := Nat.lt_of_lt_of_le P.ab P.path.order.2.1

theorem second_le {k : Nat} (h : Walk z a b c e k) (hk : 2 ≤ k) : b ≤ c := by
  cases h with
  | one => omega
  | more pre _ _ => exact pre.order.2.1

theorem Wing.bc (P : Wing z N n) (s : 2 ≤ n) : P.b ≤ P.c := second_le P.path s

theorem replace_end (H : Board z S n) {k : Nat} (w : Walk z a b c e k) (p : 2 ≤ k)
    (r : c<q) (hq : q<N) (col : S.color c q = 3) : Walk z a b c q k := by
  cases w with
  | one => omega
  | more pre _ _ =>
    have vc := pre.order.2.2.1
    have lim := S.range vc (by omega)
    exact pre.more r (H.turn vc r hq (by omega))

theorem replace_start (H : Board z S n) {k : Nat} (w : Walk z a b c e k) (p : 2 ≤ k)
    (hn : e<N) (r : q<b) (col : S.color q b = 1) : Walk z q b c e k := by
  induction w with
  | one => omega
  | @more a b k v pre ce s ih =>
    by_cases le : 2 ≤ k
    · exact (ih le (by omega)).more ce s
    have eq : k=1 := by have := pre.order;omega
    subst k
    cases pre with
    | one =>
      have lim := S.range ce hn
      exact (Walk.one r).more ce (H.turn r ce hn (by omega))
    | more pre _ _ => have := pre.order;omega

theorem before (H : Board z S n) (w : Walk z a b c e n) (hn : e<N) (l : q<a) :
    z q a b = false ∧ S.color q a > S.color a b := by
  have o := w.order
  have neg : z q a b = false := by
    cases t : z q a b with
    | false => rfl
    | true => have := H.cup (w.front l t) (by omega) hn;omega
  refine ⟨neg,?_⟩
  by_cases b' : S.color q a ≤ S.color a b
  · have := H.turn l o.1 (by omega) b';simp_all
  omega

theorem after (H : Board z S n) (w : Walk z a b c e n) (l : e<q) (hn : q<N) :
    z c e q = false ∧ S.color c e > S.color e q := by
  have neg : z c e q = false := by
    cases t : z c e q with
    | false => rfl
    | true => have := H.cup (w.more l t) (by omega) hn;omega
  refine ⟨neg,?_⟩
  by_cases b' : S.color c e ≤ S.color e q
  · have := H.turn w.order.2.2.1 l hn b';simp_all
  omega

theorem Wing.prot (P : Wing z N n) (H : Board z S n) : Span S P.a P.e := by
  have ab := P.ab
  have be := P.path.order.2.1
  have en := P.last
  refine ⟨P.ae,en,?_,?_⟩
  · intro r h
    have := (before H P.path en h).2
    have := S.range ab (by omega)
    omega
  · intro r l h
    have := (after H P.path l h).2
    have := S.range P.ce en
    omega

theorem conflict (H : Board z S n) (w : Walk z a b c e n) (en : e<N)
    {u v : Nat} (au : a<u) (uv : u<v) (ve : v<e)
    (l : z a u v = false) (r : z u v e = false) : False :=
  H.safe w (((Walk.one au).more uv (by simp [PrefixETV.flip,l])).more ve
    (by simp [PrefixETV.flip,r])) en

end CupBridge.Wings

namespace CupBridge.Wings
open PrefixETV
variable {N n a b c e q r i : Nat} {z : Sign} {S : Sweep N 3}


structure Segment (N : Nat) where
  l : Nat
  r : Nat
  lt : l < r
  top : r < N

def Segment.rep (A : Segment N) (S : Sweep N 3) : Nat :=
  if S.color A.l A.r = 1 then A.l else A.r

def Segment.End (A : Segment N) (x : Nat) := x=A.l ∨ x=A.r

theorem Segment.rep_mem (A : Segment N) (S : Sweep N 3) : A.End (A.rep S) := by
  unfold Segment.End rep;split <;> simp

theorem Segment.bounds (A : Segment N) (h : A.End a) :
    A.l ≤ a ∧ a ≤ A.r ∧ a < N := by
  have := A.lt
  have := A.top
  rcases h with e|e <;> omega

structure Band (S : Sweep N 3) (A B : Segment N) : Prop where
  gap : A.r < B.l
  mid : S.color A.r B.l = 2
  ll : 2 ≤ S.color A.l B.l
  rr : S.color A.r B.r ≤ 2

variable {A B : Segment N}

theorem Band.incoming (h : Band S A B) (m : A.End a) :
    2 ≤ S.color a (B.rep S) := by
  have h₁ : 2 ≤ S.color a B.l := by
    rcases m with e|e
    · exact e.symm ▸ h.ll
    · rw [e,h.mid];omega
  unfold Segment.rep
  split
  · exact h₁
  next neq =>
    have lim := S.range B.lt B.top
    have al := (A.bounds m).2.1
    exact low_pair (Nat.lt_of_le_of_lt al h.gap) B.lt B.top h₁ (by omega)

theorem Band.outgoing (h : Band S A B) (m : B.End b) :
    S.color (A.rep S) b ≤ 2 := by
  have h₁ : S.color A.r b ≤ 2 := by
    rcases m with e|e
    · rw [e,h.mid];omega
    · exact e.symm ▸ h.rr
  unfold Segment.rep
  split
  · obtain ⟨p,_,q⟩ := B.bounds m
    have h₂ := high_pair (S:=S) A.lt (Nat.lt_of_lt_of_le h.gap p) q (by omega) (by omega)
    omega
  · exact h₁

theorem Band.both (h : Band S A B) : S.color (A.rep S) (B.rep S) = 2 :=
  Nat.le_antisymm (h.outgoing (B.rep_mem S)) (h.incoming (A.rep_mem S))

theorem Band.step (h : Band S A B) (a' : A.End a) (b' : B.End b) : a < b :=
  Nat.lt_of_le_of_lt (A.bounds a').2.1 (Nat.lt_of_lt_of_le h.gap (B.bounds b').1)

theorem Band.r_rep (h : Band S A B) : S.color A.r (B.rep S) = 2 := by
  have m : A.End A.r := Or.inr rfl
  have k := h.incoming m
  have j := B.rep_mem S
  have v := h.rr
  have w := h.mid
  rcases j with e|e <;> rw [e] at k ⊢ <;> omega

theorem Band.rep_l (h : Band S A B) : S.color (A.rep S) B.l = 2 := by
  have m : B.End B.l := Or.inl rfl
  have k := h.outgoing m
  have j := A.rep_mem S
  have v := h.ll
  have w := h.mid
  rcases j with e|e <;> rw [e] at k ⊢ <;> omega

theorem bands_path (H : Board z S n) (v : Nat → Segment N)
    (adj : ∀ i, i<n → Band S (v i) (v (i+1))) :
    ∃ b c, Walk z (v 0).r b c (v n).l n := by
  have size := H.size
  let y := fun i => if i=0 then (v i).r else if i=n then (v i).l else (v i).rep S
  have mem : ∀ i, (v i).End (y i) := by
    intro j
    unfold y; split
    · exact Or.inr rfl
    split
    · exact Or.inl rfl
    · exact (v j).rep_mem S
  have lt : ∀ j, j<n → y j < y (j+1) := fun j h => (adj j h).step (mem _) (mem _)
  have turn : ∀ j, j+1<n → z (y j) (y (j+1)) (y (j+2)) = true := by
    intro j h
    apply H.turn (lt _ (by omega)) (lt _ h) ((v _).bounds (mem _)).2.2
    have xx : y (j+1) = (v (j+1)).rep S := by
      simp [y,show j+1≠n by omega]
    rw [xx]
    have left : S.color (y j) ((v (j+1)).rep S) = 2 := by
      unfold y
      split
      · exact (adj j (by omega)).r_rep
      split
      · omega
      · exact (adj j (by omega)).both
    have right : S.color ((v (j+1)).rep S) (y (j+2)) = 2 := by
      unfold y
      split
      · omega
      split
      · exact (adj (j+1) h).rep_l
      · exact (adj (j+1) h).both
    exact Nat.le_of_eq (left.trans right.symm)
  obtain ⟨b,h⟩ := walk_seq y (by omega : 1≤n) lt turn
  have u : y 0 = (v 0).r := by simp [y]
  have w : y n = (v n).l := by simp [y,show n≠0 by omega]
  rw [u,w] at h
  exact ⟨b,_,h⟩

end CupBridge.Wings

namespace CupBridge.Wings
open PrefixETV
variable {N n a b c e q r i : Nat} {z : Sign} {S : Sweep N 3}


theorem bottleneck (H : Board z S n) (A : Nat → Segment N)
    (adj : ∀ i, i<n → Band S (A i) (A (i+1))) (j : Nat) (hj : j ≤ n)
    (left : 0<j → z ((A (j-1)).rep S) (A j).l (A j).r = true)
    (right : j<n → z (A j).l (A j).r ((A (j+1)).rep S) = true) : False := by
  let y := fun i => (A i).rep S
  let v := fun i => if i<j then y i else if i=j then (A j).l else
      if i=j+1 then (A j).r else y (i-1)
  have va : v j = (A j).l := by simp [v]
  have ve : v (j+1) = (A j).r := by simp [v,show ¬j+1<j by omega]
  have vl : ∀ i, i<j → v i = y i := by intro i lt;simp [v,lt]
  have vr : ∀ i, j<i → v (i+1) = y i := by
    intro i lt
    simp [v,show ¬i+1<j by omega,show i+1≠j by omega,show i≠j by omega]
  have step : ∀ i, i≤n → i≠j → v i < v (i+1) ∧ S.color (v i) (v (i+1)) = 2 := by
    intro i lt ne
    by_cases f : i<j
    · rw [vl _ f]
      have p := adj i (by omega)
      by_cases t : i+1=j
      · subst j
        rw [va]
        exact ⟨p.step ((A i).rep_mem S) (.inl rfl),p.rep_l⟩
      rw [vl (i+1) (by omega)]
      exact ⟨p.step ((A i).rep_mem S) ((A _).rep_mem S),p.both⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
    rw [vr (k+1) (by omega)]
    have p := adj k (by omega)
    by_cases t : k=j
    · subst k
      rw [ve]
      exact ⟨p.step (.inr rfl) ((A _).rep_mem S),p.r_rep⟩
    rw [vr k (by omega)]
    exact ⟨p.step ((A _).rep_mem S) ((A _).rep_mem S),p.both⟩
  have step' : ∀ i, i<n+1 → v i < v (i+1) := by
    intro i hi
    by_cases t : i=j
    · rw [t,va,ve];exact (A j).lt
    exact (step i (by omega) t).1
  have bound : ∀ i, v i < N := by
    intro i
    unfold v
    split
    · exact ((A _).bounds ((A _).rep_mem S)).2.2
    split
    · exact Nat.lt_trans (A j).lt (A j).top
    split
    · exact (A j).top
    · exact ((A _).bounds ((A _).rep_mem S)).2.2
  have turn : ∀ i, i+1<n+1 → z (v i) (v (i+1)) (v (i+2)) = true := by
    intro i hi
    by_cases t : i+1=j
    · subst j
      rw [vl _ (by omega : i<i+1),va,ve]
      exact left (by omega)
    by_cases u : i=j
    · subst i
      rw [va,ve,vr (j+1) (by omega)]
      exact right (by omega)
    exact H.turn (step' _ (by omega)) (step' _ hi) (bound _) (Nat.le_of_eq
      ((step i (by omega) u).2.trans (step (i+1) (by omega) t).2.symm))
  obtain ⟨_,path⟩ := walk_seq v (by omega : 1≤n+1) step' turn
  have := H.cup path (by omega) (bound _)
  omega

end CupBridge.Wings

namespace CupBridge.Wings
open PrefixETV
variable {N n a b c e q r i : Nat} {z : Sign} {S : Sweep N 3}


variable {P Q : Wing z N n}

def Wing.full (P : Wing z N n) : Segment N := ⟨P.a,P.e,P.ae,P.last⟩
def Wing.y (P : Wing z N n) (S : Sweep N 3) := P.full.rep S

theorem full_band (H : Board z S n) (gap : P.e<Q.a) : Band S P.full Q.full := by
  have lo := (Q.prot H).left _ gap
  have hi := (P.prot H).right _ gap (Nat.lt_trans Q.ae Q.last)
  refine ⟨gap,?_,(Q.prot H).left _ (Nat.lt_trans P.ae gap),?_⟩
  · change S.color P.e Q.a = 2
    omega
  · have := (P.prot H).right _ (Nat.lt_trans gap Q.ae) Q.last
    change S.color P.e Q.e ≤ 2
    omega

def Forced (S : Sweep N 3) (W : Nat → Wing z N n) (i : Nat) : Prop :=
  let P := W i
  (S.color P.a P.e = 1 ∧ S.color P.a P.b = 1 ∧ 0<i ∧
    z ((W (i-1)).y S) P.a P.e = false) ∨
  (S.color P.a P.e = 3 ∧ S.color P.c P.e = 3 ∧ i<n ∧
    z P.a P.e ((W (i+1)).y S) = false)

theorem types (H : Board z S n) (W : Nat → Wing z N n)
    (adj : ∀ i, i<n → (W i).e < (W (i+1)).a) (i : Nat) (hi : i ≤ n) :
    Forced S W i := by
  let A := fun j => (W j).full
  have k : ∀ j, j<n → Band S (A j) (A (j+1)) := fun _ h => full_band H (adj _ h)
  have rule :
      (0<i ∧ z ((W (i-1)).y S) (W i).a (W i).e = false) ∨
      (i<n ∧ z (W i).a (W i).e ((W (i+1)).y S) = false) := by
    apply Classical.byContradiction
    intro fail
    have T : ∀ w : Bool, (w = false → False) → w = true := by decide
    apply bottleneck H A k i hi
    · intro l
      exact T _ (fun f => fail (.inl ⟨l,f⟩))
    · intro r
      exact T _ (fun f => fail (.inr ⟨r,f⟩))
  let P := W i
  have pe := P.ae
  have last := P.last
  have lim := S.range pe last
  rcases rule with ⟨l,f⟩|⟨r,f⟩
  · have band : Band S (W (i-1)).full P.full := by
      have v := k (i-1) (by omega)
      rw [show i-1+1=i by omega] at v
      exact v
    have edge : S.color ((W (i-1)).y S) P.a = 2 := band.rep_l
    have prev : (W (i-1)).y S < P.a := band.step ((W _).full.rep_mem S) (.inl rfl)
    have h₁ := (before H P.path last prev).2
    have h₂ := S.range P.ab (Nat.lt_of_le_of_lt P.path.order.2.1 last)
    have lo : S.color P.a P.e < 2 := by
      by_cases t : 2 ≤ S.color P.a P.e
      · have u := H.turn prev pe last (by omega)
        exact Bool.noConfusion (u.symm.trans f)
      omega
    exact Or.inl ⟨show S.color P.a P.e = 1 by omega,show S.color P.a P.b = 1 by omega,l,f⟩
  · have band : Band S P.full (W (i+1)).full := k _ r
    have edge : S.color P.e ((W (i+1)).y S) = 2 := band.r_rep
    have nxt : P.e < (W (i+1)).y S := band.step (.inr rfl) ((W _).full.rep_mem S)
    have last' : (W (i+1)).y S < N := ((W _).full.bounds ((W _).full.rep_mem S)).2.2
    have h₁ := (after H P.path nxt last').2
    have h₂ := S.range P.ce last
    have ge : S.color P.a P.e > 2 := by
      by_cases t : S.color P.a P.e ≤ 2
      · have u := H.turn pe nxt last' (by omega)
        exact Bool.noConfusion (u.symm.trans f)
      omega
    exact Or.inr ⟨show S.color P.a P.e = 3 by omega,show S.color P.c P.e = 3 by omega,r,f⟩

end CupBridge.Wings

namespace CupBridge.Wings
open PrefixETV
variable {N n a b c e q r i : Nat} {z : Sign} {S : Sweep N 3}


variable {P Q : Wing z N n}

def Wing.cutL (P : Wing z N n) (h : 2 ≤ n) : Segment N :=
  ⟨P.b,P.e,Nat.lt_of_le_of_lt (P.bc h) P.ce,P.last⟩

def Wing.cutR (P : Wing z N n) (h : 2 ≤ n) : Segment N :=
  ⟨P.a,P.c,Nat.lt_of_lt_of_le P.ab (P.bc h),Nat.lt_trans P.ce P.last⟩

def Wing.shrink (P : Wing z N n) (S : Sweep N 3) (h : 2 ≤ n) : Segment N :=
  if S.color P.a P.e = 1 then P.cutL h else P.cutR h

theorem Wing.shL (P : Wing z N n) (h : 2 ≤ n) (e : S.color P.a P.e = 1) :
    P.shrink S h = P.cutL h := by simp [shrink,e]

theorem Wing.shR (P : Wing z N n) (h : 2 ≤ n) (e : S.color P.a P.e = 3) :
    P.shrink S h = P.cutR h := by simp [shrink,e]

theorem no_in (H : Board z S n) (Q : Wing z N n) (ax : a<q) (xb : q<Q.b)
    (c₁ : S.color a q = 1) : 2 ≤ S.color q Q.b := by
  have lim := S.range xb (Nat.lt_of_le_of_lt Q.path.order.2.1 Q.last)
  by_cases z : S.color q Q.b = 1
  · have w := replace_start H Q.path H.size Q.last xb z
    have := (before H w Q.last ax).2
    omega
  omega

theorem no_out (H : Board z S n) (P : Wing z N n) (cx : P.c<q) (xe : q<e)
    (ee : e<N) (c₃ : S.color q e = 3) : S.color P.c q ≤ 2 := by
  have qn := Nat.lt_trans xe ee
  have lim := S.range cx qn
  by_cases z : S.color P.c q = 3
  · have w := replace_end H P.path H.size cx qn z
    have := (after H w xe ee).2
    omega
  omega

theorem both_L (H : Board z S n) (gap : P.e<Q.a) (a₁ : S.color P.a P.e = 1)
    (b₁ : S.color P.a P.b = 1) : Band S (P.cutL H.size) (Q.cutL H.size) := by
  have eb := Nat.lt_trans gap Q.ab
  have be := (P.cutL H.size).lt
  have eq := (P.prot H).right
  refine ⟨eb,?_,no_in H Q P.ab (Nat.lt_trans be eb) b₁,?_⟩
  · have := eq Q.b eb (Nat.lt_of_le_of_lt Q.path.order.2.1 Q.last)
    have := no_in H Q P.ae eb a₁
    change S.color P.e Q.b = 2
    omega
  · have := eq Q.e (Nat.lt_trans gap Q.ae) Q.last
    change S.color P.e Q.e ≤ 2
    omega

theorem both_R (H : Board z S n) (gap : P.e<Q.a) (a₃ : S.color Q.a Q.e = 3)
    (c₃ : S.color Q.c Q.e = 3) : Band S (P.cutR H.size) (Q.cutR H.size) := by
  have ca := Nat.lt_trans P.ce gap
  have ac := (Q.cutR H.size).lt
  refine ⟨ca,?_,(Q.prot H).left _ (Nat.lt_trans P.ae gap),
    no_out H P (Nat.lt_trans ca ac) Q.ce Q.last c₃⟩
  have := (Q.prot H).left _ ca
  have := no_out H P ca Q.ae Q.last a₃
  change S.color P.c Q.a = 2
  omega

theorem left_right (H : Board z S n) (gap : P.e<Q.a) :
    Band S (P.cutL H.size) (Q.cutR H.size) := by
  have u := (P.cutL H.size).lt
  have v := (Q.cutR H.size).lt
  refine ⟨gap,(full_band H gap).mid,(Q.prot H).left _ (Nat.lt_trans u gap),?_⟩
  have := (P.prot H).right _ (Nat.lt_trans gap v) (Q.cutR H.size).top
  change S.color P.e (Q.cutR H.size).r ≤ 2
  omega

end CupBridge.Wings

namespace CupBridge.Wings
open PrefixETV
variable {N n a b c e q r i : Nat} {z : Sign} {S : Sweep N 3}


variable {P Q : Wing z N n}

theorem right_left (H : Board z S n) (gap : P.e<Q.a)
    (l : z P.a P.e Q.a = false) (r : z P.e Q.a Q.e = false) :
    Band S (P.cutR H.size) (Q.cutL H.size) := by
  have c := Nat.lt_trans P.ce gap
  have t := Nat.lt_trans gap Q.ab
  have ae := Nat.lt_trans P.ae gap
  have ab := Nat.lt_trans ae Q.ab
  have cb := Nat.lt_trans c Q.ab
  have ce := Nat.lt_trans c Q.ae
  have an := Nat.lt_trans Q.ae Q.last
  have bn := Nat.lt_of_le_of_lt Q.path.order.2.1 Q.last
  have lc := (after H P.path gap an).1
  have rb := (before H Q.path Q.last gap).1
  refine ⟨cb,?_,?_,?_⟩
  · change S.color P.c Q.b = 2
    have lim := S.range cb bn
    by_cases h₁ : S.color P.c Q.b = 1
    · exact False.elim (conflict H (replace_start H Q.path H.size Q.last cb h₁)
        Q.last P.ce gap Q.ae lc r)
    by_cases h₃ : S.color P.c Q.b = 3
    · exact False.elim (conflict H (replace_end H P.path H.size cb bn h₃)
        bn P.ae gap Q.ab l rb)
    omega
  · change 2 ≤ S.color P.a Q.b
    have lim := S.range ab bn
    by_cases h₁ : S.color P.a Q.b = 1
    · exact False.elim (conflict H (replace_start H Q.path H.size Q.last ab h₁)
        Q.last P.ae gap Q.ae l r)
    omega
  · change S.color P.c Q.e ≤ 2
    have lim := S.range ce Q.last
    by_cases h₃ : S.color P.c Q.e = 3
    · exact False.elim (conflict H (replace_end H P.path H.size ce Q.last h₃)
        Q.last P.ae gap Q.ae l r)
    omega

theorem adjacent (H : Board z S n) (W : Nat → Wing z N n)
    (gap : (W i).e < (W (i+1)).a) (l : Forced S W i) (r : Forced S W (i+1)) :
    Band S ((W i).shrink S H.size) ((W (i+1)).shrink S H.size) := by
  rcases l with ⟨l₁,l₂,_⟩|⟨l₁,_,_,nl⟩
  · rw [(W i).shL H.size l₁]
    rcases r with ⟨r₁,_⟩|⟨r₁,_⟩
    · rw [(W _).shL H.size r₁]
      exact both_L H gap l₁ l₂
    · rw [(W _).shR H.size r₁]
      exact left_right H gap
  · rw [(W i).shR H.size l₁]
    rcases r with ⟨r₁,_,_,nr⟩|⟨r₁,r₂,_⟩
    · rw [(W _).shL H.size r₁]
      have ly : (W i).y S = (W i).e := by simp [Wing.y,Segment.rep,Wing.full,l₁]
      have ry : (W (i+1)).y S = (W (i+1)).a := by simp [Wing.y,Segment.rep,Wing.full,r₁]
      rw [ry] at nl
      rw [Nat.add_sub_cancel,ly] at nr
      exact right_left H gap nl nr
    · rw [(W _).shR H.size r₁]
      exact both_R H gap r₁ r₂

end CupBridge.Wings

namespace CupBridge.Wings
open PrefixETV
variable {N n a b c e q r i : Nat} {z : Sign} {S : Sweep N 3}


theorem too_many (H : Board z S n) (W : Nat → Wing z N n)
    (order : ∀ i j, i<j → j≤n → (W i).e < (W j).a) : False := by
  have sz := H.size
  have adj : ∀ i, i<n → (W i).e < (W (i+1)).a := fun i hi => order _ _ (by omega) hi
  have each := types H W adj
  let v := fun i => (W i).shrink S H.size
  have rel : ∀ i, i<n → Band S (v i) (v (i+1)) :=
    fun i hi => adjacent H W (adj i hi) (each i (by omega)) (each (i+1) hi)
  obtain ⟨b,c,w⟩ := bands_path H v rel
  have first : (v 0).r = (W 0).c := by
    rcases each 0 (by omega) with ⟨_,_,lt,_⟩|⟨e,_⟩
    · omega
    unfold v
    rw [(W 0).shR H.size e]
    rfl
  have last : (v n).l = (W n).b := by
    rcases each n (by omega) with ⟨e,_⟩|⟨_,_,lt,_⟩
    · unfold v
      rw [(W n).shL H.size e]
      rfl
    omega
  rw [first,last] at w
  have gap := order 0 n (by omega) (by omega)
  have an := Nat.lt_trans (W n).ae (W n).last
  have bn := Nat.lt_of_le_of_lt (W n).path.order.2.1 (W n).last
  exact conflict H w bn (W 0).ce gap (W n).ab (after H (W 0).path gap an).1
    (before H (W n).path (W n).last gap).1

open PrefixETV.Terminal.Turn

/-- With no (n+2)-cup, no 5-cap, and no (n+1)-cup co-terminal with a 4-cap,
    it is impossible to find n+1 strictly separated (n+1)-cups. -/
theorem no_m (H : Four z N) (size : 2 ≤ n) (cup : Short z 0 N n)
    (cap : Short (PrefixETV.flip z) 0 N 3) (safe : Separate z N n 3)
    (W : Nat → Wing z N n) (order : ∀ i j, i<j → j≤n → (W i).e < (W j).a) : False := by
  apply too_many (S := turnSweep H (by decide : 2 ≤ 3)) _ W order
  refine ⟨size,cup,safe,?_⟩
  intro a b c ab bc cn col
  exact step_rev (range_rank (by decide : 1 ≤ 3))
    (growth_rank (four_flip H) (by decide : 1 ≤ 3) cap) ab bc cn col

#print axioms no_m

end CupBridge.Wings

namespace CupBridge.Wings
open PrefixETV PrefixETV.Terminal.Turn
variable {N n a b c e q r i : Nat} {z : Sign} {S : Sweep N 3}


theorem three_layers (H : Four z N) (size : 2 ≤ n) (cup : Short z 0 N n)
    (cap : Short (PrefixETV.flip z) 0 N 3) (safe : Separate z N n 3)
    (L : List Pair) (ok : ∀ p ∈ L, p.2 < N ∧ ∃ b c, Walk z p.1 b c p.2 n)
    (sep : L.Pairwise (fun p q => p.2 < q.1)) : L.length ≤ n := by
  by_cases small : L.length ≤ n
  · exact small
  have pick : ∀ i : Nat, ∃ W : Wing z N n,
      ∀ h : i<L.length, W.a = L[i].1 ∧ W.e = L[i].2 := by
    intro i
    by_cases hi : i<L.length
    · obtain ⟨mem,b,c,w⟩ := ok L[i] (List.getElem_mem hi)
      exact ⟨⟨_,b,c,_,w,mem⟩,fun _ => ⟨rfl,rfl⟩⟩
    have le : 0 < L.length := by omega
    obtain ⟨mem,b,c,w⟩ := ok L[0] (List.getElem_mem le)
    exact ⟨⟨_,b,c,_,w,mem⟩,fun h => False.elim (hi h)⟩
  let W := fun i => Classical.choose (pick i)
  have at_pos : ∀ i (h : i<L.length), (W i).a = L[i].1 ∧ (W i).e = L[i].2 :=
    fun i => Classical.choose_spec (pick i)
  exfalso
  apply no_m H size cup cap safe W
  intro i j ij jn
  have ix : i<L.length := by omega
  have jx : j<L.length := by omega
  rw [(at_pos i ix).2,(at_pos j jx).1]
  exact List.pairwise_iff_getElem.mp sep i j ix jx ij

#print axioms three_layers
end CupBridge.Wings

