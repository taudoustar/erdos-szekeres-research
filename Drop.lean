import Std
/-!
# A lower bound on the number of cups with a large drop between their endpoints

Standalone file, Lean 4.24.0 and Std only. See 首尾总和的下降.md.
The initial bound, PrefixETV.Terminal.Front.sign_drop, starts with signs on ordered triples,
one change at most on each quadruple, two length bounds and a common-endpoint exclusion.
It proves both the matching bound and the bound on every fixed position of the cups.
The conversion from Euclidean coordinates to the hypotheses on signs is external.
Points have numbers from zero, and label coordinates start at one.

The main intermediate theorems are two_cups, place, compress, final_big, flag_code,
get_long and Match.konig in PrefixETV.Terminal.Front.
-/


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

namespace PrefixETV.Terminal

noncomputable section
open Classical
variable {n : Nat}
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
def Run (m : Nat) (hue : Nat → Nat → Nat) (x y : Nat) : Prop :=
  ∃ t : Nat → Nat, t 0 = x ∧ t (m-1) = y ∧
    (∀ i, i < m-1 → t i < t (i+1)) ∧
    (∀ i, i+1 < m-1 → hue (t i) (t (i+1)) ≤ hue (t (i+1)) (t (i+2)))

structure Space where
  N : Nat
  m : Nat
  k : Nat
  size : 3 ≤ m
  hue : Nat → Nat → Nat
  up : Nat → Nat → Nat
  mark : Nat → Row
  ord : Nat → Nat → Nat
  good : ∀ x, x < N → Good (k+1) m (mark x)
  bounds : ∀ {x y}, x < y → y < N → 1 ≤ hue x y ∧ hue x y ≤ k+1
  step : ∀ {x y}, x < y → y < N →
    mark x (hue x y) ≤ up x y ∧ up x y < mark y (hue x y)
  exchange : ∀ {x y}, x < y → y < N → ∀ j, j ≤ k+1 →
    (j < hue x y → ord j x < ord j y) ∧
    (hue x y ≤ j → ord j y < ord j x)
  apart : ∀ {x y z w}, Run m hue x w → x < y → y < z → z < w → w < N →
    up y z ≤ up x y → up z w ≤ up y z → False

end PrefixETV.Terminal

namespace PrefixETV.Terminal.Slice
def At (P : Space) (x a b c : Nat) :=
  x < P.N ∧ P.mark x 1 = a ∧ P.mark x 2 = b ∧ P.mark x 3 = c

def Long (P : Space) (x y : Nat) := Run P.m P.hue x y

variable {P : Space} {f g : Row}
variable {v w r i a b c d e m s x y z u l n : Nat} {L : List Row}

theorem ordered (h : P.k=2) (B : At P x a b c) (C : At P y d e w)
    (u : a≤d) (v : b≤e) (s : c≤w) :
    x ≤ y := by
  apply Nat.le_of_not_lt;intro bad
  have ⟨pi,ik⟩ := P.bounds bad B.1
  have j := P.step bad B.1
  have yh : P.hue y x=1 ∨ P.hue y x=2 ∨ P.hue y x=3 := by omega
  unfold At at B C
  rcases yh with yy|yy|yy <;> rw [yy] at j <;> omega


theorem compare_three (h : P.k=2) (B : At P x a b c) (C : At P y d r w)
    (u : a≤d) (v : b≤r) (s : c≤w) (diff : a<d ∨ b<r ∨ c<w) :
    x < y ∧ ((P.hue x y=1 ∧ a ≤ P.up x y ∧ P.up x y < d) ∨
    (P.hue x y=2 ∧ b ≤ P.up x y ∧ P.up x y < r) ∨
    (P.hue x y=3 ∧ c ≤ P.up x y ∧ P.up x y < w)) := by
  have l := ordered h B C u v s
  have lt : x < y := by
    have ne : x ≠ y := by intro t;subst y; unfold At at B C;omega
    omega
  refine ⟨lt,?_⟩
  have ⟨pi,ik⟩ := P.bounds lt C.1
  have j := P.step lt C.1
  have yy : P.hue x y=1 ∨ P.hue x y=2 ∨ P.hue x y=3 := by omega
  unfold At at B C
  rcases yy with k|k|k <;> rw [k] at j <;> omega

theorem no_cap (L : Long P x w) (a : x<y) (b : y<z) (c : z<w)
    (i : w<P.N) (ab : P.up y z ≤ P.up x y) (bc : P.up z w ≤ P.up y z) : False :=
  P.apart L a b c i ab bc

theorem order_after {j : Nat} (lt : x<y) (ny : y < P.N)
    (hj : j ≤ P.k+1) (c : j<P.hue x y) :
    P.ord j x < P.ord j y := (P.exchange lt ny j hj).1 c

theorem order_before {j : Nat} (lt : x<y) (ny : y < P.N)
    (hj : j ≤ P.k+1) (c : P.hue x y ≤ j) :
    P.ord j y < P.ord j x := (P.exchange lt ny j hj).2 c

theorem order_force {j : Nat} (lt : x<y) (ny : y < P.N)
    (hj : j ≤ P.k+1) (c : P.ord j x < P.ord j y) :
    j<P.hue x y := by
  apply Nat.lt_of_not_le;intro le
  exact Nat.lt_asymm c (order_before lt ny hj le)

end PrefixETV.Terminal.Slice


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

namespace PrefixETV.Terminal.Turn
open PrefixETV
noncomputable section
open Classical
variable {N d m p q r s u v w x y k a b c t : Nat} {z : Sign}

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

variable {f g : Paint}

theorem safe (ap : Separate z N (m-1) 3) (sm : 3≤m)
    (tg : Bound N 3 f) (down : Growth (flip z) N f) (up : Growth z N g)
    (path : Run m (rev 3 f) x w) (xy : x<y) (yu : y<u) (uw : u<w) (wn : w<N)
    (ab : g y u ≤ g x y) (bc : g u w ≤ g y u) : False := by
  obtain ⟨T,a,b,lt,mono⟩ := path
  have sm' : 1 ≤ m-1 := by omega
  have top : ∀ i, i≤m-1 → T i<N := by
    intro i bound
    have hl : ∀ j, j≤m-1 → i≤j → T i≤T j := by
      intro j
      induction j with
      | zero =>
        intro _ hb
        rw [show i=0 by omega];omega
      | succ j ih =>
        intro hj ij
        by_cases eq : i=j+1
        · rw [eq];omega
        exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_of_lt (lt j (by omega)))
    have := hl (m-1) (Nat.le_refl _) bound
    omega
  obtain ⟨s,W⟩ := walk_seq (w:=z) T sm' lt (by
    intro i h
    exact step_rev tg down (lt i (by omega)) (lt (i+1) h) (top (i+2) (by omega)) (mono i h))
  rw [a,b] at W
  have one : flip z x y u=true := by
    cases e : z x y u with
    | false => simp [flip,e]
    | true => have := up xy yu (by omega) e;omega
  have two : flip z y u w=true := by
    cases e : z y u w with
    | false => simp [flip,e]
    | true => have := up yu uw wn e;omega
  exact ap W (((Walk.one xy).more yu one).more uw two) wn

def input (h : Four z N) (sm : 3≤m)
    (cup : Short z 0 N (m-1)) (cap : Short (flip z) 0 N 3)
    (ap : Separate z N (m-1) 3) : Space :=
  let f := rank (flip z) 3
  let g := rank z (m-1)
  have hf : Bound N 3 f := range_rank (by decide)
  have hg : Bound N (m-1) g := range_rank (by omega)
  have be : Between N (rev 3 f) := rev_between (between_rank (four_flip h) (by decide))
  have up : Growth z N g := growth_rank h (by omega) cup
  have dn : Growth (flip z) N f := growth_rank (four_flip h) (by decide) cap
  { N:=N, m:=m, k:=2, size:=sm
    hue:=rev 3 f, up:=g, mark:=label (rev 3 f) g m, ord:=order (rev 3 f) N
    good:=fun p _=> label_good _ _ (by omega) p
    bounds:=fun a b=>rev_bounds hf a b
    step:=fun a b => label_step hg up hf dn a b
    exchange:=by
      intro a b ab bn j _
      exact ⟨fun l=>less be (by omega) bn (Or.inl ⟨ab,l⟩),
             fun l=>less be bn (by omega) (Or.inr ⟨ab,l⟩)⟩
    apart:=safe ap sm hf dn up }

end
end PrefixETV.Terminal.Turn

namespace PrefixETV.Terminal.Front
open Slice Turn
noncomputable section
variable {P : Space} {s : Nat}

structure Rgate (P : Space) (s : Nat) where
  pt : Nat
  aux : Nat
  A : Nat
  L : Nat
  wide : Nat
  past : A < wide
  cut : wide ≤ s
  high : s < L
  bound : L ≤ P.m
  tag : At P pt 1 A L
  other : At P aux 1 wide L

structure Fgate (P : Space) (s : Nat) where
  pt : Nat
  aux : Nat
  a : Nat
  b : Nat
  low : Nat
  small : low < b
  cut : s < low
  left : a ≤ s+1
  bound : 1 ≤ a
  tag : At P pt a b P.m
  other : At P aux a low P.m

structure Span (P : Space) (s : Nat) where
  src : Nat
  dst : Nat
  r : Rgate P s
  f : Fgate P s
  L : Nat
  a : Nat
  lead : L < r.L
  trail : f.a < a
  large : s < L
  small : a ≤ s+1
  start : At P src 1 r.A L
  finish : At P dst a f.b P.m
  entire : Long P src dst

variable {x y z w : Nat}

def ordU (P : Space) (s x : Nat) := order P.up P.N s x

theorem tau (be : Between P.N P.up) (xy : x < y) (ny : y < P.N)
    (s : Nat) :
    (s < P.up x y → ordU P s x < ordU P s y) ∧
    (P.up x y ≤ s → ordU P s y < ordU P s x) :=
  ⟨fun lt=> less be (by omega) ny (.inl ⟨xy,lt⟩),
   fun le=> less be ny (by omega) (.inr ⟨xy,le⟩)⟩

theorem connect (h : P.k=2) (r : Rgate P s) (f : Fgate P s) :
    r.pt < f.pt ∧
       ((P.hue r.pt f.pt=1 ∧ P.up r.pt f.pt < f.a) ∨
       (P.hue r.pt f.pt=2 ∧ r.A ≤ P.up r.pt f.pt ∧ P.up r.pt f.pt < f.b) ∨
       (P.hue r.pt f.pt=3 ∧ r.L ≤ P.up r.pt f.pt)) := by
  have := r.cut
  have := r.past
  have := f.small
  have := f.cut
  have ⟨lt,c⟩ := compare_three h r.tag f.tag f.bound (by omega) r.bound (by omega)
  exact ⟨lt,by omega⟩

theorem head_link (h : P.k=2) (be : Between P.N P.up)
    (X : Span P s) (r : Rgate P s)
    (a : X.r.A ≤ r.A) (b : X.L < r.L)
    (orank : ordU P s X.r.pt ≤ ordU P s r.pt) :
    X.src < r.pt ∧ P.hue X.src r.pt=3 ∧ X.L ≤ P.up X.src r.pt := by
  have ⟨x,t⟩ := compare_three h X.start X.r.tag (by omega) (by omega) (Nat.le_of_lt X.lead)
    (Or.inr (Or.inr X.lead))
  have u := X.large
  have x1 := (tau be x X.r.tag.1 s).1 (by omega)
  have ⟨y,w⟩ := compare_three h X.start r.tag (by omega) a (by omega) (by omega)
  have z := (tau be y r.tag.1 s).2
  have v := r.cut
  have u' := r.past
  exact ⟨y,by omega⟩

theorem tail_link (h : P.k=2) (be : Between P.N P.up)
    (X : Span P s) (f : Fgate P s)
    (a : f.a < X.a) (b : f.b ≤ X.f.b)
    (orank : ordU P s X.f.pt ≤ ordU P s f.pt) :
    f.pt < X.dst ∧ P.hue f.pt X.dst=1 ∧ P.up f.pt X.dst < X.a := by
  have ⟨x,t⟩ := compare_three h X.f.tag X.finish (by have := X.trail;omega) (by omega)
    (by omega) (Or.inl X.trail)
  have u := X.small
  have x1 := (tau be x X.finish.1 s).2 (by omega)
  have ⟨y,w⟩ := compare_three h f.tag X.finish (by omega) b (by omega) (by omega)
  have z := (tau be y X.finish.1 s).1
  have v := f.cut
  have u' := f.small
  exact ⟨y,by omega⟩

end
end PrefixETV.Terminal.Front

namespace PrefixETV.Terminal.Front
open Slice Turn
noncomputable section
variable {P : Space} {s : Nat}

theorem into_left (h : P.k=2) (be : Between P.N P.up)
    (X : Span P s) (r : Rgate P s) (pa : X.a ≤ X.r.A + 1)
    (a : X.r.A ≤ r.A) (b : X.L < r.L)
    (orank : ordU P s X.r.pt ≤ ordU P s r.pt) :
    ordU P s r.pt < ordU P s X.f.pt := by
  have ⟨xy,xyc,xyu⟩ := head_link h be X r a b orank
  have ⟨tw,twc,twu⟩ := tail_link h be X X.f X.trail (Nat.le_refl _) (Nat.le_refl _)
  have ⟨yt,p⟩ := connect h r X.f
  have i := r.past
  have j := r.cut
  have k := X.f.small
  have l := X.f.cut
  have m := X.trail
  have n := X.f.bound
  have v := X.large
  have ⟨yz,q⟩ := compare_three h r.tag r.other (by omega) (by omega) (by omega) (by omega)
  have ⟨zw,t⟩ := compare_three h r.other X.finish (by omega) (by omega) r.bound (by omega)
  have hi : 1<P.hue r.aux X.dst := by
    apply Nat.lt_of_not_le; intro le
    exact no_cap X.entire xy yz zw X.finish.1 (by omega) (by omega)
  have h1 := order_after yz r.other.1 (by omega : 1≤P.k+1) (by omega)
  have h2 := order_after zw X.finish.1 (by omega) hi
  have h3 := order_before tw X.finish.1 (by omega : 1≤P.k+1) (by omega)
  have hh : 1<P.hue r.pt X.f.pt := order_force yt X.f.tag.1 (by omega : 1≤P.k+1) (by omega)
  apply (tau be yt X.f.tag.1 s).1
  apply Nat.lt_of_not_le;intro bad
  exact no_cap X.entire xy yt tw X.finish.1 (by omega) (by omega)

theorem into_right (h : P.k=2) (be : Between P.N P.up)
    (Y : Span P s) (f : Fgate P s) (pb : Y.f.b ≤ Y.L + 1)
    (a : f.a < Y.a) (b : f.b ≤ Y.f.b)
    (orank : ordU P s Y.f.pt ≤ ordU P s f.pt) :
    ordU P s f.pt < ordU P s Y.r.pt := by
  have ⟨xy,xyc,xyu⟩ := head_link h be Y Y.r (Nat.le_refl _) Y.lead (Nat.le_refl _)
  have ⟨tw,twc,twu⟩ := tail_link h be Y f a b orank
  have ⟨yt,p⟩ := connect h Y.r f
  have i := f.small
  have j := f.cut
  have k := Y.r.past
  have l := Y.r.cut
  have m := Y.lead
  have n := f.bound
  have v := Y.small
  have ⟨qt,q⟩ := compare_three h f.other f.tag (by omega) (by omega) (by omega) (by omega)
  have ⟨xq,t⟩ := compare_three h Y.start f.other (by omega) (by omega) (by have := Y.r.bound;omega) (by omega)
  have hi : P.hue Y.src f.aux ≤ 2 := by
    apply Nat.le_of_not_lt; intro gt
    exact no_cap Y.entire xq qt tw Y.finish.1 (by omega) (by omega)
  have h1 := order_before qt f.tag.1 (by omega : 2≤P.k+1) (by omega)
  have h2 := order_before xq f.other.1 (by omega) hi
  have h3 := order_after xy Y.r.tag.1 (by omega : 2≤P.k+1) (by omega)
  have hh : P.hue Y.r.pt f.pt ≤ 2 := by
    apply Nat.le_of_not_lt;intro gt
    have := order_after yt f.tag.1 (by omega) gt
    omega
  apply (tau be yt f.tag.1 s).2
  apply Nat.le_of_not_lt;intro bad
  exact no_cap Y.entire xy yt tw Y.finish.1 (by omega) (by omega)

theorem two_cups (h : P.k=2) (be : Between P.N P.up)
    (X Y : Span P s) (pa : X.a ≤ X.r.A + 1) (pb : Y.f.b ≤ Y.L + 1)
    (a : X.r.A ≤ Y.r.A) (b : X.f.b ≤ Y.f.b)
    (la : X.L < Y.r.L) (al : X.f.a < Y.a) : False := by
  have l := into_left h be X X.r pa (Nat.le_refl _) X.lead (Nat.le_refl _)
  have r := into_right h be Y Y.f pb Y.trail (Nat.le_refl _) (Nat.le_refl _)
  have hl : ordU P s Y.r.pt < ordU P s X.f.pt := by
    by_cases u : ordU P s X.r.pt ≤ ordU P s Y.r.pt
    · exact into_left h be X Y.r pa a la u
    omega
  exact Nat.lt_asymm hl (into_right h be Y X.f pb al b (by omega))
end
end PrefixETV.Terminal.Front
#print axioms PrefixETV.Terminal.Front.two_cups

namespace PrefixETV.Terminal.Front
open Slice Turn
noncomputable section
open Classical
variable {P : Space} {s x y z w a b c d i j k m u v r p q D K H : Nat}
variable {L : List Nat} {G : Nat → Nat → Prop}
set_option maxHeartbeats 3000000 in
theorem game (A00 A01 A10 A11 B00 B01 B10 B11 C00 C01 C10 C11 L R : Prop)
    (anti : (A11 → A01) ∧ (A01 → A00) ∧ (A11 → A10) ∧ (A10 → A00) ∧
       (B11 → B01) ∧ (B01 → B00) ∧ (B11 → B10) ∧ (B10 → B00) ∧
       (C11 → C01) ∧ (C01 → C00) ∧ (C11 → C10) ∧ (C10 → C00))
    (one : ¬((A01 ∧ ¬A10) ∧ (B10 ∧ ¬B01) ∧ (C01 ∧ ¬C10)))
    (two : ¬((A10 ∧ ¬A01) ∧ (B01 ∧ ¬B10) ∧ (C10 ∧ ¬C01)))
    (l : L → (A00 → B00) ∧ (A01 → B01) ∧ (A10 → B10) ∧ (A11 → B11) ∧ (C01 ↔ C10))
    (r : R → (B00 → C00) ∧ (B01 → C01) ∧ (B10 → C10) ∧ (B11 → C11) ∧ (A01 ↔ A10)) :
     (¬A00 ∧ ¬B00 ∧ ¬C00) ∨
     (¬A01 ∧ ¬B01 ∧ C00) ∨
     (¬A10 ∧ B00 ∧ ¬C01 ∧ ¬R) ∨
     (¬A11 ∧ B01 ∧ C01) ∨
     (A00 ∧ ¬B10 ∧ ¬C10 ∧ ¬L) ∨
     (A01 ∧ ¬B11 ∧ C10 ∧ ¬L) ∨
     (A10 ∧ B10 ∧ ¬C11 ∧ ¬R) ∨
     (A11 ∧ B11 ∧ C11) := by
  grind (splits := 64)
end
end PrefixETV.Terminal.Front

namespace PrefixETV.Terminal.Front
open Slice Turn
noncomputable section
open Classical
variable {P : Space} {s x y z w a b c d i j k m u v r p q D K H : Nat}
variable {L : List Nat} {G : Nat → Nat → Prop}

def left (i : Nat) := if i=1 then 2 else 1
def right (i : Nat) := if i=3 then 2 else 3

def fits (t p : Nat) := t=p ∨ t=p+1

def legal (P : Space) (v i p q : Nat) :=
  fits (P.mark v (left i)) p ∧ fits (P.mark v (right i)) q

-- G u v requires that v outrank u. Moving one unit from u to v is allowed iff not G u v.
inductive Trip (P : Space) (L : List Nat) (G : Nat → Nat → Prop) (w : Nat) :
    Nat → Nat → Nat → Nat → Prop
  | start : w ∈ L → P.mark w 1=1 →
      Trip P L G w w 1 (P.mark w 2) (P.mark w 3)
  | swap {x i p q} : Trip P L G w x i p q → i < 3 →
      P.mark x i = P.mark x (i+1) → Trip P L G w x (i+1) p q
  | go {x y i p q} : Trip P L G w x i p q → y ∈ L → x < y → P.hue x y=i →
      P.mark x i+1=P.mark y i → legal P x i p q → legal P y i p q →
      Trip P L G w y i p q
  | downL {x i p q} : Trip P L G w x i (p+1) q →
      P.mark x (left i)=p+1 → Trip P L G w x i p q
  | downR {x i p q} : Trip P L G w x i p (q+1) →
      P.mark x (right i)=q+1 → Trip P L G w x i p q
  | giveL {x i p q} : Trip P L G w x i (p+1) q →
      P.mark x (left i)=p+1 → P.mark x (right i)=q+1 → ¬G (p+1) (q+1) →
      Trip P L G w x i p (q+1)
  | giveR {x i p q} : Trip P L G w x i p (q+1) →
      P.mark x (left i)=p+1 → P.mark x (right i)=q+1 → ¬G (q+1) (p+1) →
      Trip P L G w x i (p+1) q

def reach (P : Space) (L : List Nat) (G : Nat → Nat → Prop) (v i p q : Nat) :=
  ∃ w, Trip P L G w v i p q

theorem reach.down1 (h : reach P L G v i a q) (e : P.mark v (left i) = a) :
    reach P L G v i (a-1) q := by
  cases a with
  | zero => exact h
  | succ a => obtain ⟨w,t⟩ := h; exact ⟨w,.downL t e⟩

theorem reach.down2 (h : reach P L G v i p b) (e : P.mark v (right i) = b) :
    reach P L G v i p (b-1) := by
  cases b with
  | zero => exact h
  | succ b => obtain ⟨w,t⟩ := h; exact ⟨w,.downR t e⟩

theorem reach.sw (h : reach P L G v i a b) (fi : i < 3) (e : P.mark v i=P.mark v (i+1)) :
    reach P L G v (i+1) a b := by
  obtain ⟨w,t⟩ := h;exact ⟨w,.swap t fi e⟩

theorem gives1 (aa : a>0) (bb : b>0)
    (e : P.mark v (left i) = a) (f : P.mark v (right i) = b)
    (h : reach P L G v i a (b-1)) (no : ¬ reach P L G v i (a-1) b) :
    G a b := by
  obtain ⟨w,t⟩ := h
  cases a <;> cases b <;> try omega
  exact Classical.byContradiction fun k => no ⟨w,.giveL t e f k⟩

theorem gives2 (aa : a>0) (bb : b>0)
    (e : P.mark v (left i) = a) (f : P.mark v (right i) = b)
    (h : reach P L G v i (a-1) b) (no : ¬ reach P L G v i a (b-1)) :
    G b a := by
  obtain ⟨w,t⟩ := h
  cases a <;> cases b <;> try omega
  exact Classical.byContradiction fun k => no ⟨w,.giveR t e f k⟩

theorem eq_bits (i : Nat) (aa : 0 < a) (irr : ¬G a a)
    (e : P.mark v (left i) = a) (f : P.mark v (right i) = a) :
    reach P L G v i (a-1) a ↔ reach P L G v i a (a-1) := by
  constructor
  · intro h;exact Classical.byContradiction fun no => irr (gives2 aa aa e f h no)
  · intro h;exact Classical.byContradiction fun no => irr (gives1 aa aa e f h no)

structure Safe (G : Nat → Nat → Prop) : Prop where
  irr : ∀ a, ¬ G a a
  two : ∀ {a b}, G a b → G b a → False
  three : ∀ {a b c}, G a b → G b c → G c a → False

def agree (a x : Nat) (F : Prop) := fits a x ∧ (F ↔ a=x)

def solution (P : Space) (L : List Nat) (G : Nat → Nat → Prop)
    (v x y z : Nat) :=
  x ≤ y ∧ y ≤ z ∧
  agree (P.mark v 1) x (reach P L G v 1 y z) ∧
  agree (P.mark v 2) y (reach P L G v 2 x z) ∧
  agree (P.mark v 3) z (reach P L G v 3 x y)

end
end PrefixETV.Terminal.Front

namespace PrefixETV.Terminal.Front
open Slice Turn
noncomputable section
open Classical
variable {P : Space} {s x y z w a b c d i j k m u v r p q D K H : Nat}
variable {L : List Nat} {G : Nat → Nat → Prop}

theorem aff (F : Prop) (p : F) (x : Nat) : agree x x F := ⟨.inl rfl,iff_of_true p rfl⟩
theorem neg (F : Prop) (p : ¬F) (u : x>0) : agree x (x-1) F :=
   ⟨.inr (by omega),iff_of_false p (by omega)⟩

set_option maxHeartbeats 1000000 in
theorem place (h : P.k=2) (g : Safe G) (l : v<P.N) (L : List Nat) :
    ∃ x y z, solution P L G v x y z := by
  let a := P.mark v 1
  have ea : P.mark v 1 = a := rfl
  let b := P.mark v 2
  have eb : P.mark v 2 = b := rfl
  let c := P.mark v 3
  have ec : P.mark v 3 = c := rfl
  have aa := (P.good v l).1 1 (by decide) (by omega)
  have bb := (P.good v l).1 2 (by decide) (by omega)
  have cc := (P.good v l).1 3 (by decide) (by omega)
  have ab := (P.good v l).2 1 2 (by decide) (by decide) (by omega)
  have bc := (P.good v l).2 2 3 (by decide) (by decide) (by omega)
  rw [ea] at aa ab
  rw [eb] at bb ab bc
  rw [ec] at cc bc
  have t := game
      (reach P L G v 1 (b-1) (c-1)) (reach P L G v 1 (b-1) c) (reach P L G v 1 b (c-1)) (reach P L G v 1 b c)
      (reach P L G v 2 (a-1) (c-1)) (reach P L G v 2 (a-1) c) (reach P L G v 2 a (c-1)) (reach P L G v 2 a c)
      (reach P L G v 3 (a-1) (b-1)) (reach P L G v 3 (a-1) b) (reach P L G v 3 a (b-1)) (reach P L G v 3 a b)
      (a=b) (b=c)
      ⟨fun h => h.down1 eb,fun h => h.down2 ec,fun h => h.down2 ec,fun h => h.down1 eb,
       fun h => h.down1 ea,fun h => h.down2 ec,fun h => h.down2 ec,fun h => h.down1 ea,
       fun h => h.down1 ea,fun h => h.down2 eb,fun h => h.down2 eb,fun h => h.down1 ea⟩
      (by
        rintro ⟨⟨u,v⟩,⟨w,x⟩,y,z⟩
        exact g.three (gives2 bb.1 cc.1 eb ec u v) (gives2 aa.1 bb.1 ea eb y z)
              (gives1 aa.1 cc.1 ea ec w x))
      (by
        rintro ⟨⟨u,v⟩,⟨w,x⟩,y,z⟩
        exact g.three (gives1 bb.1 cc.1 eb ec u v) (gives2 aa.1 cc.1 ea ec w x)
              (gives1 aa.1 bb.1 ea eb y z))
      (by
        intro l
        have eq : P.mark v 1=P.mark v 2 := by omega
        rw [←l]
        refine ⟨fun h => h.sw (by decide) eq,fun h => h.sw (by decide) eq,
           fun h => h.sw (by decide) eq,fun h => h.sw (by decide) eq,?_⟩
        exact eq_bits 3 aa.1 (g.irr _) ea (eb.trans l.symm))
      (by
        intro r
        have eq : P.mark v 2=P.mark v 3 := by omega
        rw [←r]
        refine ⟨fun h => h.sw (by decide) eq,fun h => h.sw (by decide) eq,
           fun h => h.sw (by decide) eq,fun h => h.sw (by decide) eq,?_⟩
        exact eq_bits 1 bb.1 (g.irr _) eb (ec.trans r.symm))
  unfold solution
  simp only [ea,eb,ec]
  rcases t with ⟨u,w,r⟩|⟨u,w,r⟩|⟨u,w,r,s⟩|⟨u,w,r⟩|⟨u,w,r,s⟩|⟨u,w,r,s⟩|⟨u,w,r,s⟩|⟨u,w,r⟩
  · exact ⟨a-1,b-1,c-1,by omega,by omega,neg _ u aa.1,neg _ w bb.1,neg _ r cc.1⟩
  · exact ⟨a-1,b-1,c,by omega,by omega,neg _ u aa.1,neg _ w bb.1,aff _ r _⟩
  · exact ⟨a-1,b,c-1,by omega,by omega,neg _ u aa.1,aff _ w _,neg _ r cc.1⟩
  · exact ⟨a-1,b,c,by omega,by omega,neg _ u aa.1,aff _ w _,aff _ r _⟩
  · exact ⟨a,b-1,c-1,by omega,by omega,aff _ u _,neg _ w bb.1,neg _ r cc.1⟩
  · exact ⟨a,b-1,c,by omega,by omega,aff _ u _,neg _ w bb.1,aff _ r _⟩
  · exact ⟨a,b,c-1,by omega,by omega,aff _ u _,aff _ w _,neg _ r cc.1⟩
  · exact ⟨a,b,c,by omega,by omega,aff _ u _,aff _ w _,aff _ r _⟩

end
end PrefixETV.Terminal.Front

namespace PrefixETV.Terminal.Front
open Slice Turn
noncomputable section
open Classical
variable {P : Space} {s x y z w a b c d i j k m u v r p q D K H : Nat}
variable {L : List Nat} {G : Nat → Nat → Prop}

def finalPair (P : Space) (L : List Nat) (G : Nat → Nat → Prop) (w v : Nat) :=
   P.mark v 3=P.m ∧ Trip P L G w v 3 (P.mark v 1-1) (P.mark v 2-1)

theorem reach.minimal (h : reach P L G v 3 x y)
    (u : fits (P.mark v 1) x) (w : fits (P.mark v 2) y) :
    reach P L G v 3 (P.mark v 1-1) (P.mark v 2-1) := by
  have p : reach P L G v 3 (P.mark v 1-1) y := by
    rcases u with eq|eq
    · rw [eq];exact h.down1 eq
    · rwa [eq]
  rcases w with eq|eq
  · rw [eq];exact p.down2 eq
  · rwa [eq]

theorem reaches (u : v∈L) (t : P.mark v 1=1)
   (p : fits (P.mark v 2) x) (q : fits (P.mark v 3) y) :
   reach P L G v 1 x y := by
  have b : reach P L G v 1 (P.mark v 2) (P.mark v 3) := ⟨v,.start u t⟩
  have ht : reach P L G v 1 x (P.mark v 3) := by
    rcases p with eq|eq
    · rwa [eq] at b
    · simpa only [eq,Nat.add_sub_cancel] using b.down1 rfl
  rcases q with eq|eq
  · rwa [eq] at ht
  · simpa only [eq,Nat.add_sub_cancel] using ht.down2 rfl

theorem inside (h : P.k=2) (hL : ∀ a∈L, a<P.N)
    (no : ∀ a b, ¬ finalPair P L G a b)
    (hv : v∈L) (sol : solution P L G v x y z) :
    1≤x ∧ z<P.m := by
  obtain ⟨_,_,⟨fx,eq1⟩,⟨fy,_⟩,⟨fz,eq3⟩⟩ := sol
  have a := (P.good v (hL _ hv)).1 1 (by decide) (by omega)
  have c := (P.good v (hL _ hv)).1 3 (by decide) (by omega)
  constructor
  · by_cases low : P.mark v 1=1
    · have := eq1.mp (reaches hv low fy fz);omega
    unfold fits at fx;omega
  · by_cases high : P.mark v 3=P.m
    · have d : ¬reach P L G v 3 x y := by
        intro t
        obtain ⟨w,W⟩ := t.minimal fx fy
        exact no w v ⟨high,W⟩
      have ne := mt eq3.mpr d
      unfold fits at fz;omega
    unfold fits at fz;omega

theorem collision (hv : v∈L) (vn : v<P.N)
    (u : x<v) (hue : P.hue x v=i)
    (a : agree (P.mark x i) r (reach P L G x i p q))
    (b : agree (P.mark v i) r (reach P L G v i p q))
    (ap : legal P x i p q) (bp : legal P v i p q) : False := by
  have e := P.step u vn
  rw [hue] at e
  obtain ⟨ia,eq⟩ := a
  obtain ⟨ib,eq'⟩ := b
  unfold fits at ia ib
  obtain ⟨w,t⟩ := eq.mpr (by omega)
  have := eq'.mp ⟨w,.go t hv u hue (by omega) ap bp⟩
  omega

theorem unique (h : P.k=2) (hv : v∈L) (vn : v<P.N)
    (u : w<v) (W : solution P L G w x y z) (V : solution P L G v x y z) : False := by
  obtain ⟨_,_,A,B,C⟩ := W
  obtain ⟨_,_,E,F,H⟩ := V
  have := P.bounds u vn
  have : P.hue w v=1 ∨ P.hue w v=2 ∨ P.hue w v=3 := by omega
  rcases this with e|e|e
  · exact collision hv vn u e A E ⟨B.1,C.1⟩ ⟨F.1,H.1⟩
  · exact collision hv vn u e B F ⟨A.1,C.1⟩ ⟨E.1,H.1⟩
  · exact collision hv vn u e C H ⟨A.1,B.1⟩ ⟨E.1,F.1⟩

theorem compress (h : P.k=2) (g : Safe G)
    (hL : ∀ a∈L, a<P.N) (lt : L.Pairwise (· < ·))
    (no : ∀ a b, ¬ finalPair P L G a b) :
    L.length ≤ choose (P.m+1) 3 := by
  have sel : ∀ v, ∃ f : Row, v∈L →
      Good 3 (P.m-1) f ∧ solution P L G v (f 1) (f 2) (f 3) := by
    intro v
    by_cases t : v∈L
    · obtain ⟨x,y,z,sol⟩ := place h g (hL v t) L
      obtain ⟨a,b⟩ := inside h hL no t sol
      have := sol.1
      have := sol.2.1
      refine ⟨fun i=> if i=1 then x else if i=2 then y else z,fun _ => ⟨?_,sol⟩⟩
      constructor
      · intro i lo hi;dsimp only;repeat' first | omega | split
      · intro i j lo ij hi;dsimp only;repeat' first | omega | split
    exact ⟨fun _=>0,fun t' => False.elim (t t')⟩
  let f := fun v => Classical.choose (sel v)
  have spec : ∀ v∈L, Good 3 (P.m-1) (f v) ∧
      solution P L G v (f v 1) (f v 2) (f v 3) :=
    fun v e => Classical.choose_spec (sel v) e
  have b := count_grid 3 (P.m-1) (L.map f) (by
    intro t mem;obtain ⟨v,vL,rfl⟩ := List.mem_map.mp mem;exact (spec v vL).1) (by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ lt
    intro x y hx hy xy
    by_cases a : f x 1=f y 1
    · by_cases b : f x 2=f y 2
      · by_cases c : f x 3=f y 3
        · have r := (spec x hx).2
          rw [a,b,c] at r
          exact False.elim (unique h hy (hL _ hy) xy r (spec y hy).2)
        exact ⟨3,by decide,by decide,c⟩
      exact ⟨2,by decide,by decide,b⟩
    exact ⟨1,by decide,by decide,a⟩)
  have := P.size
  rwa [List.length_map,box_val _ _ (by omega),show 3+(P.m-1)-1=P.m+1 by omega] at b

#print axioms compress
end
end PrefixETV.Terminal.Front

namespace PrefixETV.Terminal.Front
open Slice Turn
noncomputable section
open Classical
variable {P : Space} {s x y z w a b c d i j k m u v r p q D K H : Nat}
variable {L : List Nat} {G : Nat → Nat → Prop}

def Chain (P : Space) (L : List Nat) (w x i d : Nat) :=
  ∃ T : Row, T 0=w ∧ T d=x ∧
    (∀ j,j≤d → T j∈L) ∧
    (∀ j,j<d → T j<T (j+1)) ∧
    (∀ j,j+1<d → P.hue (T j) (T (j+1)) ≤ P.hue (T (j+1)) (T (j+2))) ∧
    (∀ j,j<d → P.hue (T j) (T (j+1)) ≤ i)

theorem Chain.step (ch : Chain P L w x i d) (l : y∈L)
    (lt : x<y) (co : P.hue x y=i) : Chain P L w y i (d+1) := by
  obtain ⟨T,f,g,hi,incr,mono,stop⟩ := ch
  let u : Row := fun k => if k≤d then T k else y
  have e : ∀ j, j≤d → u j = T j := fun j h=>if_pos h
  have r : u (d+1) = y := if_neg (by omega)
  refine ⟨u,(e 0 (by omega)).trans f,r,?_,?_,?_,?_⟩
  · intro j hj;by_cases a : j≤d
    · rw [e j a];exact hi j a
    rw [show j=d+1 by omega,r];exact l
  · intro j hj;by_cases a : j<d
    · rw [e j (by omega),e (j+1) (by omega)];exact incr j a
    rw [show j=d by omega,r,e d (by omega),g];exact lt
  · intro j hj;rw [e j (by omega),e (j+1) (by omega)]
    by_cases a : j+1<d
    · rw [e (j+2) (by omega)];exact mono j a
    rw [show j+2=d+1 by omega,r,show T (j+1)=x by rw [show j+1=d by omega,g],co]
    have := stop j (by omega)
    rwa [show j+1=d by omega,g] at this
  · intro j hj;by_cases a : j<d
    · rw [e j (by omega),e (j+1) (by omega)];exact stop j a
    rw [show j=d by omega,r,e d (by omega),g,co];omega

theorem Trip.chain (t : Trip P L G w v i p q) :
    w∈L ∧ v∈L ∧ P.mark w 1=1 ∧ 1 ≤ i ∧ i≤3 ∧ 1≤P.mark v i ∧
    Chain P L w v i (P.mark v i-1) := by
  induction t with
  | start h one =>
    refine ⟨h,h,one,by decide,by decide,by omega,?_⟩
    rw [one]
    exact ⟨fun _=>w,rfl,rfl,fun _ _=>h,fun _ e=>by omega,fun _ e=>by omega,fun _ e=>by omega⟩
  | swap t i eq ih =>
    obtain ⟨a,b,c,d,e,f,j⟩ := ih
    refine ⟨a,b,c,by omega,by omega,by omega,?_⟩
    rw [←eq]
    obtain ⟨u,g,h,l,m,n,o⟩ := j
    exact ⟨u,g,h,l,m,n,fun _ r=> Nat.le.step (o _ r)⟩
  | @go x y i p q t l lt co eq _ _ ih =>
    obtain ⟨a,_,c,d,e,f,j⟩ := ih
    refine ⟨a,l,c,d,e,by omega,?_⟩
    rw [show P.mark y i-1 = (P.mark x i-1)+1 by omega]
    exact j.step l lt co
  | downL _ _ ih | downR _ _ ih | giveL _ _ _ _ ih | giveR _ _ _ _ ih => exact ih

theorem finalPair.run (t : finalPair P L G w v) :
    w∈L ∧ v∈L ∧ P.mark w 1=1 ∧ P.mark v 3=P.m ∧ Long P w v := by
  obtain ⟨a,b,c,_,_,_,W⟩ := t.2.chain
  rw [t.1] at W
  obtain ⟨T,u,r,_,i,j,_⟩ := W
  exact ⟨a,b,c,t.1,T,u,r,i,j⟩

end
end PrefixETV.Terminal.Front

namespace PrefixETV.Terminal.Front
open Slice Turn
noncomputable section
open Classical
variable {P : Space} {s x y z w a b c d i j k m u v r p q D K H : Nat}
variable {L : List Nat} {G : Nat → Nat → Prop}

def wall (K a : Nat) := a-a%K + K

theorem wall_prop (pk : 0<K) (a : Nat) : a < wall K a ∧ wall K a ≤ a+K ∧ wall K a%K=0 := by
  have := Nat.mod_lt a pk
  have u := Nat.mod_add_div a K
  have e : wall K a=K*(a/K)+K := by unfold wall; omega
  rw [e,Nat.add_mod_right,Nat.mul_mod_right];omega

theorem mod_down (lo : p≤x) (hi : x≤p+D) (bad : D<x%K) : p%K≠0 := by
  intro eq
  have e : x%K=(p%K+(x-p))%K := by
    rw [Nat.mod_add_mod,show p+(x-p)=x by omega]
  rw [eq,Nat.zero_add] at e
  have := Nat.mod_le (x-p) K
  omega

def guard (D K a b : Nat) :=
  D<a%K ∧ D<b%K ∧ D<(a+b+1)%K

def prefer (K : Nat) (G : Nat → Nat → Prop) :=
  ∀ u v, u%K≠0 → v%K=0 → G u v

theorem transfer_mod (wallP : prefer K G) (ok : guard D K a b)
    (lo : p+1+q≤a+b) (hi : a+b≤p+1+q+D) (ng : ¬G (p+1) (q+1)) :
    (q+1)%K≠0 := by
  intro e
  by_cases u : (p+1)%K=0
  · have w := mod_down (p:=p+1+(q+1)) (by omega : p+1+(q+1) ≤ a+b+1)
      (by omega) ok.2.2
    exact w (by rw [Nat.add_mod,u,e,Nat.zero_add,Nat.zero_mod])
  exact ng (wallP _ _ u e)

def requestedA (D : Nat) (G : Nat → Nat → Prop) (a b : Nat) :=
  ∀ u, u≤a → a≤u+D → G u (b+1)
def requestedB (D : Nat) (G : Nat → Nat → Prop) (a b : Nat) :=
  ∀ u, u≤b → b≤u+D → G u (a+1)

structure Target (D K : Nat) (G : Nat → Nat → Prop) (a b p q : Nat) : Prop where
  sum : p+q ≤ a+b
  low : a+b≤p+q+D → p<wall K a ∨ q<wall K a
  high : a+b≤p+q+D → p<wall K b ∧ q<wall K b
  one : a+b≤p+q+D → requestedA D G a b → p≤b ∧ q≤b
  two : a+b≤p+q+D → requestedB D G a b → p≤a ∨ q≤a

variable {p' q' : Nat}

theorem Target.flip (r : Target D K G a b p q) : Target D K G a b q p :=
  ⟨by have := r.sum;omega,fun h => (r.low (by omega)).symm,
    fun h => (r.high (by omega)).symm,fun h i => (r.one (by omega) i).symm,
    fun h i => (r.two (by omega) i).symm⟩

theorem Target.down (r : Target D K G a b p q) (u : p'≤p) (v : q'≤q) :
    Target D K G a b p' q' := by
  have := r.sum
  refine ⟨by omega,?_,?_,?_,?_⟩
  · intro h;have := r.low (by omega);omega
  · intro h;have := r.high (by omega);omega
  · intro h i;have := r.one (by omega) i;omega
  · intro h i;have := r.two (by omega) i;omega

theorem Target.transfer (r : Target D K G a b (p+1) q)
    (pk : 0<K) (wallP : prefer K G) (ok : guard D K a b)
    (ng : ¬G (p+1) (q+1)) :
    Target D K G a b p (q+1) := by
  have lo := r.sum
  have ne : a+b≤p+(q+1)+D → (q+1)%K≠0 :=
    fun h=>transfer_mod wallP ok lo (by omega) ng
  refine ⟨by omega,?_,?_,?_,?_⟩
  · intro h
    have := r.low (by omega)
    have bad : q+1≠wall K a := by
      intro e;exact ne h (e ▸ (wall_prop pk a).2.2)
    omega
  · intro h
    have := r.high (by omega)
    have bad : q+1≠wall K b := by
      intro e;exact ne h (e ▸ (wall_prop pk b).2.2)
    omega
  · intro h req
    have l := r.one (by omega) req
    by_cases w : q=b
    · rw [w] at ng;exact (ng (req (p+1) (by omega) (by omega))).elim
    omega
  · intro h req
    have l := r.two (by omega) req
    by_cases w : q=a
    · rw [w] at ng;exact (ng (req (p+1) (by omega) (by omega))).elim
    omega

theorem Trip.target (t : Trip P L G w v i p q)
    (ab : P.mark w 2 ≤ P.mark w 3) (pk : 0<K) (wallP : prefer K G)
    (ok : guard D K (P.mark w 2) (P.mark w 3)) :
    Target D K G (P.mark w 2) (P.mark w 3) p q := by
  induction t with
  | start h one =>
    have u := wall_prop pk (P.mark w 2)
    have v := wall_prop pk (P.mark w 3)
    exact ⟨Nat.le_refl _,fun _ => Or.inl u.1,fun _ => by omega,fun _ _ => by omega,
           fun _ _=> Or.inl (Nat.le_refl _)⟩
  | swap _ _ _ ih | go _ _ _ _ _ _ _ ih => exact ih
  | downL _ _ ih => exact ih.down (by omega) (by omega)
  | downR _ _ ih => exact ih.down (by omega) (by omega)
  | giveL _ _ _ ng ih => exact ih.transfer pk wallP ok ng
  | giveR _ _ _ ng ih => exact (ih.flip.transfer pk wallP ok ng).flip

end
end PrefixETV.Terminal.Front

namespace PrefixETV.Terminal.Front
open Slice Turn
noncomputable section
open Classical
variable {P : Space} {s x y z w a b c d i j k m u v r p q D K H : Nat}
variable {L : List Nat} {G : Nat → Nat → Prop}

structure Params (D K H : Nat) : Prop where
  pos : 1≤D
  gap : D+2≤K
  wide : 8*K≤H

structure Card (P : Space) (L : List Nat) (K : Nat) where
  src : Nat
  dst : Nat
  A : Nat
  B : Nat
  a : Nat
  b : Nat
  pre : src ∈ L
  post : dst ∈ L
  start : At P src 1 A B
  finish : At P dst a b P.m
  long : Long P src dst
  near : A ≤ a+2*K ∧ a ≤ A+2*K ∧ B ≤ b+2*K ∧ b ≤ B+2*K

namespace Card
def fst (X : Card P L K) := X.a≤X.A+1
def snd (X : Card P L K) := X.b≤X.B+1
def inCut (X : Card P L K) (H s : Nat) := X.A+H ≤ s ∧ s+H ≤ X.B
end Card

def clear (P : Space) (L : List Nat) (K H : Nat) :=
  ∀ (X Y : Card P L K) (s : Nat), H∣s → s≤P.m → X.inCut H s → Y.inCut H s →
     X.fst → Y.snd → X.A≤Y.A+2*K → X.B≤Y.B+2*K → False

def placed (P : Space) (L : List Nat) (D H : Nat) (K : Nat) :=
  ∀ w∈L, P.mark w 1=1 →
     P.mark w 2 + 6*H < P.mark w 3 ∧ guard D K (P.mark w 2) (P.mark w 3)

def raise (P : Space) (L : List Nat) (D K u v : Nat) :=
  (u%K≠0 ∧ v%K=0) ∨ (u%K≠0 ∧ v%K≠0 ∧
    ((∃ X : Card P L K, X.fst ∧ u≤X.A ∧ X.A≤u+D ∧ v=X.B+1) ∨
     (∃ Y : Card P L K, Y.snd ∧ u≤Y.B ∧ Y.B≤u+D ∧ v=Y.A+1)))

theorem priority (P : Space) (L : List Nat) (D K : Nat) : prefer K (raise P L D K) :=
  fun _ _ a b => .inl ⟨a,b⟩

theorem askedA (X : Card P L K) (f : X.fst) (p : D<X.A%K) :
    requestedA D (raise P L D K) X.A X.B := by
  intro u v w
  have ne := mod_down v w p
  by_cases z : (X.B+1)%K=0
  · exact .inl ⟨ne,z⟩
  exact .inr ⟨ne,z,.inl ⟨X,f,v,w,rfl⟩⟩

theorem askedB (Y : Card P L K) (f : Y.snd) (p : D<Y.B%K) :
    requestedB D (raise P L D K) Y.A Y.B := by
  intro u v w
  have ne := mod_down v w p
  by_cases z : (Y.A+1)%K=0
  · exact .inl ⟨ne,z⟩
  exact .inr ⟨ne,z,.inr ⟨Y,f,v,w,rfl⟩⟩

theorem card_large (h : P.k=2) (pl : placed P L D H K)
    (X : Card P L K) : X.A+6*H < X.B ∧ X.B ≤ P.m := by
  have ⟨l,a,b,c⟩ := X.start
  have w := (pl X.src X.pre a).1
  have := (P.good X.src l).1 3 (by decide) (by omega)
  omega

theorem find_h (hp : H>0) (gap : a+3*H≤b) :
    ∃ s, H∣s ∧ a+H≤s ∧ s+H≤b := by
  have h := wall_prop hp (a+H)
  exact ⟨wall H (a+H),Nat.dvd_of_mod_eq_zero h.2.2,by omega,by omega⟩

theorem bridge_choice (h : P.k=2) (pm : Params D K H) (pl : placed P L D H K)
    (cl : clear P L K H)
    (X Y : Card P L K) (f : X.fst) (g : Y.snd)
    (u : X.A ≤ Y.A+D+1) (v : X.B ≤ Y.B+D+1)
    (one : Y.A≤X.A+D+1 ∨ Y.B≤X.B+D+1) : False := by
  obtain ⟨a,b⟩ := card_large h pl X
  obtain ⟨c,d⟩ := card_large h pl Y
  obtain ⟨e,i,j⟩ := pm
  obtain ⟨s,dv,k,l⟩ := find_h (a:=max X.A Y.A) (b:=min X.B Y.B) (by omega : 0<H) (by omega)
  exact cl X Y s dv (by omega) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ f g (by omega) (by omega)

theorem final_big (h : P.k=2) (pm : Params D K H) (pl : placed P L D H K)
    (cl : clear P L K H) (bd : ∀ u∈L, u<P.N) (t : finalPair P L (raise P L D K) w v) :
    P.mark v 1 + P.mark v 2 + D < P.mark w 2 + P.mark w 3 + 2 := by
  apply Nat.lt_of_not_le
  intro bad
  obtain ⟨pw,pv,st,fi,run⟩ := t.run
  have hi := bd v pv
  have lw := bd w pw
  have a := (P.good v hi).1 1 (by omega) (by omega)
  have ab := (P.good v hi).2 1 2 (by omega) (by omega) (by omega)
  have c := (P.good w lw).2 2 3 (by omega) (by omega) (by omega)
  have ok := (pl w pw st).2
  have k := pm.gap
  have ⟨sum,low,high,one,two⟩ := t.2.target c (by omega : 0<K) (priority P L D K) ok
  have l := low (by omega)
  have r := high (by omega)
  have u := wall_prop (by omega : 0<K) (P.mark w 2)
  have z := wall_prop (by omega : 0<K) (P.mark w 3)
  let X : Card P L K :=
    ⟨w,v,P.mark w 2,P.mark w 3,P.mark v 1,P.mark v 2,pw,pv,
     ⟨lw,st,rfl,rfl⟩,⟨hi,rfl,rfl,fi⟩,run,by omega⟩
  have d : X.fst → X.snd := by
    intro f
    have aux := one (by omega) (askedA X f ok.1)
    unfold Card.snd;dsimp [X];omega
  have e : X.snd → X.fst := by
    intro f
    have aux := two (by omega) (askedB X f ok.2.1)
    unfold Card.fst;dsimp [X];omega
  have w' : X.fst ∨ X.snd := by unfold Card.fst Card.snd;dsimp [X];omega
  have a' : X.fst := w'.elim id e
  exact bridge_choice h pm pl cl X X a' (d a') (by omega) (by omega) (.inl (by omega))

end
end PrefixETV.Terminal.Front

namespace PrefixETV.Terminal.Front
open Slice Turn
noncomputable section
open Classical
variable {P : Space} {s x y z w a b c d i j k m u v r p q D K H : Nat}
variable {L : List Nat} {G : Nat → Nat → Prop}

theorem beats_from (t : raise P L D K u v) : u%K≠0 := t.elim And.left And.left

theorem beats_order (h : P.k=2) (pm : Params D K H) (pl : placed P L D H K)
    (t : raise P L D K u v) (nv : v%K ≠ 0) :
    (u<v ∧ (∃ X : Card P L K, X.fst ∧ u≤X.A ∧ X.A≤u+D ∧ v=X.B+1)) ∨
    (v<u ∧ (∃ Y : Card P L K, Y.snd ∧ u≤Y.B ∧ Y.B≤u+D ∧ v=Y.A+1)) := by
  obtain ⟨a,b,c⟩ := pm
  rcases t with ⟨_,e⟩|⟨_,_,J|J⟩
  · exact (nv e).elim
  · obtain ⟨X,k,j,l,e⟩ := J
    have w := (card_large h pl X).1
    exact .inl ⟨by omega,X,k,j,l,e⟩
  · obtain ⟨Y,k,j,l,e⟩ := J
    have w := (card_large h pl Y).1
    exact .inr ⟨by omega,Y,k,j,l,e⟩

theorem conflict (h : P.k=2) (pm : Params D K H) (pl : placed P L D H K)
    (cl : clear P L K H)
    (low : raise P L D K a b) (high : raise P L D K c d)
    (n : b%K≠0) (n' : d%K≠0)
    (ab : a<b) (dc : d<c) (ad : a≤d) (bc : b≤c) (eq : a=d ∨ b=c) : False := by
  rcases beats_order h pm pl low n with ⟨_,X,f,k,l,m⟩|⟨_,_⟩
  · rcases beats_order h pm pl high n' with ⟨_,_⟩|⟨_,Y,g,k',l',m'⟩
    · omega
    exact bridge_choice h pm pl cl X Y f g (by omega) (by omega) (by omega)
  omega

theorem triangle_cases (q : a≠b) (r : b≠c) (t : c≠a) :
    (a<b ∧ b<c) ∨ (b<c ∧ c<a) ∨ (c<a ∧ a<b) ∨
    (a<c ∧ c<b) ∨ (b<a ∧ a<c) ∨ (c<b ∧ b<a) := by
  rcases Nat.lt_or_gt_of_ne q with l|l
  · by_cases x : b<c
    · exact .inl ⟨l,x⟩
    by_cases y : c<a
    · exact .inr (.inr (.inl ⟨y,l⟩))
    exact .inr (.inr (.inr (.inl ⟨by omega,by omega⟩)))
  by_cases x : c<b
  · exact .inr (.inr (.inr (.inr (.inr ⟨x,l⟩))))
  by_cases y : a<c
  · exact .inr (.inr (.inr (.inr (.inl ⟨l,y⟩))))
  exact .inr (.inl ⟨by omega,by omega⟩)

theorem secure (h : P.k=2) (pm : Params D K H) (pl : placed P L D H K)
    (cl : clear P L K H) : Safe (raise P L D K) := by
  have ii : ∀ a, ¬raise P L D K a a := by
    intro a t
    rcases beats_order h pm pl t (beats_from t) with ⟨lt,_⟩|⟨lt,_⟩ <;> omega
  refine ⟨ii,?_,?_⟩
  · intro a b f g
    rcases Nat.lt_trichotomy a b with l|e|l
    · exact conflict h pm pl cl f g (beats_from g) (beats_from f) l l (by omega) (by omega) (.inl rfl)
    · subst a;exact ii b f
    exact conflict h pm pl cl g f (beats_from f) (beats_from g) l l (by omega) (by omega) (.inl rfl)
  · intro a b c e f g
    have i := beats_from e
    have j := beats_from f
    have k := beats_from g
    have q : a≠b := by intro u;subst a;exact ii b e
    have r : b≠c := by intro u;subst b;exact ii c f
    have t : c≠a := by intro u;subst c;exact ii a g
    have m1 : a<b → b<c → False := fun l z =>
      conflict h pm pl cl e g j i l (by omega) (by omega) (by omega) (.inl rfl)
    have m2 : b<c → c<a → False := fun l z =>
      conflict h pm pl cl f e k j l (by omega) (by omega) (by omega) (.inl rfl)
    have m3 : c<a → a<b → False := fun l z =>
      conflict h pm pl cl g f i k l (by omega) (by omega) (by omega) (.inl rfl)
    have m4 : a<c → c<b → False := fun l z =>
      conflict h pm pl cl e f j k (by omega) z (Nat.le_of_lt l) (by omega) (.inr rfl)
    have m5 : b<a → a<c → False := fun l z =>
      conflict h pm pl cl f g k i (by omega) z (Nat.le_of_lt l) (by omega) (.inr rfl)
    have m6 : c<b → b<a → False := fun l z =>
      conflict h pm pl cl g e i j (by omega) z (Nat.le_of_lt l) (by omega) (.inr rfl)
    rcases triangle_cases q r t with e|e|e|e|e|e
    · exact m1 e.1 e.2
    · exact m2 e.1 e.2
    · exact m3 e.1 e.2
    · exact m4 e.1 e.2
    · exact m5 e.1 e.2
    exact m6 e.1 e.2

theorem long_drop (h : P.k=2) (pm : Params D K H) (pl : placed P L D H K)
    (cl : clear P L K H) (bd : ∀ u∈L,u<P.N) (lt : L.Pairwise (· < ·))
    (count : choose (P.m+1) 3 < L.length) :
    ∃ w∈L, ∃ v∈L, P.mark w 1=1 ∧ P.mark v 3=P.m ∧ Chain P L w v 3 (P.m-1) ∧
      P.mark v 1 + P.mark v 2 + D < P.mark w 2 + P.mark w 3 + 2 := by
  apply Classical.byContradiction;intro bad
  apply Nat.not_le.mpr count
  apply compress h (secure h pm pl cl) bd lt
  intro w v t
  obtain ⟨p,q,r,_,_,_,W⟩ := t.2.chain
  rw [t.1] at W
  exact bad ⟨w,p,v,q,r,t.1,W,final_big h pm pl cl bd t⟩

#print axioms long_drop
end
end PrefixETV.Terminal.Front

namespace PrefixETV.Terminal.Front
open Slice Turn
noncomputable section
open Classical
variable {P : Space} {s x y z w a b c d i j k m u v r p q D K H : Nat}
variable {L : List Nat} {G : Nat → Nat → Prop}

def takeNat (L : List Nat) (p : Nat → Prop) := L.filter (fun x => decide (p x))

theorem in_take {p : Nat → Prop} : v ∈ takeNat L p ↔ v ∈ L ∧ p v := by
  simp [takeNat]

theorem take_length (L : List Nat) (p : Nat → Prop) :
    (takeNat L p).length + (takeNat L (fun x => ¬p x)).length = L.length := by
  simpa [takeNat] using cut_len (fun x => decide (p x)) L

def Few (p : Nat → Prop) (n : Nat) :=
  ∀ L : List Nat, L.Pairwise (· < ·) → (∀ v∈L,p v) → L.length ≤ n

namespace Few
variable {f g : Nat → Prop} {n r : Nat}

theorem lift (a : Few f n) (sub : ∀ v,g v → f v) : Few g n :=
  fun L lt ok => a L lt (fun v t => sub _ (ok v t))

theorem plus (a : Few f n) (b : Few g r) : Few (fun v => f v ∨ g v) (n+r) := by
  intro L lt ok
  have l := a (takeNat L f) (lt.filter _) (fun _ t => (in_take.mp t).2)
  have t := b (takeNat L (fun v => ¬ f v)) (lt.filter _) (by
    intro v w
    obtain ⟨u,e⟩ := in_take.mp w
    exact (ok v u).resolve_left e)
  have := take_length L f;omega

theorem single (a : ∀ u v, f u → f v → u=v) : Few f 1 := by
  intro L lt p
  match L with
  | [] => simp
  | [_] => simp
  | x::y::L =>
    have e := a x y (p _ List.mem_cons_self) (p _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have := (List.pairwise_cons.mp lt).1 y List.mem_cons_self;omega

theorem many {q : Nat → Nat → Prop} (a : ∀ j, j<k → Few (q j) r) :
    Few (fun v => ∃ j,j<k ∧ q j v) (k*r) := by
  induction k with
  | zero =>
    intro L _ p
    match L with
    | [] => simp
    | x::L => obtain ⟨j,h,_⟩ := p x List.mem_cons_self;omega
  | succ k ih =>
    rw [Nat.succ_mul]
    apply ((ih (fun j hj => a j (by omega))).plus (a k (by omega))).lift
    rintro v ⟨j,h,e⟩
    by_cases u : j=k
    · subst j;exact .inr e
    exact .inl ⟨j,by omega,e⟩

theorem stripe (f : Nat → Prop) (label : Nat → Nat) (cap : ∀ v, f v → label v < k)
    (a : ∀ j, j<k → Few (fun v => f v ∧ label v=j) r) : Few f (k*r) :=
  (many (q:=fun j v => f v ∧ label v=j) a).lift (fun v p => ⟨_,cap v p,p,rfl⟩)

theorem box (f : Nat → Prop) (l o : Nat → Nat)
    (cap : ∀ v, f v → l v<k ∧ o v<r)
    (inj : ∀ u v, f u → f v → l u=l v → o u=o v → u=v) : Few f (k*r) := by
  apply stripe f l (fun v p => (cap v p).1)
  intro j _
  conv => rhs; rw [← Nat.mul_one r]
  apply stripe _ o (fun v p => (cap v p.1).2)
  intro i _
  exact single (fun u v p q => inj u v p.1.1 q.1.1 (p.1.2.trans q.1.2.symm) (p.2.trans q.2.symm))
end Few

def parts (m K : Nat) := (m-1)/K+1

theorem blocklt (h : a≤m) : (a-1)/K < parts m K :=
  Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))

theorem close_block (h : 0<K) (pa : 1≤a) (pb : 1≤b) (eq : (a-1)/K=(b-1)/K) : a < b+K := by
  have t := Nat.mod_add_div (a-1) K
  rw [eq] at t
  have := Nat.mod_add_div (b-1) K
  have := Nat.mod_lt (a-1) h
  omega

theorem by_mod (h : 0<K) (eq : a%K=b%K) (lt : a<b) : a+K≤b := by
  have u := Nat.mod_add_div a K
  have v := Nat.mod_add_div b K
  have t : a/K < b/K := by
    have := Nat.div_le_div_right (c:=K) (Nat.le_of_lt lt)
    by_cases w : a/K=b/K
    · rw [w] at u;omega
    omega
  have l := Nat.mul_le_mul_left K (show a/K+1≤b/K by omega)
  rw [Nat.mul_add,Nat.mul_one] at l
  have := Nat.mod_lt a h
  omega

theorem at_eq (h : P.k=2) (t : At P u x y z) (q : At P v x y z) : u=v :=
  Nat.le_antisymm (ordered h t q (by omega) (by omega) (by omega))
    (ordered h q t (by omega) (by omega) (by omega))

theorem at_bds (h : P.k=2) (t : At P u x y z) : 1≤x ∧ x≤y ∧ y≤z ∧ z≤P.m := by
  have g := P.good u t.1
  have a := g.1 1 (by decide) (by omega)
  have b := g.1 3 (by decide) (by omega)
  have c := g.2 1 2 (by decide) (by decide) (by omega)
  have d := g.2 2 3 (by decide) (by decide) (by omega)
  unfold At at t;omega

end
end PrefixETV.Terminal.Front

namespace PrefixETV.Terminal.Front
open Slice Turn
noncomputable section
open Classical
variable {P : Space} {s x y z w a b c d i j k m u v r p q D K H : Nat}
variable {L : List Nat} {G : Nat → Nat → Prop}

structure Field (m : Nat) where
  good : Nat → Prop
  x : Nat → Nat
  y : Nat → Nat
  bound : ∀ v, good v → 1 ≤ x v ∧ x v ≤ m ∧ 1 ≤ y v ∧ y v ≤ m
  inject : ∀ u v, good u → good v → x u=x v → y u=y v → u=v

def starts (P : Space) (h : P.k=2) : Field P.m where
  good v := v<P.N ∧ P.mark v 1=1
  x v := P.mark v 2
  y v := P.mark v 3
  bound v g := by
    have := at_bds h (show At P v 1 (P.mark v 2) (P.mark v 3) from ⟨g.1,g.2,rfl,rfl⟩)
    omega
  inject _ _ g l x y :=
    at_eq h ⟨g.1,g.2,x,y⟩ ⟨l.1,l.2,rfl,rfl⟩

def ends (P : Space) (h : P.k=2) : Field P.m where
  good v := v<P.N ∧ P.mark v 3=P.m
  x v := P.m+1-P.mark v 2
  y v := P.m+1-P.mark v 1
  bound v g := by
    have := at_bds h (show At P v (P.mark v 1) (P.mark v 2) P.m from ⟨g.1,rfl,rfl,g.2⟩)
    omega
  inject u v g l x y := by
    let a : At P u (P.mark u 1) (P.mark u 2) P.m := ⟨g.1,rfl,rfl,g.2⟩
    let b : At P v (P.mark v 1) (P.mark v 2) P.m := ⟨l.1,rfl,rfl,l.2⟩
    have := at_bds h a
    have := at_bds h b
    exact at_eq h a ⟨l.1,by omega,by omega,l.2⟩

namespace Field
variable (F : Field m)

def twin (K v : Nat) := ∃ w,F.good w ∧ F.y v=F.y w ∧ F.x v<F.x w ∧ F.x w≤F.x v+K

def ready (K v : Nat) := ∃ w,F.good w ∧ F.x v=F.x w ∧ F.y v+4*K+1≤F.y w ∧ F.twin K w

def miss (K v : Nat) := F.good v ∧ ¬ F.ready K v

theorem notwin (pk : 0<K) :
    Few (fun v => F.good v ∧ ¬ F.twin K v) (m*parts m K) := by
  apply Few.box _ (fun v => F.y v-1) (fun v => (F.x v-1)/K)
  · intro v p;have := F.bound v p.1;exact ⟨by omega,blocklt this.2.1⟩
  intro u v p q e eq
  have g := F.bound u p.1
  have l := F.bound v q.1
  have i := close_block pk g.1 l.1 eq
  have j := close_block pk l.1 g.1 eq.symm
  rcases Nat.lt_trichotomy (F.x u) (F.x v) with lt|t|lt
  · exact (p.2 ⟨v,q.1,by omega,lt,by omega⟩).elim
  · exact F.inject u v p.1 q.1 t (by omega)
  exact (q.2 ⟨u,p.1,by omega,lt,by omega⟩).elim

theorem notop (K : Nat) :
    Few (fun v => F.miss K v ∧ F.twin K v) (m*(4*K+1)) := by
  apply Few.box _ (fun v => F.x v-1) (fun v => F.y v%(4*K+1))
  · intro v p;have := F.bound v p.1.1;exact ⟨by omega,Nat.mod_lt _ (by omega)⟩
  intro u v p q e eq
  have g := F.bound u p.1.1
  have l := F.bound v q.1.1
  rcases Nat.lt_trichotomy (F.y u) (F.y v) with lt|t|lt
  · have := by_mod (by omega) eq lt
    exact (p.1.2 ⟨v,q.1.1,by omega,by omega,q.2⟩).elim
  · exact F.inject u v p.1.1 q.1.1 (by omega) t
  have := by_mod (by omega) eq.symm lt
  exact (q.1.2 ⟨u,p.1.1,by omega,by omega,p.2⟩).elim

theorem misses (pk : 0<K) :
    Few (F.miss K) (m*(parts m K+4*K+1)) := by
  rw [Nat.add_assoc,Nat.mul_add]
  apply ((F.notwin pk).plus (F.notop K)).lift
  intro v p
  by_cases t : F.twin K v
  · exact .inr ⟨p,t⟩
  exact .inl ⟨p.1,t⟩

def rev : Field m where
  good := F.good
  x := F.y
  y := F.x
  bound v p := by have := F.bound v p; omega
  inject u v p q e f := F.inject u v p q f e

theorem residue (pk : 0<K) (D : Nat) (g : Nat → Nat) :
    Few (fun v => F.good v ∧ (F.x v+g (F.y v))%K≤D)
        (m*((D+1)*parts m K)) := by
  apply Few.stripe _ (fun v => F.y v-1) (by intro v p;have := F.bound v p.1;dsimp;omega)
  intro i _
  apply Few.box _ (fun v => (F.x v+g (F.y v))%K) (fun v => (F.x v-1)/K)
  · intro v p;have := F.bound v p.1.1;exact ⟨Nat.lt_succ_of_le p.1.2,blocklt this.2.1⟩
  intro u v p q e eq
  have b := F.bound u p.1.1
  have c := F.bound v q.1.1
  have l := p.2
  have r := q.2
  have y : F.y u=F.y v := by omega
  rw [y] at e
  have i := close_block pk b.1 c.1 eq
  have j := close_block pk c.1 b.1 eq.symm
  apply F.inject u v p.1.1 q.1.1 _ y
  rcases Nat.lt_trichotomy (F.x u) (F.x v) with lt|t|lt
  · have := by_mod pk e (by omega);omega
  · exact t
  have := by_mod pk e.symm (by omega);omega

theorem noguard (pk : 0<K) (D : Nat) :
    Few (fun v => F.good v ∧ ¬guard D K (F.x v) (F.y v))
        (3*(m*((D+1)*parts m K))) := by
  have s := (F.residue pk D (fun _ => 0)).plus (F.rev.residue pk D (fun _ => 0))
  have w := s.plus (F.residue pk D (fun y => y+1))
  rw [show 3*(m*((D+1)*parts m K))=m*((D+1)*parts m K)+m*((D+1)*parts m K)+m*((D+1)*parts m K) by omega]
  apply w.lift
  intro v p
  simp only [rev,Nat.add_zero,←Nat.add_assoc]
  unfold guard at p
  by_cases a : D<F.x v%K
  · by_cases b : D<F.y v%K
    · exact .inr ⟨p.1,by omega⟩
    exact .inl (.inr ⟨p.1,by omega⟩)
  exact .inl (.inl ⟨p.1,by omega⟩)
end Field

end
end PrefixETV.Terminal.Front

namespace PrefixETV.Terminal.Front
open Slice Turn
noncomputable section
open Classical
variable {P : Space} {s x y z w a b c d i j k m u v r p q D K H : Nat}
variable {L : List Nat} {G : Nat → Nat → Prop}

def narrowStart (P : Space) (H v : Nat) :=
  v<P.N ∧ P.mark v 1=1 ∧ P.mark v 3≤P.mark v 2+6*H

theorem narrowFew (h : P.k=2) (H : Nat) :
    Few (narrowStart P H) (P.m*(6*H+1)) := by
  apply Few.box _ (fun v => P.mark v 2-1) (fun v => P.mark v 3-P.mark v 2)
  · intro v p
    obtain ⟨a,b,c⟩ := p
    have := at_bds h (show At P v 1 (P.mark v 2) (P.mark v 3) from ⟨a,b,rfl,rfl⟩)
    omega
  intro u v p q e eq
  let a : At P u 1 (P.mark u 2) (P.mark u 3) := ⟨p.1,p.2.1,rfl,rfl⟩
  let b : At P v 1 (P.mark v 2) (P.mark v 3) := ⟨q.1,q.2.1,rfl,rfl⟩
  have := at_bds h a
  have := at_bds h b
  exact at_eq h a ⟨q.1,q.2.1,by omega,by omega⟩

def takeOff (P : Space) (h : P.k=2) (D K H v : Nat) :=
  narrowStart P H v ∨
  ((starts P h).miss K v ∨ (ends P h).miss K v) ∨
  ((starts P h).good v ∧ ¬guard D K (P.mark v 2) (P.mark v 3))

def baseFee (m D K H : Nat) :=
    m*(6*H+1)+(m*(parts m K+4*K+1)+m*(parts m K+4*K+1)+3*(m*((D+1)*parts m K)))

theorem omission (h : P.k=2) (pk : 0<K) (D H : Nat) :
    Few (takeOff P h D K H) (baseFee P.m D K H) :=
  (narrowFew h H).plus ((((starts P h).misses pk).plus ((ends P h).misses pk)).plus
    ((starts P h).noguard pk D))

def vetted (P : Space) (h : P.k=2) (D K H : Nat) (L : List Nat) :=
  ∀ v∈L, ¬takeOff P h D K H v

theorem placed_of_vetted (h : P.k=2) (ok : vetted P h D K H L) (bd : ∀ v∈L,v<P.N) :
    placed P L D H K := by
  intro v e p
  constructor
  · exact Nat.lt_of_not_le (fun b => ok v e (.inl ⟨bd v e,p,b⟩))
  apply Classical.byContradiction
  exact fun b => ok v e (.inr (.inr ⟨⟨bd v e,p⟩,b⟩))

theorem open_head (h : P.k=2) (ok : vetted P h D K H L) (X : Card P L K) :
    ∃ u w y z, At P u 1 X.A z ∧ At P w 1 y z ∧ X.B+4*K+1≤z ∧ X.A<y ∧ y≤X.A+K := by
  have r : (starts P h).ready K X.src := by
    apply Classical.byContradiction
    exact fun e => ok X.src X.pre (.inr (.inl (.inl ⟨⟨X.start.1,X.start.2.1⟩,e⟩)))
  obtain ⟨u,⟨hu,pu⟩,e,j,w,⟨hw,pw⟩,f,a,b⟩ := r
  dsimp [starts] at e j f a b
  obtain ⟨_,_,c,d⟩ := X.start
  exact ⟨u,w,P.mark w 2,P.mark u 3,⟨hu,pu,by omega,rfl⟩,⟨hw,pw,rfl,f.symm⟩,
    by omega,by omega,by omega⟩

theorem open_tail (h : P.k=2) (ok : vetted P h D K H L) (X : Card P L K) :
    ∃ u w y z, At P u z X.b P.m ∧ At P w z y P.m ∧ z+4*K+1≤X.a ∧ y<X.b ∧ X.b≤y+K := by
  have r : (ends P h).ready K X.dst := by
    apply Classical.byContradiction
    exact fun e => ok X.dst X.post (.inr (.inl (.inr ⟨⟨X.finish.1,X.finish.2.2.2⟩,e⟩)))
  obtain ⟨u,⟨hu,pu⟩,e,j,w,⟨hw,pw⟩,f,a,b⟩ := r
  dsimp [ends] at e j f a b
  have := at_bds h X.finish
  have := at_bds h (show At P u (P.mark u 1) (P.mark u 2) P.m from ⟨hu,rfl,rfl,pu⟩)
  have := at_bds h (show At P w (P.mark w 1) (P.mark w 2) P.m from ⟨hw,rfl,rfl,pw⟩)
  obtain ⟨_,c,d,_⟩ := X.finish
  exact ⟨u,w,P.mark w 2,P.mark u 1,⟨hu,rfl,by omega,pu⟩,⟨hw,by omega,rfl,pw⟩,
    by omega,by omega,by omega⟩

theorem full_span (h : P.k=2) (pm : Params D K H) (ok : vetted P h D K H L) (X : Card P L K)
    (inb : X.inCut H s) : ∃ x : Span P s,
      x.r.A=X.A ∧ x.f.b=X.b ∧ x.L=X.B ∧ x.a=X.a ∧
      X.B+4*K+1≤x.r.L ∧ x.f.a+4*K+1≤X.a := by
  obtain ⟨u,w,y,z,r,rr,i,j,k⟩ := open_head h ok X
  obtain ⟨v,t,l,o,f,ff,a,b,c⟩ := open_tail h ok X
  have := at_bds h r
  have := at_bds h f
  have := X.near
  obtain ⟨_,_,_⟩ := pm
  obtain ⟨_,_⟩ := inb
  let R : Rgate P s := ⟨u,w,X.A,z,y,j,by omega,by omega,by omega,r,rr⟩
  let F : Fgate P s := ⟨v,t,o,X.b,l,b,by omega,by omega,by omega,f,ff⟩
  let p : Span P s := ⟨X.src,X.dst,R,F,X.B,X.a,by dsimp [R];omega,by dsimp [F];omega,
    by omega,by omega,X.start,X.finish,X.long⟩
  exact ⟨p,rfl,rfl,rfl,rfl,i,a⟩

theorem cant (h : P.k=2) (be : Between P.N P.up) (pm : Params D K H)
    (ok : vetted P h D K H L) (X Y : Card P L K) (px : X.inCut H s) (py : Y.inCut H s)
    (f : X.fst) (g : Y.snd) (a : X.A≤Y.A) (b : X.B+4*K≤Y.B) : False := by
  obtain ⟨x,c,d,e,i,j,l⟩ := full_span h pm ok X px
  obtain ⟨y,o,p,q,r,t,u⟩ := full_span h pm ok Y py
  unfold Card.fst at f
  unfold Card.snd at g
  have := X.near
  have := Y.near
  exact two_cups h be x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end
end PrefixETV.Terminal.Front

namespace PrefixETV.Terminal.Front
open Slice Turn
noncomputable section
open Classical
variable {P : Space} {s x y z w a b c d i j k m u v r p q D K H : Nat}
variable {L : List Nat} {G : Nat → Nat → Prop}

def flag (H s : Nat) (X : Card P L K) :=
    X.inCut H s ∧ X.fst ∧ ∃ Y : Card P L K, Y.inCut H s ∧ Y.snd ∧ X.A≤Y.A+2*K ∧ X.B≤Y.B+2*K

def flagged (P : Space) (L : List Nat) (K H s v : Nat) :=
    ∃ X : Card P L K, flag H s X ∧ X.src=v

theorem avoid (h : P.k=2) (be : Between P.N P.up) (pm : Params D K H)
    (ok : vetted P h D K H L) (X W : Card P L K) (px : flag H s X) (pw : flag H s W)
    (a : X.A+2*K≤W.A) (b : X.B+6*K≤W.B) : False := by
  obtain ⟨Y,py,g,c,d⟩ := pw.2.2
  exact cant h be pm ok X Y px.1 py px.2.1 g (by omega) (by omega)

def line (P : Space) (v : Nat) := 3*P.mark v 2+P.m-P.mark v 3-1

theorem flag_code (h : P.k=2) (be : Between P.N P.up) (pm : Params D K H)
    (ok : vetted P h D K H L) (s : Nat) :
    Few (flagged P L K H s) ((2*K)*(4*P.m)) := by
  have k := pm.gap
  apply Few.box _ (fun v => P.mark v 2%(2*K)) (line P)
  · rintro _ ⟨X,_,rfl⟩
    have := at_bds h X.start
    obtain ⟨_,_,_,_⟩ := X.start
    exact ⟨Nat.mod_lt _ (by omega),by unfold line;omega⟩
  rintro _ _ ⟨X,x,rfl⟩ ⟨W,w,rfl⟩ e f
  have := at_bds h X.start
  have := at_bds h W.start
  obtain ⟨_,_,u,v⟩ := X.start
  obtain ⟨i,t,o,p⟩ := W.start
  unfold line at f
  rw [u,o] at e
  rcases Nat.lt_trichotomy X.A W.A with lt|eq|lt
  · have := by_mod (by omega) e lt
    exact avoid h be pm ok X W x w this (by omega) |>.elim
  · exact at_eq h X.start ⟨i,t,by omega,by omega⟩
  have := by_mod (by omega) e.symm lt
  exact avoid h be pm ok W X w x this (by omega) |>.elim

def faded (P : Space) (L : List Nat) (K H v : Nat) :=
  ∃ j,j<P.m/H ∧ flagged P L K H (H*(j+1)) v

theorem fades (h : P.k=2) (be : Between P.N P.up) (pm : Params D K H)
    (ok : vetted P h D K H L) :
    Few (faded P L K H) (P.m/H*((2*K)*(4*P.m))) :=
  Few.many (q:=fun j v => flagged P L K H (H*(j+1)) v)
    (fun _ _ => flag_code h be pm ok _)

def Card.back {B : List Nat} (X : Card P B K) (sub : ∀ v∈B, v∈L) : Card P L K :=
  ⟨X.src,X.dst,X.A,X.B,X.a,X.b,sub _ X.pre,sub _ X.post,X.start,X.finish,X.long,X.near⟩

theorem cleaned {B : List Nat} (pm : Params D K H)
    (ok : ∀ v∈B,v∈L ∧ ¬faded P L K H v) : clear P B K H := by
  intro X Y s dv sm px py f g u v
  have a : ∀ v∈B, v∈L := fun v l => (ok v l).1
  have sx := px.1
  have := pm.gap
  have := pm.wide
  have p : 0<H := by omega
  have l : 1 ≤ s/H := (Nat.le_div_iff_mul_le p).mpr (by omega)
  have b := Nat.div_le_div_right (c:=H) sm
  apply (ok X.src X.pre).2
  refine ⟨s/H-1,by omega,?_⟩
  rw [show s/H-1+1=s/H by omega,Nat.mul_div_cancel' dv]
  exact ⟨X.back a,⟨px,f,Y.back a,py,g,u,v⟩,rfl⟩

def fee (m D K H : Nat) :=
  baseFee m D K H + m/H*((2*K)*(4*m))

theorem get_long (h : P.k=2) (be : Between P.N P.up) (pm : Params D K H)
    (bd : ∀ v∈L,v<P.N) (lt : L.Pairwise (· < ·))
    (count : choose (P.m+1) 3 + fee P.m D K H < L.length) :
    ∃ w∈L, ∃ v∈L, P.mark w 1=1 ∧ P.mark v 3=P.m ∧ Chain P L w v 3 (P.m-1) ∧
      P.mark v 1 + P.mark v 2 + D < P.mark w 2 + P.mark w 3 + 2 := by
  let B := takeNat L (fun v => ¬takeOff P h D K H v)
  let Q := takeNat B (fun v => ¬faded P B K H v)
  have e : ∀ v∈B, v∈L ∧ ¬takeOff P h D K H v := fun _ t => in_take.mp t
  have f : ∀ v∈Q, v∈B ∧ ¬faded P B K H v := fun _ t => in_take.mp t
  have g : ∀ v∈Q,v∈L := fun v t => (e v (f v t).1).1
  have m : vetted P h D K H B := fun v t => (e v t).2
  have t : B.Pairwise (· < ·) := lt.filter _
  have eq : (takeNat L (takeOff P h D K H)).length + B.length = L.length := take_length _ _
  have eq' : (takeNat B (faded P B K H)).length + Q.length = B.length := take_length _ _
  have := pm.gap
  have a := omission h (by omega : 0<K) D H (takeNat L (takeOff P h D K H)) (lt.filter _) (fun _ l => (in_take.mp l).2)
  have b := fades h be pm m (takeNat B (faded P B K H)) (t.filter _) (fun _ l => (in_take.mp l).2)
  have z : choose (P.m+1) 3 < Q.length := by unfold fee at count;omega
  have c := cleaned pm f
  have d := placed_of_vetted h (L:=Q) (D:=D) (K:=K) (H:=H) (fun v r => m v (f v r).1)
    (fun v r => bd v (g v r))
  obtain ⟨w,x,v,y,st,fi,⟨T,j,l,n,i,o,p⟩,out⟩ := long_drop h pm d c (fun v r => bd v (g v r)) (t.filter _) z
  exact ⟨w,g w x,v,g v y,st,fi,⟨T,j,l,fun r t=>g _ (n r t),i,o,p⟩,out⟩

end
end PrefixETV.Terminal.Front

namespace PrefixETV.Terminal.Front
open Slice Turn
noncomputable section
open Classical
variable {P : Space} {s x y z w a b c d i j k m u v r p q D K H : Nat}
variable {L : List Nat} {G : Nat → Nat → Prop}

namespace Match
abbrev Pred := Nat → Prop
abbrev Edge := Nat × Nat
def mass (N : Nat) (p : Pred) := (takeNat (List.range N) p).length

def cor (a b : Pred) : Pred := fun x => a x ∨ b x
def cand (a b : Pred) : Pred := fun x => a x ∧ b x
def pt (x : Nat) : Pred := (· = x)

theorem accounting (N : Nat) (a b : Pred) :
    mass N (cor a b) + mass N (cand a b) = mass N a + mass N b := by
  unfold mass takeNat
  generalize List.range N = M
  induction M with
  | nil => rfl
  | cons t ts ih =>
    by_cases p : a t <;> by_cases q : b t <;>
      simp only [List.filter_cons,show cor a b t ↔ a t ∨ b t from Iff.rfl,
        show cand a b t ↔ a t ∧ b t from Iff.rfl, p,q] <;>
      simp at * <;> omega

theorem cost_pt (N v : Nat) : mass N (pt v) ≤ 1 := by
  have a : Few (pt v) 1 := Few.single fun _ _ p q => Eq.trans p (Eq.symm q)
  exact a _ (List.pairwise_lt_range.filter _) (fun _ l => (in_take.mp l).2)

theorem cost_or (N : Nat) (a b : Pred) : mass N (cor a b) ≤ mass N a + mass N b := by
  have := accounting N a b;omega

def min_cover (N t : Nat) (G : Nat → Nat → Prop) :=
    ∀ A B : Pred, (∀ u v,G u v → A u ∨ B v) → t≤mass N A+mass N B

def critical (N t : Nat) (G : Nat → Nat → Prop) :=
    ∀ x y,G x y → ∃ A B : Pred, mass N A+mass N B < t ∧
      (∀ u v,G u v → (u=x ∧ v=y) ∨ A u ∨ B v)

theorem unique_neighbor {N t : Nat} (h : min_cover N t G) (cr : critical N t G)
    (p : G x y) (q : G x z) : y=z := by
  apply Classical.byContradiction;intro ne
  obtain ⟨A,B,ab,c⟩ := cr x y p
  obtain ⟨C,D,cd,d⟩ := cr x z q
  have a : ¬A x := fun w => Nat.not_le.mpr ab (h A B (fun u v g => by
    rcases c u v g with ⟨rfl,_⟩|r
    · exact .inl w
    exact r))
  have b : ¬C x := fun w => Nat.not_le.mpr cd (h C D (fun u v g => by
    rcases d u v g with ⟨rfl,_⟩|r
    · exact .inl w
    exact r))
  have e := h (cand A C) (cor B D) (by
    intro u v g
    have := c u v g
    have := d u v g
    unfold cand cor;grind)
  have f := h (cor (cor A C) (pt x)) (cand B D) (by
    intro u v g
    have := c u v g
    have := d u v g
    unfold cand cor pt;grind)
  have := accounting N A C
  have := accounting N B D
  have := cost_or N (cor A C) (pt x)
  have := cost_pt N x
  omega

theorem unique_source {N t : Nat} (h : min_cover N t G) (cr : critical N t G)
    (p : G x y) (q : G z y) : x=z := by
  have u : min_cover N t (fun p q => G q p) := by
    intro A B c
    have := h B A (fun u v r => (c v u r).symm);omega
  have v : critical N t (fun p q => G q p) := by
    intro x y g
    obtain ⟨A,B,l,e⟩ := cr y x g
    refine ⟨B,A,by omega,?_⟩
    intro p q m
    rcases e q p m with r|r
    · exact .inl r.symm
    exact .inr r.symm
  exact unique_neighbor u v p q
end Match

end
end PrefixETV.Terminal.Front

namespace PrefixETV.Terminal.Front
open Slice Turn
noncomputable section
open Classical
variable {P : Space} {s x y z w a b c d i j k m u v r p q D K H : Nat}
variable {L : List Nat} {G : Nat → Nat → Prop}

namespace Match

def Matching (G : Nat → Nat → Prop) (t : Nat) :=
  ∃ M : List Edge, t≤M.length ∧
      M.Pairwise (fun e f => e.1≠f.1 ∧ e.2≠f.2) ∧ ∀ e∈M, G e.1 e.2

variable {N t n : Nat}

theorem Matching.lift {F : Nat → Nat → Prop} (a : Matching F t) (b : ∀ x y, F x y → G x y) :
    Matching G t := by
  obtain ⟨M,j,p,q⟩ := a
  exact ⟨M,j,p,fun e r => b _ _ (q e r)⟩

theorem match_crit (h : min_cover N t G) (cr : critical N t G) : Matching G t := by
  let A := fun x => ∃ y,G x y
  have len := h A (fun _ => False) (fun u v r => .inl ⟨v,r⟩)
  have zero : mass N (fun _ => False) = 0 := by simp [mass,takeNat]
  let S := takeNat (List.range N) A
  have yes : ∀ x∈S, A x := fun _ l => (in_take.mp l).2
  let T := fun x => if h' : A x then Classical.choose h' else 0
  have pos : ∀ x∈S, G x (T x) := by
    intro x r
    have a := yes x r
    dsimp [T];rw [dif_pos a]
    exact Classical.choose_spec a
  refine ⟨S.map (fun x => (x,T x)),?_,?_,?_⟩
  · rw [List.length_map];change t≤mass N A;omega
  · apply List.pairwise_map.mpr
    have p : S.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    apply List.Pairwise.imp_of_mem _ p
    intro x y a b lt
    refine ⟨Nat.ne_of_lt lt,?_⟩
    intro eq
    have q : G x (T x) := pos x a
    rw [show T x=T y from eq] at q
    exact Nat.ne_of_lt lt (unique_source h cr q (pos y b))
  intro e f
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp f
  exact pos x m

def edgeOf (E : List Edge) (x y : Nat) := (x,y)∈E

theorem min_graph (n : Nat) (E : List Edge) (sz : E.length ≤ n)
    (h : min_cover N t (edgeOf E)) : Matching (edgeOf E) t := by
  induction n generalizing E with
  | zero =>
    apply match_crit h
    intro x y r
    rw [show E=[] from List.eq_nil_of_length_eq_zero (by omega)] at r
    exact (List.not_mem_nil r).elim
  | succ n ih =>
    by_cases c : critical N t (edgeOf E)
    · exact match_crit h c
    apply Classical.byContradiction;intro no
    apply c
    intro x y e
    let F := E.filter (fun p => decide (p≠(x,y)))
    have l : F.length < E.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨(x,y),e,by simp⟩
    have q : ¬min_cover N t (edgeOf F) := by
      intro b
      exact no ((ih F (by omega) b).lift (fun _ _ r => (List.mem_filter.mp r).1))
    apply Classical.byContradiction;intro bad
    apply q
    intro A B cv
    apply Nat.le_of_not_lt;intro z
    apply bad
    refine ⟨A,B,z,?_⟩
    intro u v r
    by_cases w : u=x ∧ v=y
    · exact .inl w
    exact .inr (cv u v (List.mem_filter.mpr ⟨r,decide_eq_true (show (u,v)≠(x,y) by intro t;exact w (Prod.mk.inj t))⟩))

theorem konig (h : min_cover N t G) (bd : ∀ x y,G x y → x<N ∧ y<N) :
    Matching G t := by
  let V := List.range N
  let E := (V.flatMap (fun x => V.map (fun y => (x,y)))).filter (fun e => decide (G e.1 e.2))
  have b : ∀ x y,edgeOf E x y ↔ G x y := by
    intro x y
    constructor
    · intro r;exact of_decide_eq_true (List.mem_filter.mp r).2
    intro r
    have a := bd x y r
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨x,List.mem_range.mpr a.1,
      List.mem_map.mpr ⟨y,List.mem_range.mpr a.2,rfl⟩⟩,decide_eq_true r⟩
  have k : min_cover N t (edgeOf E) :=
    fun A B p => h A B (fun u v g => p _ _ ((b u v).mpr g))
  exact (min_graph E.length E (Nat.le_refl _) k).lift fun x y => (b x y).mp

#print axioms konig
end Match

end
end PrefixETV.Terminal.Front

namespace PrefixETV.Terminal.Front
open Slice Turn
noncomputable section
open Classical
variable {P : Space} {s x y z w a b c d i j k m u v r p q D K H : Nat}
variable {L : List Nat} {G : Nat → Nat → Prop}

open Match

def deep (z : Sign) (N m D : Nat) (mk : Nat → Row) (T : Row) :=
    (∀ i, i<m → T i<N) ∧ (∀ i,i+1<m → T i<T (i+1)) ∧
    (∀ i,i+2<m → z (T i) (T (i+1)) (T (i+2)) = true) ∧
    mk (T 0) 1=1 ∧ mk (T (m-1)) 3=m ∧
    mk (T (m-1)) 1+mk (T (m-1)) 2+D < mk (T 0) 2+mk (T 0) 3+2

def mate (z : Sign) (N m D : Nat) (mk : Nat → Row) (w v : Nat) :=
    ∃ T, deep z N m D mk T ∧ T 0=w ∧ T (m-1)=v

def atSlot (z : Sign) (N m D : Nat) (mk : Nat → Row) (r v : Nat) :=
    ∃ T, deep z N m D mk T ∧ T r=v

def rise (P : Space) (z : Sign) :=
  ∀ ⦃x y b⦄, x<y → y<b → b<P.N → P.hue x y≤P.hue y b → z x y b=true

def need (N m D K H : Nat) := N-(choose (m+1) 3 + fee m D K H)

theorem avoid_small {z : Sign} (h : P.k=2) (be : Between P.N P.up)
    (r : rise P z) (pm : Params D K H)
    (A : Pred) (small : mass P.N A < need P.N P.m D K H) :
    ∃ T, deep z P.N P.m D P.mark T ∧ ∀ i,i<P.m → ¬A (T i) := by
  let Q := takeNat (List.range P.N) (fun v => ¬A v)
  have b : ∀ v∈Q,v<P.N ∧ ¬A v := by
    intro v l
    have t := in_take.mp l
    exact ⟨List.mem_range.mp t.1,t.2⟩
  have l : mass P.N A + Q.length=P.N := by
    change (takeNat _ _).length + (takeNat _ _).length = _
    rw [take_length,List.length_range]
  have v : choose (P.m+1) 3 + fee P.m D K H < Q.length := by unfold need at small;omega
  obtain ⟨w,_,u,_,a,c,⟨T,j,k,d,e,f,_⟩,t⟩ :=
    get_long h be pm (fun _ q => (b _ q).1) (List.pairwise_lt_range.filter _) v
  have bd : ∀ i, i<P.m → T i<P.N := fun i l => (b _ (d i (by omega))).1
  refine ⟨T,⟨bd,fun i lt => e i (by omega),?_,by rw [j,a],by rw [k,c],by rw [j,k];exact t⟩,
    fun i lt => (b _ (d i (by omega))).2⟩
  intro i lt
  exact r (e i (by omega)) (e (i+1) (by omega)) (bd (i+2) lt) (f i (by omega))

theorem many_deep {z : Sign} (h : P.k=2) (be : Between P.N P.up)
    (r : rise P z) (pm : Params D K H) :
    Matching (mate z P.N P.m D P.mark) (need P.N P.m D K H) ∧
    ∀ i,i<P.m → need P.N P.m D K H ≤ mass P.N (atSlot z P.N P.m D P.mark i) := by
  have m := P.size
  constructor
  · apply konig (N:=P.N)
    · intro A B c
      apply Nat.le_of_not_lt;intro lt
      obtain ⟨T,g,no⟩ := avoid_small h be r pm (cor A B) (Nat.lt_of_le_of_lt (cost_or P.N A B) lt)
      rcases c _ _ ⟨T,g,rfl,rfl⟩ with a|b
      · exact no 0 (by omega) (.inl a)
      exact no (P.m-1) (by omega) (.inr b)
    rintro _ _ ⟨T,g,rfl,rfl⟩
    exact ⟨g.1 _ (by omega),g.1 _ (by omega)⟩
  intro i lt
  apply Nat.le_of_not_lt;intro l
  obtain ⟨T,g,no⟩ := avoid_small h be r pm _ l
  exact no i lt ⟨T,g,rfl⟩

def marks (z : Sign) (m : Nat) := label (rev 3 (rank (flip z) 3)) (rank z (m-1)) m

theorem sign_drop {N : Nat} {z : Sign} (h : Four z N) (sm : 3≤m)
    (cup : Short z 0 N (m-1)) (cap : Short (flip z) 0 N 3)
    (ap : Separate z N (m-1) 3) (pm : Params D K H) :
    Matching (mate z N m D (marks z m)) (need N m D K H) ∧
    ∀ i,i<m → need N m D K H ≤ mass N (atSlot z N m D (marks z m) i) := by
  apply many_deep (P:=input h sm cup cap ap) rfl _ _ pm
  · exact between_rank h (by change 1 ≤ m-1;omega)
  exact fun x y b a c d e => step_rev
      (range_rank (by decide : 1≤3)) (growth_rank (four_flip h) (by decide) cap) a c d e

#print axioms sign_drop

end
end PrefixETV.Terminal.Front

/-! A single trimming of both endpoint classes gives the improvement Cut.sign_drop. -/

namespace PrefixETV.Terminal.Front
open Slice Turn
noncomputable section
open Classical
variable {P : Space} {s x y z w a b c d i j k m u v r p q D K H : Nat}
variable {L : List Nat} {G : Nat → Nat → Prop}


namespace Cut
def left (X : Card P L K) :=
  X.fst ∧ ∃ Y : Card P L K, Y.snd ∧ Y.A ≤ X.A ∧ X.A ≤ Y.A+2*K ∧ X.B ≤ Y.B+2*K
def right (Y : Card P L K) :=
  Y.snd ∧ ∃ X : Card P L K, X.fst ∧ X.A ≤ Y.A ∧ X.B ≤ Y.B+2*K ∧ Y.B ≤ X.B+4*K

theorem wide (h : P.k=2) (ok : vetted P h D K H L) (X : Card P L K) :
    X.A+6*H < X.B := by
  obtain ⟨l,a,b,c⟩ := X.start
  have t := ok X.src X.pre
  apply Nat.lt_of_not_le
  intro e
  exact t (.inl ⟨l,a,by omega⟩)

theorem corner (h : P.k=2) (be : Between P.N P.up) (pm : Params D K H)
    (ok : vetted P h D K H L) (X W : Card P L K) (f : left X) (g : left W)
    (a : X.A+2*K ≤ W.A) (b : X.B+6*K ≤ W.B) (side : W.A + 2*H ≤ X.B) : False := by
  obtain ⟨Y,r,p,q,t⟩ := g.2
  have := pm.wide
  exact cant (s:=W.A+H) h be pm ok X Y ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ f.1 r
    (by omega) (by omega)

theorem vertical (h : P.k=2) (be : Between P.N P.up) (pm : Params D K H)
    (ok : vetted P h D K H L) (Y W : Card P L K) (f : right Y) (g : right W)
    (a : Y.A=W.A) (b : Y.B+6*K ≤ W.B) : False := by
  obtain ⟨X,r,p,q,t⟩ := f.2
  have := pm.wide
  have := wide h ok Y
  exact cant (s:=W.A+H) h be pm ok X W ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ r g.1
    (by omega) (by omega)

def heads (f : Card P L K → Prop) (v : Nat) := ∃ X, f X ∧ X.src=v

def low (X : Card P L K) :=
    left X ∧ ¬∃ V : Card P L K, left V ∧ V.B=X.B ∧ V.A+2*K≤X.A

def high (X : Card P L K) :=
    left X ∧ ¬∃ V : Card P L K, left V ∧ V.A=X.A ∧ X.B+6*K≤V.B

theorem border (h : P.k=2) (be : Between P.N P.up) (pm : Params D K H)
    (ok : vetted P h D K H L) (W : Card P L K) (l : left W) : low W ∨ high W := by
  by_cases t : ∃ V : Card P L K, left V ∧ V.B=W.B ∧ V.A+2*K≤W.A
  · refine .inr ⟨l,?_⟩
    obtain ⟨X,f,u,a⟩ := t
    rintro ⟨Y,g,v,b⟩
    have := wide h ok W
    exact corner h be pm ok X Y f g (by omega) (by omega) (by omega)
  exact .inl ⟨l,t⟩

end Cut
end
end PrefixETV.Terminal.Front

namespace PrefixETV.Terminal.Front
open Slice Turn
noncomputable section
open Classical
variable {P : Space} {s x y z w a b c d i j k m u v r p q D K H : Nat}
variable {L : List Nat} {G : Nat → Nat → Prop}


namespace Cut
theorem columns (h : P.k=2) (pk : 0<K) : Few (heads (P:=P) (L:=L) (K:=K) low) (P.m*(2*K)) := by
  apply Few.box _ (fun v => P.mark v 3-1) (fun v => P.mark v 2%(2*K))
  · rintro _ ⟨X,_,rfl⟩
    have := at_bds h X.start
    obtain ⟨_,_,_,_⟩ := X.start
    exact ⟨by omega,Nat.mod_lt _ (by omega)⟩
  rintro _ _ ⟨X,x,rfl⟩ ⟨W,w,rfl⟩ e f
  have := at_bds h X.start
  have := at_bds h W.start
  obtain ⟨_,_,u,v⟩ := X.start
  obtain ⟨i,t,o,p⟩ := W.start
  rw [u,o] at f
  rcases Nat.lt_trichotomy X.A W.A with lt|eq|lt
  · exact (w.2 ⟨X,x.1,by omega,by_mod (by omega) f lt⟩).elim
  · exact at_eq h X.start ⟨i,t,by omega,by omega⟩
  exact (x.2 ⟨W,w.1,by omega,by_mod (by omega) f.symm lt⟩).elim

theorem rows (h : P.k=2) (pk : 0<K) (q : Card P L K → Prop)
    (stop : ∀ X W, q X → q W → X.A=W.A → X.B+6*K≤W.B → False) :
    Few (heads q) (P.m*(6*K)) := by
  apply Few.box _ (fun v => P.mark v 2-1) (fun v => P.mark v 3%(6*K))
  · rintro _ ⟨X,_,rfl⟩
    have := at_bds h X.start
    obtain ⟨_,_,_,_⟩ := X.start
    exact ⟨by omega,Nat.mod_lt _ (by omega)⟩
  rintro _ _ ⟨X,x,rfl⟩ ⟨W,w,rfl⟩ e f
  have := at_bds h X.start
  have := at_bds h W.start
  obtain ⟨_,_,u,v⟩ := X.start
  obtain ⟨i,t,o,p⟩ := W.start
  rw [v,p] at f
  rcases Nat.lt_trichotomy X.B W.B with lt|eq|lt
  · exact (stop X W x w (by omega) (by_mod (by omega) f lt)).elim
  · exact at_eq h X.start ⟨i,t,by omega,by omega⟩
  exact (stop W X w x (by omega) (by_mod (by omega) f.symm lt)).elim

def erased (P : Space) (L : List Nat) (K v : Nat) :=
  heads (P:=P) (L:=L) (K:=K) left v ∨ heads (P:=P) (L:=L) (K:=K) right v

def cost (m K : Nat) := m*(2*K)+m*(6*K)+m*(6*K)

theorem expense (h : P.k=2) (be : Between P.N P.up) (pm : Params D K H)
    (ok : vetted P h D K H L) : Few (erased P L K) (cost P.m K) := by
  have pos : 0<K := by have := pm.gap; omega
  have a := columns (L:=L) h pos
  have b := rows (L:=L) h pos high (fun X W x w e f => x.2 ⟨W,w.1,e.symm,f⟩)
  have c := rows h pos right (vertical h be pm ok)
  apply ((a.plus b).plus c).lift
  rintro v (⟨X,t,rfl⟩|u)
  · rcases border h be pm ok X t with l|r
    · exact .inl (.inl ⟨X,l,rfl⟩)
    exact .inl (.inr ⟨X,r,rfl⟩)
  exact .inr u

theorem cleaned {B : List Nat} (h : P.k=2) (be : Between P.N P.up) (pm : Params D K H)
    (ok : vetted P h D K H L)
    (sub : ∀ v∈B,v∈L ∧ ¬erased P L K v) : clear P B K H := by
  intro X Y s _ _ px py f g u v
  have a : ∀ v∈B,v∈L := fun v l => (sub v l).1
  by_cases p : Y.A ≤ X.A
  · exact (sub _ X.pre).2 (.inl ⟨X.back a,⟨f,Y.back a,g,p,u,v⟩,rfl⟩)
  by_cases q : Y.B ≤ X.B+4*K
  · exact (sub _ Y.pre).2 (.inr ⟨Y.back a,⟨g,X.back a,f,by change X.A ≤ Y.A;omega,v,q⟩,rfl⟩)
  exact cant (s:=s) h be pm ok (X.back a) (Y.back a) px py f g
    (by change X.A ≤ Y.A;omega) (by change X.B+4*K ≤ Y.B;omega)

#print axioms expense
end Cut
end
end PrefixETV.Terminal.Front

namespace PrefixETV.Terminal.Front
open Slice Turn
noncomputable section
open Classical
variable {P : Space} {s x y z w a b c d i j k m u v r p q D K H : Nat}
variable {L : List Nat} {G : Nat → Nat → Prop}

namespace Cut
open Match
def fee (m D K H : Nat) :=
  baseFee m D K H + cost m K

theorem get_long (h : P.k=2) (be : Between P.N P.up) (pm : Params D K H)
    (bd : ∀ v∈L,v<P.N) (lt : L.Pairwise (· < ·))
    (count : choose (P.m+1) 3 + fee P.m D K H < L.length) :
    ∃ w∈L, ∃ v∈L, P.mark w 1=1 ∧ P.mark v 3=P.m ∧ Chain P L w v 3 (P.m-1) ∧
      P.mark v 1 + P.mark v 2 + D < P.mark w 2 + P.mark w 3 + 2 := by
  let B := takeNat L (fun v => ¬takeOff P h D K H v)
  let Q := takeNat B (fun v => ¬erased P B K v)
  have e : ∀ v∈B, v∈L ∧ ¬takeOff P h D K H v := fun _ t => in_take.mp t
  have f : ∀ v∈Q, v∈B ∧ ¬erased P B K v := fun _ t => in_take.mp t
  have g : ∀ v∈Q,v∈L := fun v t => (e v (f v t).1).1
  have m : vetted P h D K H B := fun v t => (e v t).2
  have t : B.Pairwise (· < ·) := lt.filter _
  have eq : (takeNat L (takeOff P h D K H)).length + B.length = L.length := take_length _ _
  have eq' : (takeNat B (erased P B K)).length + Q.length = B.length := take_length _ _
  have := pm.gap
  have a := omission h (by omega : 0<K) D H (takeNat L (takeOff P h D K H)) (lt.filter _) (fun _ l => (in_take.mp l).2)
  have b := expense h be pm m (takeNat B (erased P B K)) (t.filter _) (fun _ l => (in_take.mp l).2)
  have z : choose (P.m+1) 3 < Q.length := by unfold fee at count;omega
  have c := cleaned h be pm m f
  have d := placed_of_vetted h (L:=Q) (D:=D) (K:=K) (H:=H) (fun v r => m v (f v r).1)
    (fun v r => bd v (g v r))
  obtain ⟨w,x,v,y,st,fi,⟨T,j,l,n,i,o,p⟩,out⟩ := long_drop h pm d c (fun v r => bd v (g v r)) (t.filter _) z
  exact ⟨w,g w x,v,g v y,st,fi,⟨T,j,l,fun r t=>g _ (n r t),i,o,p⟩,out⟩

def need (N m D K H : Nat) := N-(choose (m+1) 3 + fee m D K H)

theorem avoid_small {z : Sign} (h : P.k=2) (be : Between P.N P.up)
    (r : rise P z) (pm : Params D K H)
    (A : Pred) (small : mass P.N A < need P.N P.m D K H) :
    ∃ T, deep z P.N P.m D P.mark T ∧ ∀ i,i<P.m → ¬A (T i) := by
  let Q := takeNat (List.range P.N) (fun v => ¬A v)
  have b : ∀ v∈Q,v<P.N ∧ ¬A v := by
    intro v l
    have t := in_take.mp l
    exact ⟨List.mem_range.mp t.1,t.2⟩
  have l : mass P.N A + Q.length=P.N := by
    change (takeNat _ _).length + (takeNat _ _).length = _
    rw [take_length,List.length_range]
  have v : choose (P.m+1) 3 + fee P.m D K H < Q.length := by unfold need at small;omega
  obtain ⟨w,_,u,_,a,c,⟨T,j,k,d,e,f,_⟩,t⟩ :=
    get_long h be pm (fun _ q => (b _ q).1) (List.pairwise_lt_range.filter _) v
  have bd : ∀ i, i<P.m → T i<P.N := fun i l => (b _ (d i (by omega))).1
  refine ⟨T,⟨bd,fun i lt => e i (by omega),?_,by rw [j,a],by rw [k,c],by rw [j,k];exact t⟩,
    fun i lt => (b _ (d i (by omega))).2⟩
  intro i lt
  exact r (e i (by omega)) (e (i+1) (by omega)) (bd (i+2) lt) (f i (by omega))

theorem many_deep {z : Sign} (h : P.k=2) (be : Between P.N P.up)
    (r : rise P z) (pm : Params D K H) :
    Matching (mate z P.N P.m D P.mark) (need P.N P.m D K H) ∧
    ∀ i,i<P.m → need P.N P.m D K H ≤ mass P.N (atSlot z P.N P.m D P.mark i) := by
  have m := P.size
  constructor
  · apply konig (N:=P.N)
    · intro A B c
      apply Nat.le_of_not_lt;intro lt
      obtain ⟨T,g,no⟩ := avoid_small h be r pm (cor A B) (Nat.lt_of_le_of_lt (cost_or P.N A B) lt)
      rcases c _ _ ⟨T,g,rfl,rfl⟩ with a|b
      · exact no 0 (by omega) (.inl a)
      exact no (P.m-1) (by omega) (.inr b)
    rintro _ _ ⟨T,g,rfl,rfl⟩
    exact ⟨g.1 _ (by omega),g.1 _ (by omega)⟩
  intro i lt
  apply Nat.le_of_not_lt;intro l
  obtain ⟨T,g,no⟩ := avoid_small h be r pm _ l
  exact no i lt ⟨T,g,rfl⟩

theorem sign_drop {N : Nat} {z : Sign} (h : Four z N) (sm : 3≤m)
    (cup : Short z 0 N (m-1)) (cap : Short (flip z) 0 N 3)
    (ap : Separate z N (m-1) 3) (pm : Params D K H) :
    Matching (mate z N m D (marks z m)) (need N m D K H) ∧
    ∀ i,i<m → need N m D K H ≤ mass N (atSlot z N m D (marks z m) i) := by
  apply many_deep (P:=input h sm cup cap ap) rfl _ _ pm
  · exact between_rank h (by change 1 ≤ m-1;omega)
  exact fun x y b a c d e => step_rev
      (range_rank (by decide : 1≤3)) (growth_rank (four_flip h) (by decide) cap) a c d e

#print axioms sign_drop

end Cut
end
end PrefixETV.Terminal.Front

