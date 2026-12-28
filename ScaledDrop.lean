import Std
/-!
# A multiscale bound for long cups with a large drop

Standalone Lean 4.24.0 file using Std only. See 分尺度的首尾下降.md.
PrefixETV.Terminal.Front.Scale.sign_drop proves a matching and a bound at each slot
from four-point signs, length constraints and exclusion of a common cup/cap endpoint pair.
Scale.Plan specifies the scale cutoffs. Scale.fee is the explicit number of exclusions.
Scale.cubic_drop bounds the cube of this error (or the trivial error for small m)
in terms of an arbitrary integer t satisfying m ≤ (D+1)*2^t.
The conversion from point coordinates to signs is external.
The common ingredients for sweeps, compression and matching are also used in Drop.lean.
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


def marks (z : Sign) (m : Nat) := label (rev 3 (rank (flip z) 3)) (rank z (m-1)) m

end
end PrefixETV.Terminal.Front

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

/-- A set of at most n original vertices meets every configuration indexed by A. -/
def Hit (A : α → Prop) (J : α → Nat → Prop) (n : Nat) :=
  ∃ f, Few f n ∧ ∀ a, A a → ∃ v, f v ∧ J a v

namespace Hit

theorem sub (p : Hit A J n) (f : ∀ a, B a → A a) : Hit B J n := by
  obtain ⟨T,k,g⟩ := p
  exact ⟨T,k,fun a b => g a (f a b)⟩

theorem budget (p : Hit A J n) (l : n ≤ m) : Hit A J m := by
  obtain ⟨T,k,g⟩ := p
  exact ⟨T,fun X a b => Nat.le_trans (k X a b) l,g⟩

theorem no (J : α → Nat → Prop) (e : ∀ a, ¬ A a) (n : Nat) : Hit A J n := by
  refine ⟨fun _ => False,?_,fun a h => (e a h).elim⟩
  intro T _ b
  cases T with
  | nil => exact Nat.zero_le _
  | cons x xs => exact False.elim (b x List.mem_cons_self)

theorem plus (p : Hit A J n) (q : Hit B J m) : Hit (fun a => A a ∨ B a) J (n+m) := by
  obtain ⟨T,k,g⟩ := p
  obtain ⟨V,r,h⟩ := q
  refine ⟨_,k.plus r,?_⟩
  rintro a (s|s)
  · obtain ⟨v,l,u⟩ := g a s
    exact ⟨v,.inl l,u⟩
  obtain ⟨v,l,u⟩ := h a s
  exact ⟨v,.inr l,u⟩

theorem cut (cond : α → Prop)
    (l : Hit (fun a => A a ∧ ¬cond a) J n)
    (r : Hit (fun a => A a ∧ cond a) J m) : Hit A J (n+m) :=
  (l.plus r).sub (fun _ h => (em _).elim (fun t => .inr ⟨h,t⟩) (fun t => .inl ⟨h,t⟩))

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

theorem sum {p : Nat → α → Prop} {f : Nat → Nat}
    (hh : ∀ i, i<n → Hit (p i) J (f i)) :
    Hit (fun a => ∃ i, i<n ∧ p i a) J (total f n) := by
  induction n with
  | zero =>
    apply no; rintro a ⟨_,h,_⟩;omega
  | succ n ih =>
    apply ((ih fun i h => hh i (by omega)).plus (hh n (by omega))).sub
    rintro a ⟨i,k,h⟩
    by_cases q : i=n
    · subst i;exact .inr h
    exact .inl ⟨i,by omega,h⟩

theorem many {p : Nat → α → Prop}
    (hh : ∀ i, i<n → Hit (p i) J m) :
    Hit (fun a => ∃ i,i<n ∧ p i a) J (n*m) := by
  have se : total (fun _=>m) n=n*m := by
    clear hh
    induction n with
    | zero => simp [total]
    | succ n ih => rw [total,ih,Nat.succ_mul]
  rw [←se]
  exact sum hh

theorem tag (f : α → Nat) (bd : ∀ x, A x → f x < n)
    (b : ∀ i, i<n → Hit (fun x => A x ∧ f x=i) J m) :
    Hit A J (n*m) :=
  (many (p:=fun i x => A x ∧ f x=i) b).sub (fun x a => ⟨_,bd x a,a,rfl⟩)

theorem proj {B : β → Prop} {K : β → Nat → Prop} (h : Hit B K n)
    (f : α → β) (g : ∀ a,A a → B (f a))
    (rel : ∀ a,A a → ∀ v, K (f a) v → J a v) : Hit A J n := by
  obtain ⟨T,k,b⟩ := h
  refine ⟨T,k,?_⟩
  intro a p
  obtain ⟨v,t,q⟩ := b _ (g a p)
  exact ⟨v,t,rel a p _ q⟩

end Hit

end
end PrefixETV.Terminal.Front.Scale

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

structure Pos (α : Type) where
  x : α → Nat
  y : α → Nat

variable {p q₀ : Pos α}
def Dia (A : α → Prop) (p : Pos α) (r : Nat) :=
  ∀ a, A a → ∀ b, A b → p.x a ≤ p.x b + r ∧ p.y a ≤ p.y b + r
def Band (p : Pos α) (r : Nat) (a : α) := p.x a + 32*r ≤ p.y a ∧ p.y a < p.x a + 64*r
def Width (p : Pos α) (r : Nat) (a : α) := p.x a + 16*r ≤ p.y a ∧ p.y a ≤ p.x a + 128*r

theorem Dia.sub (d : Dia A p r) (s : ∀ a, B a → A a) : Dia B p r :=
  fun a h b k => d a (s a h) b (s b k)
theorem Dia.weaken (d : Dia A p r) (e : r≤s) : Dia A p s := by
  intro a h b k; have := d _ h _ k; omega

theorem block (eq : x/t=y/t) (pt : 0<t) : x<y+t := by
  have h := Nat.mod_add_div x t
  rw [eq] at h
  have := Nat.mod_add_div y t
  have := Nat.mod_lt x pt
  omega

theorem gap (pt : 0<t) (g : u/t+c≤x/t) :
    u+c*t < x+t := by
  have k := Nat.mul_le_mul_right t g
  rw [Nat.add_mul,Nat.mul_comm (u/t),Nat.mul_comm (x/t)] at k
  have := Nat.mod_add_div u t
  have := Nat.mod_add_div x t
  have := Nat.mod_lt u pt
  omega

def strips (m w : Nat) := m/w+1
theorem by_x (p : Pos α) (pw : 0<w) (bd : ∀ a,A a → p.x a ≤ m)
    (h : ∀ B, (∀ a,B a → A a) → (∀ a,B a → ∀ b, B b → p.x a < p.x b + w) →
          Hit B J n) :
    Hit A J (strips m w*n) := by
  apply Hit.tag (fun a => p.x a/w) (fun a e => Nat.lt_succ_of_le (Nat.div_le_div_right (bd a e)))
  intro i _
  exact h _ (fun _ v => v.1) (fun _ v _ u => block (v.2.trans u.2.symm) pw)

theorem by_band (p : Pos α) (pw : 0<w)
    (bd : ∀ a,A a → p.x a ≤ p.y a ∧ p.y a ≤ m ∧ p.y a ≤ p.x a + 8192*w)
    (h : ∀ B, (∀ a,B a → A a) → Dia B p (8193*w) → Hit B J n) :
    Hit A J (strips m w*n) := by
  apply by_x p pw (fun a v => by have := bd a v;omega)
  intro B sub row
  apply h B sub
  intro a i b j
  have := row _ i _ j;have := bd _ (sub a i);have := bd _ (sub b j);omega

def Steps (A : α → Prop) (p : Pos α) (t : Nat) :=
    ∀ a, A a → ∀ b,A b → p.x a+80*t ≤ p.x b → p.y a+80*t ≤ p.y b → False

theorem small_diff (pt : 0<t) (e : x≤y+b)
    (eq : x/t % (b/t+3) = y/t % (b/t+3)) : x/t ≤ y/t := by
  apply Nat.le_of_not_lt
  intro bad
  have u := gap pt (by_mod (Nat.succ_pos _) eq.symm bad)
  change y + (b/t+3) *t < x+t at u
  rw [Nat.add_mul,Nat.mul_comm (b/t)] at u
  have := Nat.mod_add_div b t
  have := Nat.mod_lt b pt
  omega

def trim (b t : Nat) := b/t+3

theorem thin (p : Pos α) (pt : 0<t) (d : Dia A p b)
    (inc : Steps A p t)
    (h : ∀ B, (∀ a, B a → A a) → Dia B p (2*t) → Hit B J n)
    (reg : ∀ a,A a → p.x a ≤ p.y a) :
    Hit A J (trim (2*b) t*(100*n)) := by
  apply Hit.tag (fun a => (p.y a-p.x a)/t % trim (2*b) t)
    (fun _ _ => Nat.mod_lt _ (Nat.succ_pos _))
  intro q _
  apply Hit.tag (fun a => (p.x a/t)%100) (fun _ _ => Nat.mod_lt _ (by decide))
  intro l _
  apply h _ (fun _ u => u.1.1)
  rintro a ⟨⟨u,f⟩,k⟩ c ⟨⟨v,g⟩,r⟩
  have f₁ := d a u c v
  have f₂ := d c v a u
  have u' := reg a u
  have v' := reg c v
  have ma := small_diff (b:=2*b) pt (by omega) (f.trans g.symm)
  have mb := small_diff (b:=2*b) pt (by omega) (g.trans f.symm)
  have n₁ := block (Nat.le_antisymm ma mb) pt
  have l₁ : p.x a/t ≤ p.x c/t := by
    apply Nat.le_of_not_lt; intro bad
    have := gap pt (by_mod (by decide) (r.trans k.symm) bad)
    exact inc c v a u (by omega) (by have := block (Nat.le_antisymm mb ma) pt;omega)
  by_cases o : p.x a/t = p.x c/t
  · have := block o pt;omega
  have := gap pt (by_mod (by decide) (k.trans r.symm) (by omega))
  omega

end
end PrefixETV.Terminal.Front.Scale

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

def tier (R e : Nat) := R*2^e

theorem tier_pos (r : 0<R) (e : Nat) : 0 < tier R e :=
  Nat.mul_pos r (Nat.pow_pos (by decide))

theorem tier_ge (R e : Nat) : R ≤ tier R e := by
  have u := Nat.mul_le_mul_left R (show 1 ≤ 2^e from Nat.pow_pos (by decide))
  rw [Nat.mul_one] at u;exact u

theorem tier_step (R e : Nat) : tier R (e+1)=tier R e*2 := by
  unfold tier
  rw [Nat.pow_succ,Nat.mul_assoc]

theorem find_level (R t m n : Nat) (lo : t*R ≤ m) (hi : m < t*tier R n) :
    ∃ e, e<n ∧ t*tier R e ≤ m ∧ m<2*(t*tier R e) := by
  induction n with
  | zero => simp [tier] at hi;omega
  | succ n ih =>
    by_cases lt : m<t*tier R n
    · obtain ⟨e,b,l⟩ := ih lt; exact ⟨e,by omega,l⟩
    rw [tier_step,← Nat.mul_assoc] at hi
    exact ⟨n,by omega,by omega,by omega⟩

theorem by_level (p : Pos α) (pos : 0<R) (bound : m ≤ tier R n)
    (bd : ∀ a,A a → p.y a≤m)
    (small : Hit (fun a => A a ∧ p.y a < p.x a + 32*R) J k)
    (cost : Nat → Nat)
    (big : ∀ e,e<n → Hit (fun a => A a ∧ Band p (tier R e) a) J (cost (tier R e))) :
    Hit A J (k+Hit.total (fun i => cost (tier R i)) n) := by
  have hh := Hit.sum (p:=fun i a => A a ∧ Band p (tier R i) a)
    (f:=fun i => cost (tier R i)) big
  apply (small.plus hh).sub
  intro a t
  by_cases l : p.y a < p.x a + 32*R
  · exact .inl ⟨t,l⟩
  have := bd _ t
  obtain ⟨e,le,u,v⟩ := find_level R 32 (p.y a-p.x a) n (by omega) (by omega)
  exact .inr ⟨e,le,t,by unfold Band;omega⟩

structure Axis (α : Type) (m : Nat) extends Pos α where
  ord : ∀ a,x a ≤ y a
  top : ∀ a,y a ≤ m
  ok : Nat → α → Prop

namespace Axis
def Good (p : Axis α m) (R n : Nat) (a : α) :=
  ∀ e,e<n → Width p.toPos (tier R e) a → p.ok (tier R e) a
def block (p : Axis α m) (w : Nat) (a : α) := Band p.toPos w a
def skinny (p : Axis α m) (w : Nat) (a : α) := p.y a < p.x a + 32*w
def meet (p q : Axis α m) (r : Nat) (a : α) :=
    p.x a ≤ q.x a+r ∧ q.x a ≤ p.x a+r ∧ p.y a ≤ q.y a+r ∧ q.y a ≤ p.y a+r

/-- X is upward, Y downward. -/
def Cross (p q : Axis α m) (R : Nat) :=
  ∀ a b g, p.ok g a → q.ok g b →
   p.x a + 4*R ≤ q.x b → p.y a + 4*R ≤ q.y b →
   q.x b + 2*R + 2*g < p.y a → False

end Axis

end
end PrefixETV.Terminal.Front.Scale

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

namespace Axis
variable {X Y Z : Axis α m}

def nearFee (m R n w k : Nat) :=
  strips m w * k +
  Hit.total (fun i => let l := tier R i
                  if 128*w < l then strips m l * (trim (2*(65*l)) w*(100*k))
                  else 0) n

theorem proximity (cr : Cross Z Y R) (pos : 0<R) (bd : m≤tier R n)
    (r : R≤w) (c : ∀ a, A a → Good Y R n a ∧ Good Z R n a ∧ meet Y Z (64*w) a)
    (f : ∀ B, (∀ a,B a → A a) → Dia B Y.toPos (8193*w) → Hit B J k) :
    Hit A J (nearFee m R n w k) := by
  let S (a : α) := A a ∧ Y.y a ≤ Y.x a + 8192*w
  let Q (e : Nat) (a : α) := A a ∧ Y.x a + 8192*w < Y.y a ∧
        Band Y.toPos (tier R e) a
  let cost (i : Nat) := let l := tier R i
                         if 128*w < l then strips m l * (trim (2*(65*l)) w*(100*k))
                         else 0
  have low : Hit S J (strips m w*k) := by
    apply by_band Y.toPos (by omega)
    · intro a u;exact ⟨Y.ord a,Y.top a,u.2⟩
    intro B sub;exact f B (fun a b => (sub a b).1)
  have high : Hit (fun a => ∃ e, e<n ∧ Q e a) J (Hit.total cost n) := by
    apply Hit.sum
    intro e h
    let l := tier R e
    change Hit (Q e) J (if 128*w < l then strips m l * (trim (2*(65*l)) w*(100*k)) else 0)
    split
    next t =>
      have p := tier_pos pos e
      apply by_x Y.toPos p (fun a _ => Nat.le_trans (Y.ord a) (Y.top a))
      intro B sub row
      have d : Dia B Y.toPos (65*l) := by
        intro a u b v
        have j := row a u b v
        have o := (sub a u).2.2.2
        have g := Y.ord b
        unfold l;omega
      have i : Steps B Y.toPos w := by
        intro a u b v hx hy
        have s := sub a u
        have q := sub b v
        have ⟨_,a₁,a₂⟩ := c _ s.1
        have ⟨b₁,_,_⟩ := c _ q.1
        obtain ⟨cx,dx,cy,dy⟩ := a₂
        obtain ⟨l₁,l₂⟩ := s.2.2
        obtain ⟨m₁,m₂⟩ := q.2.2
        have j := row b v a u
        dsimp [l] at t
        exact cr a b (tier R e) (a₁ e h (by unfold Width;omega)) (b₁ e h (by unfold Width;omega))
          (by omega) (by omega) (by omega)
      apply thin Y.toPos (by omega) d i _ (fun a _ => Y.ord a)
      exact fun T ss dd => f T (fun a y => (sub _ (ss a y)).1) (dd.weaken (by omega))
    next t =>
      apply Hit.no
      rintro a ⟨_,g,_,j⟩
      dsimp [l] at t;omega
  apply (low.plus high).sub
  intro a u
  by_cases b : Y.y a ≤ Y.x a + 8192*w
  · exact .inl ⟨u,b⟩
  have := Y.top a
  obtain ⟨e,v,j,k'⟩ := find_level R 32 (Y.y a-Y.x a) n (by omega) (by omega)
  exact .inr ⟨e,v,u,by omega,by unfold Band;omega⟩

end Axis

end
end PrefixETV.Terminal.Front.Scale

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

namespace Axis
variable {X Y Z : Axis α m}
def gateCost (w : Nat) :=
  2*((8300*w+1)*8300+(8300*w+1)*1)

def Gate (X : Axis α m) (J : α → Nat → Prop) (R : Nat) :=
  ∀ w, R≤w → ∀ A, Dia A X.toPos (8193*w) →
    (∀ a, A a → ¬X.ok w a) → Hit A J (gateCost w)

def Seat (X : Axis α m) (J : α → Nat → Prop) (R k : Nat) (A : α → Prop) :=
  ∀ B, (∀ a,B a → A a) → Dia B X.toPos (8193*R) → Hit B J k

def firstFee (m R n : Nat) :=
    Hit.total (fun e => strips m (tier R e) * gateCost (tier R e)) n

theorem regular (g : Gate X J R) (pos : 0<R) (A : α → Prop) (n : Nat) :
    Hit (fun a => A a ∧ ¬ X.Good R n a) J (firstFee m R n) := by
  let Q (e : Nat) (a : α) :=
    Width X.toPos (tier R e) a ∧ ¬ X.ok (tier R e) a
  suffices Hit (fun a => ∃ e,e<n ∧ Q e a) J (firstFee m R n) by
    apply this.sub
    intro a h
    apply Classical.byContradiction
    intro no
    exact h.2 fun e l u => Classical.byContradiction (fun b => no ⟨e,l,u,b⟩)
  apply Hit.sum
  intro e _
  apply by_band X.toPos (tier_pos pos e)
  · intro a h
    exact ⟨X.ord a,X.top a,by have := h.1.2;omega⟩
  intro B sub d
  exact g _ (tier_ge _ _) B d (fun _ u => (sub _ u).2)

def Pattern (X Y Z : Axis α m) : Prop :=
  ∀ a, X.x a=Y.x a ∧ X.y a ≤ Y.y a ∧
       Y.meet Z (X.y a-X.x a) a

def Both (X Y : Axis α m) (w : Nat) (a : α) :=
  X.block w a ∧ X.ok w a ∧ Y.ok w a

theorem xsteps (p : Pattern X Y Z) (c : Cross X Y R) (r : R≤w)
    (b : ∀ a,A a → Both X Y w a)
    (row : ∀ a,A a → ∀ v,A v → X.x a < X.x v + w) :
    Steps A X.toPos R := by
  intro a s v t h e
  have ⟨_,_,_⟩ := p a
  have ⟨q,l,_⟩ := p v
  have ⟨⟨g,_⟩,o,_⟩ := b a s
  have z := (b v t).2.2
  have := row _ t _ s
  exact c a v w o z (by omega) (by omega) (by omega)

theorem ysteps (p : Pattern X Y Z) (c : Cross X Y R) (r : R≤w)
    (b : ∀ a,A a → Both X Y w a)
    (row : ∀ a,A a → ∀ v,A v → Y.x a < Y.x v + w) :
    Steps A Y.toPos R := by
  intro a s v t h e
  have ⟨q,l,_⟩ := p a
  have ⟨⟨g,_⟩,o,_⟩ := b a s
  have z := (b v t).2.2
  have := row _ t _ s
  exact c a v w o z (by omega) (by omega) (by omega)

theorem inside_rows (p : Axis α m) (pw : 0<w) (d : Dia A p.toPos (8193*w))
    (f : ∀ B, (∀ a, B a → A a) → (∀ a,B a → ∀ b,B b → p.x a < p.x b + w) →
          Hit B J n) :
    Hit A J (8200*n) := by
  apply Hit.tag (fun a => p.x a/w%8200) (fun _ _ => Nat.mod_lt _ (by decide))
  intro i _
  apply f _ (fun _ v => v.1)
  rintro a ⟨u,l⟩ b ⟨v,t⟩
  have g := (d a u b v).1
  by_cases q : p.x a/w ≤ p.x b/w
  · have h := Nat.mul_le_mul_left w q
    have := Nat.mod_lt (p.x a) pw
    have := Nat.mod_add_div (p.x a) w
    have := Nat.mod_add_div (p.x b) w
    omega
  have := gap pw (by_mod (by decide) (t.trans l.symm) (by omega))
  omega

end Axis

end
end PrefixETV.Terminal.Front.Scale

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

namespace Axis
variable {X Y Z : Axis α m}

structure Loop (X Y Z : Axis α m) (J : α → Nat → Prop) (R n : Nat) : Prop where
  pos : 0<R
  bd : m≤tier R n
  xgate : Gate X J R
  ygate : Gate Y J R
  zgate : Gate Z J R
  ordered : Pattern X Y Z
  xy : Cross X Y R
  zy : Cross Z Y R

def Ready (X Y Z : Axis α m) (R n : Nat) (a : α) :=
  (X.Good R n a ∧ Y.Good R n a) ∧ Z.Good R n a

theorem shadow (g : Loop X Y Z J R n) (r : R≤w)
    (sub : ∀ a,A a → Ready X Y Z R n a ∧ X.y a < X.x a + 64*w)
    (f : ∀ B, (∀ a,B a → A a) → Dia B Y.toPos (8193*w) → Hit B J k) :
    Hit A J (nearFee m R n w k) := by
  apply proximity g.zy g.pos g.bd r _ f
  intro a h
  obtain ⟨⟨⟨_,q⟩,l⟩,s⟩ := sub _ h
  have ⟨_,_,u⟩ := g.ordered a
  exact ⟨q,l,by unfold meet at *;omega⟩

def localFee (R w k : Nat) := 8200 * (trim (2*(8193*w)) R*(100*k))
def eitherFee (m R n w k : Nat) :=
    strips m w * k + nearFee m R n w k

theorem pair_pay (g : Loop X Y Z J R n) (r : R≤w)
    (f : ∀ a, A a → Ready X Y Z R n a ∧ Both X Y w a)
    (pick : Seat X J R k A ∨ Seat Y J R k A) :
    Hit A J (eitherFee m R n w (localFee R w k)) := by
  have pos := g.pos
  have hit : ∀ a, A a → Both X Y w a := fun a u => (f _ u).2
  have narrow : ∀ a,A a → X.y a < X.x a + 64*w := fun _ h => (hit _ h).1.2
  rcases pick with sel|sel
  · apply Hit.budget (n:=strips m w*localFee R w k) _ (by unfold eitherFee;omega)
    apply by_band X.toPos (by omega)
    · exact fun a h => ⟨X.ord a,X.top a,by have := narrow _ h;omega⟩
    intro B sub d
    apply inside_rows X (by omega) d
    intro T ss row
    apply thin X.toPos pos (d.sub ss)
      (xsteps g.ordered g.xy r (fun i z => hit _ (sub i (ss i z))) row) _
      (fun i _ => X.ord i)
    intro C cc dd
    exact sel C (fun i b=> sub _ (ss _ (cc i b))) (dd.weaken (by omega))
  · apply Hit.budget (n:=nearFee m R n w (localFee R w k)) _ (by unfold eitherFee;omega)
    apply shadow g r (fun a u => ⟨(f a u).1,narrow _ u⟩)
    intro B sub d
    apply inside_rows Y (by omega) d
    intro T ss row
    apply thin Y.toPos pos (d.sub ss)
      (ysteps g.ordered g.xy r (fun i z => hit _ (sub i (ss i z))) row) _
      (fun i _ => Y.ord i)
    intro C cc dd
    exact sel C (fun i b=> sub _ (ss _ (cc i b))) (dd.weaken (by omega))

def bandFee (m R n w k : Nat) :=
  nearFee m R n w (gateCost w) + eitherFee m R n w (localFee R w k)

theorem band_pay (g : Loop X Y Z J R n) (e : Nat) (he : e<n)
    (f : ∀ a,A a → Ready X Y Z R n a ∧ X.block (tier R e) a)
    (pick : Seat X J R k A ∨ Seat Y J R k A) :
    Hit A J (bandFee m R n (tier R e) k) := by
  let w := tier R e
  have r : R≤w := tier_ge _ _
  unfold bandFee
  apply Hit.cut (Y.ok w)
  · apply shadow g r (fun a u => ⟨(f a u.1).1, (f _ u.1).2.2⟩)
    intro B sub d
    exact g.ygate _ r B d (fun _ b => (sub _ b).2)
  · apply pair_pay g r
    · intro a h
      have ⟨u,v⟩ := f _ h.1
      have p := u.1.1 e he (by have ⟨_,_⟩ := v;unfold Width;omega)
      exact ⟨u,v,p,h.2⟩
    rcases pick with v|v
    · exact .inl fun B sub => v B (fun i h => (sub i h).1)
    exact .inr fun B sub => v B (fun i h => (sub i h).1)

end Axis

end
end PrefixETV.Terminal.Front.Scale

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

namespace Axis
variable {X Y Z : Axis α m}

theorem narrow_pay (g : Loop X Y Z J R n)
    (f : ∀ a,A a → Ready X Y Z R n a ∧ X.y a < X.x a + 32*R)
    (pick : Seat X J R k A ∨ Seat Y J R k A) :
    Hit A J (eitherFee m R n R k) := by
  rcases pick with b|b
  · apply Hit.budget (n:=strips m R*k) _ (by unfold eitherFee;omega)
    apply by_band X.toPos g.pos _ b
    intro a v
    have := (f a v).2
    exact ⟨X.ord a,X.top a,by omega⟩
  apply Hit.budget (n:=nearFee m R n R k) _ (by unfold eitherFee;omega)
  apply shadow g (Nat.le_refl _) _ b
  exact fun a v => ⟨(f _ v).1,by have := (f a v).2;omega⟩

def loopFee (m R n k : Nat) :=
  firstFee m R n + (firstFee m R n + (firstFee m R n +
    (eitherFee m R n R k + Hit.total (fun i => bandFee m R n (tier R i) k) n)))

theorem loop_pay (g : Loop X Y Z J R n)
    (pick : Seat X J R k A ∨ Seat Y J R k A) : Hit A J (loopFee m R n k) := by
  unfold loopFee
  apply Hit.cut (X.Good R n) (regular g.xgate g.pos A _)
  apply Hit.cut (Y.Good R n) (regular g.ygate g.pos _ _)
  apply Hit.cut (Z.Good R n) (regular g.zgate g.pos _ _)
  refine by_level X.toPos g.pos g.bd (fun a _ => X.top a) ?_ (fun w => bandFee m R n w k) ?_
  · apply narrow_pay g
    · exact fun a h => ⟨⟨⟨h.1.1.1.2,h.1.1.2⟩,h.1.2⟩,h.2⟩
    rcases pick with v|v
    · exact .inl fun B sub => v B (fun i h => (sub i h).1.1.1.1)
    exact .inr fun B sub => v B (fun i h => (sub i h).1.1.1.1)
  intro e he
  apply band_pay g _ he
  · exact fun a h => ⟨⟨⟨h.1.1.1.2,h.1.1.2⟩,h.1.2⟩,h.2⟩
  rcases pick with v|v
  · exact .inl fun B sub => v B (fun i h => (sub i h).1.1.1.1)
  exact .inr fun B sub => v B (fun i h => (sub i h).1.1.1.1)

theorem pay (g : Loop X Y Z J R n) (small : α → Prop)
    (one : Seat X J R k small)
    (two : Seat Y J R k (fun a => ¬small a)) :
    Hit (fun _ => True) J (loopFee m R n k + loopFee m R n k) :=
  ((loop_pay g (.inl one)).plus (loop_pay g (.inr two))).sub fun a _ => em (small a)

#print axioms pay
end Axis

end
end PrefixETV.Terminal.Front.Scale

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

def radix (D : Nat) := 32*(D+1)
def stride (D h : Nat) := radix D*h
def period (D h : Nat) := stride D h*h
def extent (D h : Nat) := 64*period D h

theorem size_order (ph : 0<h) (D : Nat) :
    D+1 ≤ radix D ∧ radix D ≤ stride D h ∧ stride D h ≤ period D h := by
  have t := Nat.mul_le_mul_left (radix D) ph
  have u := Nat.mul_le_mul_left (stride D h) ph
  rw [Nat.mul_one] at t u
  exact ⟨by unfold radix;omega,t,u⟩

def red (D x : Nat) :=
  x < 2*(D+1) ∨ (4*(D+1) ≤ x ∧ x < 6*(D+1)) ∨
       (12*(D+1) ≤ x ∧ x < 14*(D+1))
def markRed (D x : Nat) := red D (x%radix D)
def seed (D v : Nat) :=
  v=2*(D+1)-1 ∨ v=6*(D+1)-1 ∨ v=14*(D+1)-1

def thinDigit (D h x : Nat) :=
  x % period D h < stride D h ∨ x % stride D h < radix D

def MarkPair (D h i j : Nat) :=
  markRed D i ∧ ¬markRed D j ∧ thinDigit D h i ∧ thinDigit D h j

theorem find_seed (s D : Nat) :
    ∃ v, seed D v ∧ ∀ r, red D r → v+r ≠ s % radix D := by
  by_cases a : ∀ r,red D r → 2*(D+1)-1+r ≠ s%radix D
  · exact ⟨_,.inl rfl,a⟩
  by_cases b : ∀ r,red D r → 6*(D+1)-1+r ≠ s%radix D
  · exact ⟨_,.inr (.inl rfl),b⟩
  refine ⟨14*(D+1)-1,.inr (.inr rfl),?_⟩
  intro r c h
  apply b;intro u t e
  apply a;intro v p q
  unfold red at p c t; omega

theorem seed_short (e : seed D v) : D ≤ v ∧ v < radix D := by
  unfold seed at e;unfold radix;omega

theorem seed_ok (e : seed D v) (l : u≤v) (r : v≤u+D) : red D u := by
  unfold seed at e;unfold red;omega

theorem same_sum (e : x+y=a+b) (f : x%n=a%n) :
    y%n=b%n := by
  rcases Nat.le_total x a with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have z : k%n=0 := by
      have h₁ := Nat.mod_add_div x n
      have h₂ := Nat.mod_add_div (x+k) n
      rw [←f] at h₂
      have t : k = n*((x+k)/n-x/n) := by rw [Nat.mul_sub];omega
      exact (congrArg (· % n) t).trans (Nat.mul_mod_right _ _)
    rw [show y=k+b by omega,Nat.add_mod,z,Nat.zero_add,Nat.mod_mod]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have z : k%n=0 := by
    have h₁ := Nat.mod_add_div a n
    have h₂ := Nat.mod_add_div (a+k) n
    rw [f] at h₂
    have t : k = n*((a+k)/n-a/n) := by rw [Nat.mul_sub];omega
    exact (congrArg (· % n) t).trans (Nat.mul_mod_right _ _)
  rw [show b=k+y by omega,Nat.add_mod,z,Nat.zero_add,Nat.mod_mod]

theorem shift_mod (f : x≤y) (g : y≤x+y%n) : y%n=x%n+(y-x) := by
  have l : x=(y%n-(y-x))+n*(y/n) := by
    have := Nat.mod_add_div y n;omega
  have u : x%n=y%n-(y-x) := by
    calc
      _ = ((y%n-(y-x))+n*(y/n))%n := congrArg (· % n) l
      _ = _ := by
        rw [Nat.add_mul_mod_self_left]
        by_cases q : n=0
        · subst n;rw [Nat.mod_zero]
        exact Nat.mod_eq_of_lt (by have := Nat.mod_lt y (Nat.pos_of_ne_zero q);omega)
  omega

theorem choose_residue (ph : 0<h) (enough : period D h ≤ s) :
    ∃ c, c<period D h ∧ ∀ x y, x+y=s → x%period D h=c →
      ∀ u,u≤x → x≤u+D → MarkPair D h u y := by
  obtain ⟨a,b,g⟩ := size_order ph D
  obtain ⟨v,z,no⟩ := find_seed s D
  have ⟨l,t⟩ := seed_short z
  let r := (s-v)%radix D
  have pr : r<radix D := Nat.mod_lt _ (by omega)
  have b1 : v%radix D=v := Nat.mod_eq_of_lt t
  have sv : (v+r)%radix D=s%radix D := by
    unfold r
    rw [Nat.add_mod_mod,show v+(s-v)=s by omega]
  have blue : ¬red D r := by
    intro c
    have k : v+r<radix D := by unfold red at c;unfold seed at z;unfold radix;omega
    exact no r c ((Nat.mod_eq_of_lt k).symm.trans sv)
  have d1 : radix D ∣ stride D h := ⟨h,rfl⟩
  have d2 : stride D h ∣ period D h := ⟨h,rfl⟩
  have d3 : (s-r)%radix D=v := by
    rw [← b1]
    exact same_sum (x:=r) (a:=s-v) (by omega) (by unfold r;rw [Nat.mod_mod])
  let c := (s-r)%stride D h
  have pc : c<stride D h := Nat.mod_lt _ (by omega)
  refine ⟨c,by omega,?_⟩
  intro x y e ex u lu hu
  have cx : x%stride D h=c :=
    (Nat.mod_mod_of_dvd _ d2).symm.trans (by rw [ex,Nat.mod_eq_of_lt pc])
  have cy : y%stride D h=r := by
    have r1 := same_sum (x:=x) (y:=y) (a:=s-r) (b:=r) (by omega) cx
    exact r1.trans (Nat.mod_eq_of_lt (by omega))
  have ux : x%radix D=v := by
    rw [← Nat.mod_mod_of_dvd _ d1,cx]
    unfold c
    rw [Nat.mod_mod_of_dvd _ d1,d3]
  have uy : y%radix D=r := by
    rw [← Nat.mod_mod_of_dvd _ d1,cy,Nat.mod_eq_of_lt pr]
  have ml : x%radix D ≤ x%period D h := by
    have q := Nat.mod_le (x%period D h) (radix D)
    rwa [Nat.mod_mod_of_dvd _ (Nat.dvd_trans d1 d2)] at q
  have hv := shift_mod (n:=radix D) lu (by omega)
  have hz := shift_mod (n:=period D h) lu (by omega)
  exact ⟨seed_ok z (by omega) (by omega),by unfold markRed; rw [uy];exact blue,
    .inl (by omega),.inr (by omega)⟩

end
end PrefixETV.Terminal.Front.Scale

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

theorem falling (pc : c<q) (big : q≤a) :
    ∃ t, 1≤t ∧ t≤q ∧ (a+1-t)%q=c := by
  have p := Nat.mod_lt a (show 0<q by omega)
  have e := Nat.mod_add_div a q
  by_cases z : c≤a%q
  · refine ⟨a%q-c+1,by omega,by omega,?_⟩
    rw [show a+1-(a%q-c+1)=c+q*(a/q) by omega,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt pc]
  have b : 1≤a/q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  refine ⟨a%q+q-c+1,by omega,by omega,?_⟩
  have u := Nat.mul_le_mul_left q b
  rw [Nat.mul_one] at u
  have v : a+1-(a%q+q-c+1)=c+q*(a/q-1) := by rw [Nat.mul_sub,Nat.mul_one];omega
  rw [v,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt pc]

theorem separated (l : x+D<y) (u : y+D<x+H) (a : x%H ≤ D) (b : y%H ≤ D) : False := by
  have p := Nat.mod_add_div x H
  have q := Nat.mod_add_div y H
  have d : x/H < y/H := by
    apply Nat.lt_of_not_le;intro f
    have := Nat.mul_le_mul_left H f;omega
  have w := Nat.mul_le_mul_left H (show x/H+1≤y/H by omega)
  rw [Nat.mul_add,Nat.mul_one] at w;omega

def clearAt (D H a b t : Nat) :=
  D < (a+1-t)%H ∧ (b+t)%H≠0

theorem clear_time (pd : D<q) (ph : 12*q≤H) (pa : 12*q≤a) (l : 1≤t) (u : t≤q) (b : Nat) :
    clearAt D H a b t ∨ clearAt D H a b (t+q) ∨ clearAt D H a b (t+q+q) := by
  have bad : ∀ i j, i+q ≤ j → j ≤ i+2*q → j≤3*q →
      ¬clearAt D H a b i → ¬clearAt D H a b j →
      (((b+i)%H=0) ↔ (b+j)%H≠0) := by
    intro i j l₁ l₂ l₃ qi qj
    have d := separated (x:=b+i) (y:=b+j) (D:=D) (H:=H) (by omega) (by omega)
    have e := separated (x:=a+1-j) (y:=a+1-i) (D:=D) (H:=H) (by omega) (by omega)
    unfold clearAt at qi qj
    constructor
    · intro h u;exact d (by omega) (by omega)
    intro u;apply Classical.byContradiction;intro v
    have l := Nat.le_of_not_lt (fun k => qj ⟨k,u⟩)
    have w := Nat.le_of_not_lt (fun k => qi ⟨k,v⟩)
    exact e l w
  apply Classical.byContradiction
  intro e
  have i : ¬clearAt D H a b t := fun h => e (.inl h)
  have j : ¬clearAt D H a b (t+q) := fun h => e (.inr (.inl h))
  have k : ¬clearAt D H a b (t+q+q) := fun h => e (.inr (.inr h))
  have := bad t (t+q) (by omega) (by omega) (by omega) i j
  have := bad t (t+q+q) (by omega) (by omega) (by omega) i k
  have := bad (t+q) (t+q+q) (by omega) (by omega) (by omega) j k
  omega

theorem choose_step (p : 0<h) (g : 12*period D h≤a) (c : 12*period D h≤H) (b : Nat) :
    ∃ t, 1≤t ∧ t≤3*period D h ∧ clearAt D H a b t ∧
       ∀ u,u≤a+1-t → a+1-t≤u+D → MarkPair D h u (b+t) := by
  obtain ⟨_,_,_⟩ := size_order p D
  obtain ⟨v,l,z⟩ := choose_residue p (s:=a+1+b) (D:=D) (by omega)
  obtain ⟨t,pt,k,eq⟩ := falling l (a:=a) (by omega)
  have s : ∃ i, 1≤i ∧ i≤3*period D h ∧ clearAt D H a b i ∧
          (a+1-i)%period D h=v := by
    let q := period D h
    rcases clear_time (D:=D) (q:=period D h) (by omega) c g pt k b with yes|yes|yes
    · exact ⟨t,pt,by omega,yes,eq⟩
    · refine ⟨t+q,by unfold q;omega,by unfold q;omega,yes,?_⟩
      rw [←eq,Nat.mod_eq_sub_mod (show a+1-t≥period D h by omega),Nat.sub_sub]
    · refine ⟨t+q+q,by unfold q;omega,by unfold q;omega,yes,?_⟩
      rw [←eq,Nat.mod_eq_sub_mod (show a+1-t≥period D h by omega),Nat.sub_sub,
        Nat.mod_eq_sub_mod (show a+1-(t+period D h)≥period D h by omega),Nat.sub_sub]
  obtain ⟨i,lt,sm,w,r⟩ := s
  exact ⟨i,lt,sm,w,z (a+1-i) (b+i) (by omega) r⟩

#print axioms choose_step

end
end PrefixETV.Terminal.Front.Scale

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

namespace Border
def tight (F : Field m) (A : Pred) (r : Nat) :=
  ∀ a, A a → F.good a ∧ ∀ b, A b → F.x a ≤ F.x b + 8200*r ∧ F.y a ≤ F.y b + 8200*r

def full (F : Field m) (w v : Nat) :=
  ∃ u, F.good u ∧ F.x v=F.x u ∧ F.y v<F.y u ∧ F.twin w u

variable {F : Field m} {U V : Pred}
theorem tight.sub (t : tight F U r) (c : ∀ x, V x → U x) : tight F V r :=
  fun a h => ⟨(t a (c a h)).1, fun b t' => (t a (c a h)).2 b (c b t')⟩

theorem local_eq (a : x≤y+r) (b : y≤x+r) (e : x%(r+1)=y%(r+1)) : x=y := by
  rcases Nat.lt_trichotomy x y with p|p|p
  · have := by_mod (Nat.succ_pos _) e p;omega
  · exact p
  have := by_mod (Nat.succ_pos _) e.symm p;omega

theorem local_div (pw : 0<w) (a : x≤y+r) (b : y≤x+r) (t : r+w≤k*w)
    (e : x/w%k=y/w%k) : x/w=y/w := by
  have p : 0<k := by
    apply Classical.byContradiction; intro q
    have u : k=0 := by omega
    rw [u,Nat.zero_mul] at t;omega
  rcases Nat.lt_trichotomy (x/w) (y/w) with g|g|g
  · have := gap pw (by_mod p e g);omega
  · exact g
  have := gap pw (by_mod p e.symm g);omega

theorem gate_missing (d : tight F U w) (pw : 0<w)
    (no : ∀ v, U v → ¬full F w v) :
    Few U ((8300*w+1)*8300+(8300*w+1)*1) := by
  have t : Few (fun a => U a ∧ ¬F.twin w a) ((8300*w+1)*8300) := by
    apply Few.box _ (fun a => F.y a%(8300*w+1)) (fun a => F.x a/w%8300)
    · exact fun _ _ => ⟨Nat.mod_lt _ (Nat.succ_pos _),Nat.mod_lt _ (by decide)⟩
    rintro a b ⟨u,na⟩ ⟨v,nb⟩ hy hx
    have ⟨l,p⟩ := d a u
    have ⟨k,q⟩ := d b v
    have := p _ v
    have := q _ u
    have y := local_eq (by omega) (by omega) hy
    have x := local_div (r:=8200*w) pw (by omega) (by omega) (by omega) hx
    have := block x pw
    have := block x.symm pw
    rcases Nat.lt_trichotomy (F.x a) (F.x b) with h|h|h
    · exact (na ⟨b,k,y,h,by omega⟩).elim
    · exact F.inject a b l k h y
    exact (nb ⟨a,l,y.symm,h,by omega⟩).elim
  have s : Few (fun a => U a ∧ F.twin w a) ((8300*w+1)*1) := by
    apply Few.stripe _ (fun a => F.x a%(8300*w+1)) (fun _ _ => Nat.mod_lt _ (Nat.succ_pos _))
    intro i _
    apply Few.single
    rintro a b ⟨⟨u,ta⟩,ha⟩ ⟨⟨v,tb⟩,hb⟩
    have ⟨l,p⟩ := d a u
    have ⟨k,q⟩ := d b v
    have := p _ v
    have := q _ u
    have x := local_eq (by omega) (by omega) (ha.trans hb.symm)
    rcases Nat.lt_trichotomy (F.y a) (F.y b) with h|h|h
    · exact (no a u ⟨b,k,x,h,tb⟩).elim
    · exact F.inject a b l k x h
    exact (no b v ⟨a,l,x.symm,h,ta⟩).elim
  apply (t.plus s).lift
  intro a u
  exact (em (F.twin w a)).elim (fun h => .inr ⟨u,h⟩) (fun h => .inl ⟨u,h⟩)

end Border

end
end PrefixETV.Terminal.Front.Scale

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

namespace Border
variable {F : Field m} {U : Pred}
def residueCost (R k n : Nat) := k*(n*(8300*R+1))

def filtered (D h x : Nat) :=
  (x+(D+1))%period D h < stride D h + 2*(D+1) ∨
  (x+(D+1))%stride D h < radix D + 2*(D+1)

def oneCost (D h : Nat) :=
  residueCost (extent D h) 530000 (stride D h + 2*(D+1)) +
  residueCost (extent D h) (530000*h) (radix D + 2*(D+1))

def seatCost (D h : Nat) := oneCost D h + oneCost D h

theorem residue (t : tight F U R) (pq : 0<q) (r : 8200*R+q≤k*q)
    (f : ∀ v,U v → (F.x v+d)%q < n) : Few U (residueCost R k n) := by
  have k0 : 0<k := by
    apply Nat.pos_of_ne_zero;intro e
    rw [e,Nat.zero_mul] at r;omega
  apply Few.stripe _ (fun v => (F.x v+d)/q%k) (fun _ _ => Nat.mod_lt _ k0)
  intro i _
  apply Few.box _ (fun v => (F.x v+d)%q) (fun v => F.y v%(8300*R+1))
  · exact fun a h => ⟨f a h.1,Nat.mod_lt _ (Nat.succ_pos _)⟩
  rintro a b ⟨u,l⟩ ⟨v,g⟩ e z
  have ⟨h₁,p₁⟩ := t a u
  have ⟨h₂,p₂⟩ := t b v
  have := p₁ _ v
  have := p₂ _ u
  have div := local_div pq (by omega) (by omega) r (l.trans g.symm)
  have y := local_eq (by omega) (by omega) z
  have j := Nat.mod_add_div (F.x a+d) q
  rw [e,div] at j
  have := Nat.mod_add_div (F.x b+d) q
  exact F.inject a b h₁ h₂ (by omega) y

theorem halo (s : thinDigit D h i) (u : i≤x+(D+1)) (v : x≤i+(D+1)) :
    filtered D h x := by
  have lift : ∀ n w, i%n<w → (x+(D+1))%n<w+2*(D+1) := by
    intro n w j
    let l := x+(D+1)-i
    have a : x+(D+1)=i+l := by unfold l;omega
    rw [a,← Nat.mod_add_mod]
    have := Nat.mod_le (i%n+l) n
    unfold l at *;omega
  exact s.elim (fun e => .inl (lift _ _ e)) (fun e => .inr (lift _ _ e))

theorem one_cost (t : tight F U (extent D h)) (ph : 0<h)
    (f : ∀ v, U v → filtered D h (F.x v)) : Few U (oneCost D h) := by
  obtain ⟨_,_,_⟩ := size_order ph D
  let A (v : Nat) := (F.x v+(D+1))%period D h < stride D h+2*(D+1)
  let B (v : Nat) := (F.x v+(D+1))%stride D h < radix D+2*(D+1)
  have a : Few (fun v => U v ∧ A v)
      (residueCost (extent D h) 530000 (stride D h+2*(D+1))) :=
    residue (q:=period D h) (d:=D+1) (t.sub fun _ s => s.1) (by omega)
      (by unfold extent;omega) (fun _ s => s.2)
  have b : Few (fun v => U v ∧ B v)
      (residueCost (extent D h) (530000*h) (radix D+2*(D+1))) := by
    apply residue (q:=stride D h) (d:=D+1) (t.sub fun _ s => s.1) (by omega) _ (fun _ s=> s.2)
    rw [Nat.mul_assoc, Nat.mul_comm h (stride D h)]
    change 8200*extent D h + stride D h ≤ 530000*period D h
    unfold extent;omega
  exact (a.plus b).lift fun v u =>
    (f v u).elim (fun x => .inl ⟨u,x⟩) (fun x => .inr ⟨u,x⟩)

theorem seat_cost (t : tight F U (extent D h)) (ph : 0<h)
    (f : ∀ v,U v → filtered D h (F.x v) ∨ filtered D h (F.y v)) :
    Few U (seatCost D h) := by
  let A (v : Nat) := U v ∧ filtered D h (F.x v)
  let B (v : Nat) := U v ∧ filtered D h (F.y v)
  have a := one_cost (U:=A) (t.sub fun _ s => s.1) ph (fun _ s => s.2)
  have g : tight F.rev B (extent D h) :=
    fun v u => ⟨(t v u.1).1, fun _ s => ((t v u.1).2 _ s.1).symm⟩
  have b := one_cost g ph (fun _ s=>s.2)
  exact (a.plus b).lift fun v u =>
    (f v u).elim (fun x => .inl ⟨u,x⟩) (fun x => .inr ⟨u,x⟩)

end Border

end
end PrefixETV.Terminal.Front.Scale

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

structure Cup (P : Space) where
  src : Nat
  dst : Nat
  A : Nat
  B : Nat
  a : Nat
  b : Nat
  start : At P src 1 A B
  finish : At P dst a b P.m
  whole : Long P src dst

namespace Cup
variable {X Y : Cup P}
def has (X : Cup P) (v : Nat) := X.src=v ∨ X.dst=v
def ready (X : Cup P) (hp : P.k=2) (w : Nat) :=
  Border.full (starts P hp) w X.src ∧ Border.full (ends P hp) w X.dst

def fitsAt (X : Cup P) (w s : Nat) :=
  X.A+w≤s ∧ X.a≤s+1 ∧ s<X.B ∧ s+w<X.b

theorem make (hp : P.k=2) (g : X.ready hp w) (suit : X.fitsAt w s) :
    ∃ p : Span P s, p.r.A=X.A ∧ p.f.b=X.b ∧ p.L=X.B ∧ p.a=X.a ∧
        X.B < p.r.L ∧ p.f.a < X.a := by
  obtain ⟨⟨u,⟨hu,tk⟩,l,h,r,⟨hr,tr⟩,i,j,k⟩,v,⟨hv,vb⟩,m,n,t,⟨ht,tb⟩,c,e,o⟩ := g
  dsimp [starts] at l h i j k
  dsimp [ends] at m n c e o
  obtain ⟨_,_,f,b⟩ := X.start
  obtain ⟨_,p,q,_⟩ := X.finish
  obtain ⟨l₁,l₂,l₃,l₄⟩ := suit
  have y : At P u 1 X.A (P.mark u 3) := ⟨hu,tk,by omega,rfl⟩
  have z : At P v (P.mark v 1) (P.mark v 2) P.m := ⟨hv,rfl,rfl,vb⟩
  have z' : At P t (P.mark t 1) (P.mark t 2) P.m := ⟨ht,rfl,rfl,tb⟩
  have := at_bds hp y
  have := at_bds hp z
  have := at_bds hp z'
  have := at_bds hp X.finish
  let R : Rgate P s := ⟨u,r,X.A,P.mark u 3,P.mark r 2,by omega,by omega,by omega,by omega,
    y,⟨hr,tr,rfl,by omega⟩⟩
  let F : Fgate P s := ⟨v,t,P.mark v 1,X.b,P.mark t 2,by omega,by omega,by omega,by omega,
       ⟨hv,rfl,by omega,vb⟩,⟨ht,by omega,rfl,tb⟩⟩
  let a : Span P s := ⟨X.src,X.dst,R,F,X.B,X.a,by dsimp [R];omega,by dsimp [F];omega,
       l₃,l₂,X.start,X.finish,X.whole⟩
  exact ⟨a,rfl,rfl,rfl,rfl,by dsimp [a,R];omega,by dsimp [a,F];omega⟩

theorem apart (hp : P.k=2) (be : Between P.N P.up)
    (hx : X.a≤X.A+1) (hy : Y.b≤Y.B+1)
    (g : X.ready hp w) (j : Y.ready hp w)
    (c : X.fitsAt w s) (d : Y.fitsAt w s)
    (x : X.A≤Y.A) (y : X.B≤Y.B) (u : X.a≤Y.a) (v : X.b≤Y.b) : False := by
  obtain ⟨p,_,_,_,_,_,_⟩ := make hp g c
  obtain ⟨q,_,_,_,_,_,_⟩ := make hp j d
  exact two_cups hp be p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
end Cup

structure Dart (P : Space) extends Cup P where
  i : Nat
  j : Nat
  up : Bool
  left : 1≤i
  valid : i<j
  right : j≤P.m
  pos : up=true → a≤A+1
  neg : up=false → b≤B+1

namespace Dart
def give (X : Dart P) := if X.up then X.i else X.j
def take (X : Dart P) := if X.up then X.j else X.i

def near (X : Dart P) (R : Nat) :=
   X.i≤X.A+R ∧ X.A≤X.i+R ∧ X.j≤X.B+R ∧ X.B≤X.j+R ∧
   X.i≤X.a+R ∧ X.a≤X.i+R ∧ X.j≤X.b+R ∧ X.b≤X.j+R

def light (X : Dart P) (D : Nat) :=
   X.i≤X.A+(D+1) ∧ X.A≤X.i+(D+1) ∧ X.j≤X.B+(D+1) ∧ X.B≤X.j+(D+1) ∧
   X.near (extent D 1)
def heavy (X : Dart P) (D h : Nat) :=
   X.near (extent D h) ∧ MarkPair D h X.give X.take
def cheap (X : Dart P) (D h : Nat) :=
   X.light D ∧ (thinDigit D h X.i ∨ thinDigit D h X.j)

theorem separate (hp : P.k=2) (be : Between P.N P.up) {X Y : Dart P}
    (hx : X.up=true) (hy : Y.up=false)
    (u : X.near R) (v : Y.near R)
    (g : X.ready hp w) (j : Y.ready hp w)
    (a : X.i+4*R≤Y.i) (b : X.j+4*R≤Y.j)
    (k : Y.i+2*R+2*w<X.j) : False := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := u
  obtain ⟨_,_,_,_,_,_,_,_⟩ := v
  exact Cup.apart hp be (X.pos hx) (Y.neg hy) g j (s:=Y.i+R+w)
    (by unfold Cup.fitsAt;omega) (by unfold Cup.fitsAt;omega)
    (by omega) (by omega) (by omega) (by omega)
end Dart

end
end PrefixETV.Terminal.Front.Scale

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

variable {hp : P.k=2} {inv : Bool} {f g : α → Dart P}

def board (hp : P.k=2) (inv : Bool) (f : α → Dart P) : Axis α P.m where
  x a := if inv then P.m+1-(f a).j else (f a).i
  y a := if inv then P.m+1-(f a).i else (f a).j
  ord a := by have := (f a).valid;split <;> omega
  top a := by have := (f a).left;have := (f a).right;split <;> omega
  ok w a := (f a).ready hp w

theorem dart_close (d : Dia A (board hp inv f).toPos r) (a : α) (s : A a)
    (b : α) (t : A b) :
    (f a).i ≤ (f b).i+r ∧ (f a).j ≤ (f b).j+r := by
  have u := (f a).valid
  have v := (f a).right
  have u := (f b).valid
  have v := (f b).right
  have j := d a s b t
  have k := d b t a s
  cases inv <;> dsimp [board] at j k <;> omega

theorem board_cross (hp : P.k=2) (be : Between P.N P.up)
    (a : ∀ x,(f x).up=(!inv) ∧ (f x).near R)
    (b : ∀ x,(g x).up=inv ∧ (g x).near R) :
    Axis.Cross (board hp inv f) (board hp inv g) R := by
  intro x y w u v l r t
  have ⟨px,k⟩ := a x
  have ⟨py,h⟩ := b y
  have := (f x).valid
  have := (f x).right
  have := (g y).valid
  have := (g y).right
  cases inv <;> dsimp [board] at l r t
  · exact Dart.separate hp be px py k h u v l r t
  exact Dart.separate hp be py px h k v u (by omega) (by omega) (by omega)

def supports (f : α → Dart P) (J : α → Nat → Prop) :=
   ∀ a v,(f a).toCup.has v → J a v

theorem pay_gate (hp : P.k=2) (inv : Bool) (pos : 0<R)
    (sup : supports f J) (u : ∀ a,(f a).near R) :
    Axis.Gate (board hp inv f) J R := by
  intro w r A d no
  let S (v : Nat) := ∃ a,A a ∧ (f a).src=v ∧ ¬Border.full (starts P hp) w v
  let E (v : Nat) := ∃ a,A a ∧ (f a).dst=v ∧ ¬Border.full (ends P hp) w v
  have t : Border.tight (starts P hp) S w := by
    rintro _ ⟨a,s,rfl,_⟩
    have ⟨l,j,o,p⟩ := (f a).start
    refine ⟨⟨l,j⟩,?_⟩
    rintro _ ⟨b,t,rfl,_⟩
    have ⟨_,_,g,k⟩ := (f b).start
    have h := dart_close d a s b t
    have ⟨_,_,_,_,_⟩ := u a
    have ⟨_,_,_,_,_⟩ := u b
    dsimp [starts];omega
  have e : Border.tight (ends P hp) E w := by
    rintro _ ⟨a,s,rfl,_⟩
    have ⟨l,o,p,j⟩ := (f a).finish
    refine ⟨⟨l,j⟩,?_⟩
    rintro _ ⟨b,t,rfl,_⟩
    have ⟨_,g,k,_⟩ := (f b).finish
    have h := dart_close d b t a s
    have ⟨_,_,_,_,_,_,_,_⟩ := u a
    have ⟨_,_,_,_,_,_,_,_⟩ := u b
    dsimp [ends];omega
  have l := Border.gate_missing t (by omega) (by rintro _ ⟨_,_,_,b⟩; exact b)
  have q := Border.gate_missing e (by omega) (by rintro _ ⟨_,_,_,b⟩; exact b)
  unfold Axis.gateCost
  rw [Nat.two_mul]
  refine ⟨_,l.plus q,?_⟩
  intro x y
  by_cases b : Border.full (starts P hp) w (f x).src
  · exact ⟨(f x).dst,.inr ⟨x,y,rfl,fun h => no x y ⟨b,h⟩⟩,sup x _ (.inr rfl)⟩
  exact ⟨(f x).src,.inl ⟨x,y,rfl,b⟩,sup x _ (.inl rfl)⟩

end
end PrefixETV.Terminal.Front.Scale

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

variable {hp : P.k=2} {inv : Bool} {f g : α → Dart P}
theorem pay_seat (hp : P.k=2) (inv : Bool) (ph : 0<h) (sup : supports f J)
    (u : ∀ a, A a → (f a).cheap D h) :
    Axis.Seat (board hp inv f) J (extent D h) (Border.seatCost D h) A := by
  intro B sub d
  let S (v : Nat) := ∃ a, B a ∧ (f a).src=v
  have t : Border.tight (starts P hp) S (extent D h) := by
    rintro _ ⟨a,s,rfl⟩
    have ⟨l,j,o,p⟩ := (f a).start
    refine ⟨⟨l,j⟩,?_⟩
    rintro _ ⟨b,t,rfl⟩
    have ⟨_,_,g,k⟩ := (f b).start
    have h₁ := dart_close d a s b t
    have ⟨⟨_,_,_,_,_⟩,_⟩ := u a (sub _ s)
    have ⟨⟨_,_,_,_,_⟩,_⟩ := u b (sub _ t)
    have ⟨_,_,_⟩ := size_order ph D
    dsimp [starts]
    unfold extent at *;omega
  have l := Border.seat_cost t ph (by
    rintro _ ⟨x,b,rfl⟩
    have ⟨_,_,e,w⟩ := (f x).start
    obtain ⟨⟨_,_,_,_,_⟩,p⟩ := u _ (sub _ b)
    dsimp [starts]
    exact p.elim (fun a => .inl (Border.halo a (by omega) (by omega)))
      (fun a => .inr (Border.halo a (by omega) (by omega))))
  exact ⟨_,l,fun a b => ⟨(f a).src,⟨a,b,rfl⟩,sup a _ (.inl rfl)⟩⟩

def cost (n m D h : Nat) := Axis.loopFee m (extent D h) n (Border.seatCost D h)

theorem ring (hp : P.k=2) (be : Between P.N P.up) (ph : 0<h)
    (bd : P.m≤tier (extent D h) n)
    {X Y Z : α → Dart P}
    (sx : supports X J) (sy : supports Y J) (sz : supports Z J)
    (ax : ∀ a, (X a).up=(!inv) ∧ (X a).near (extent D h))
    (ay : ∀ a, (Y a).up=inv ∧ (Y a).near (extent D h))
    (az : ∀ a, (Z a).up=(!inv) ∧ (Z a).near (extent D h))
    (p : Axis.Pattern (board hp inv X) (board hp inv Y) (board hp inv Z))
    (cheap : ∀ a, (X a).cheap D h ∨ (Y a).cheap D h) :
    Hit (fun _ => True) J (cost n P.m D h + cost n P.m D h) := by
  obtain ⟨_,_,_⟩ := size_order ph D
  have pos : 0<extent D h := by unfold extent;omega
  have g : Axis.Loop (board hp inv X) (board hp inv Y) (board hp inv Z) J (extent D h) n :=
    ⟨pos,bd,pay_gate hp inv pos sx (fun a => (ax a).2),
      pay_gate hp inv pos sy (fun a => (ay a).2),
      pay_gate hp inv pos sz (fun a => (az a).2),p,
      board_cross hp be ax ay, board_cross hp be az ay⟩
  exact Axis.pay g (fun a => (X a).cheap D h) (pay_seat hp inv ph sx (fun _ v=>v))
    (pay_seat hp inv ph sy (fun a v => (cheap a).resolve_left v))
#print axioms ring

end
end PrefixETV.Terminal.Front.Scale

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

namespace Dart
variable {X Y Z : Dart P}

def allowed (X : Dart P) (D l : Nat) :=
  X.light D ∨ ∃ e,e<l ∧ X.heavy D (2^e)

theorem distinct (X : Dart P) : X.give ≠ X.take := by
  have := X.valid
  unfold give take;split <;> omega

theorem forwards (X : Dart P) : X.give<X.take ↔ X.up=true := by
  have := X.valid
  unfold give take;cases X.up <;> simp <;> omega
theorem backwards (X : Dart P) : X.take<X.give ↔ X.up=false := by
  have := X.valid
  unfold give take;cases X.up <;> simp <;> omega

theorem height (q : X.light D) (p : 0<h) : X.near (extent D h) := by
  obtain ⟨a,b,c⟩ := size_order p D
  have e : extent D 1 ≤ extent D h := by
    change 64*((radix D*1)*1) ≤ 64*period D h
    rw [Nat.mul_one,Nat.mul_one];omega
  have ⟨_,_,_,_,t⟩ := q
  unfold near at *;omega

theorem broad (h : X.light D) : X.cheap D 1 := by
  refine ⟨h,.inl (.inl ?_)⟩
  change X.i % (stride D 1*1) < stride D 1
  rw [Nat.mul_one]
  exact Nat.mod_lt _ (by unfold stride radix;omega)

theorem fromGive (l : X.light D) (t : thinDigit D h X.give) : X.cheap D h := by
  unfold give at t;split at t
  · exact ⟨l,.inl t⟩
  exact ⟨l,.inr t⟩
theorem fromTake (l : X.light D) (t : thinDigit D h X.take) : X.cheap D h := by
  unfold take at t;split at t
  · exact ⟨l,.inr t⟩
  exact ⟨l,.inl t⟩

theorem exclusive (t : X.heavy D h) (q : Y.allowed D l) (e : X.take=Y.give) :
    Y.light D ∧ Y.cheap D h := by
  have ⟨_,_,b,_,k⟩ := t
  rw [e] at b k
  rcases q with y|⟨_,_,_,y,_⟩
  · exact ⟨y,fromGive y k⟩
  exact (b y).elim

theorem exclusive' (t : X.heavy D h) (q : Y.allowed D l) (e : X.give=Y.take) :
    Y.light D ∧ Y.cheap D h := by
  have ⟨_,b,_,k,_⟩ := t
  rw [e] at b k
  rcases q with y|⟨_,_,_,_,y,_⟩
  · exact ⟨y,fromTake y k⟩
  exact (y b).elim

theorem aligned (pl : 0<l) (x : X.allowed D l) (y : Y.allowed D l) (z : Z.allowed D l)
    (a : X.give=Y.take) (b : Z.take=Y.give) (c : X=Z ∨ X.take=Z.give) :
    ∃ i,i<l ∧ X.near (extent D (2^i)) ∧ Y.near (extent D (2^i)) ∧
             Z.near (extent D (2^i)) ∧ (X.cheap D (2^i) ∨ Y.cheap D (2^i)) := by
  rcases x with x|⟨i,v,u⟩
  · rcases y with y|⟨i,v,u⟩
    · rcases z with z|⟨i,v,u⟩
      · exact ⟨0,pl,height x (by decide),height y (by decide),height z (by decide),
          .inl (broad x)⟩
      have h : 0<2^i := Nat.pow_pos (by decide)
      exact ⟨i,v,height x h,height y h,u.1,.inr (fromGive y (b ▸ u.2.2.2.2))⟩
    have h : 0<2^i := Nat.pow_pos (by decide)
    obtain ⟨l',_⟩ := exclusive' u z b.symm
    exact ⟨i,v,height x h,u.1,height l' h,.inl (fromGive x (a.symm ▸ u.2.2.2.2))⟩
  have h : 0<2^i := Nat.pow_pos (by decide)
  obtain ⟨l',k⟩ := exclusive' u y a
  refine ⟨i,v,u.1,height l' h,?_,.inr k⟩
  rcases c with f|f
  · subst Z; exact u.1
  exact height (exclusive u z f).1 h
end Dart

end
end PrefixETV.Terminal.Front.Scale

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

structure Trio (P : Space) (D h : Nat) (inv : Bool) where
  X : Dart P
  Y : Dart P
  Z : Dart P
  vx : X.up=(!inv) ∧ X.near (extent D h)
  vy : Y.up=inv ∧ Y.near (extent D h)
  vz : Z.up=(!inv) ∧ Z.near (extent D h)
  p : X.give=Y.take
  q : Z.take=Y.give
  g : X=Z ∨ X.take=Z.give
  price : X.cheap D h ∨ Y.cheap D h

namespace Trio
variable {inv : Bool}
def key (a : Trio P D h inv) (v : Nat) :=
  a.X.toCup.has v ∨ a.Y.toCup.has v ∨ a.Z.toCup.has v

theorem ordered (hp : P.k=2) :
    Axis.Pattern (board hp inv (X (P:=P) (D:=D) (h:=h) (inv:=inv)))
      (board hp inv Y) (board hp inv Z) := by
  intro a
  have ⟨i,_,_⟩ := a.X.start
  have ⟨x,_⟩ := a.vx
  have ⟨y,_⟩ := a.vy
  have ⟨z,_⟩ := a.vz
  have u := a.p
  have v := a.q
  have g : a.X.take=a.Z.give ∨ (a.X.i=a.Z.i ∧ a.X.j=a.Z.j) :=
    a.g.elim (fun l=>.inr ⟨congrArg Dart.i l,congrArg Dart.j l⟩) Or.inl
  have := a.X.valid
  have := a.X.right
  have := a.Y.valid
  have := a.Y.right
  have := a.Z.valid
  have := a.Z.right
  cases inv <;> simp [Dart.give,Dart.take,x,y,z] at u v g <;>
    dsimp [board,Axis.meet] <;> omega

theorem paid (hp : P.k=2) (be : Between P.N P.up) (ph : 0<h)
    (bd : P.m≤tier (extent D h) n) (inv : Bool) :
    Hit (fun _ => True) (key (P:=P) (D:=D) (h:=h) (inv:=inv))
      (cost n P.m D h + cost n P.m D h) := by
  exact ring hp be ph bd (X:=X) (Y:=Y) (Z:=Z)
    (fun _ _ u => .inl u) (fun _ _ u => .inr (.inl u)) (fun _ _ u => .inr (.inr u))
    vx vy vz (ordered hp) price

def cover (P : Space) (D l : Nat) (F : Pred) :=
  ∀ (X Y Z : Dart P), X.allowed D l → Y.allowed D l → Z.allowed D l →
    X.up=(!Y.up) → Z.up=(!Y.up) → X.give=Y.take → Z.take=Y.give →
    X=Z ∨ X.take=Z.give →
    ∃ v, F v ∧ (X.toCup.has v ∨ Y.toCup.has v ∨ Z.toCup.has v)

def protects (P : Space) (D i : Nat) (F : Pred) :=
  ∀ (inv : Bool) (x : Trio P D (2^i) inv), ∃ v,F v ∧ x.key v

def bill (m D : Nat) (nc : Nat → Nat) (i : Nat) :=
    4*cost (nc i) m D (2^i)

theorem combine (hp : P.k=2) (be : Between P.N P.up) (nc : Nat → Nat)
    (bd : ∀ i,i<l → P.m≤tier (extent D (2^i)) (nc i)) :
    ∃ F, Few F (Hit.total (bill P.m D nc) l) ∧ ∀ i,i<l → protects P D i F := by
  induction l with
  | zero => exact ⟨fun _=>False,by
      intro X _ b;cases X with
      | nil => exact Nat.zero_le _
      | cons a L => exact False.elim (b _ List.mem_cons_self),by intros;omega⟩
  | succ l ih =>
    obtain ⟨T,u,e⟩ := ih fun i v => bd _ (by omega)
    obtain ⟨A,k,a⟩ := paid hp be (Nat.pow_pos (by decide)) (bd l (by omega)) false
    obtain ⟨B,r,b⟩ := paid hp be (Nat.pow_pos (by decide)) (bd l (by omega)) true
    have g : Few (fun v => A v ∨ B v) (bill P.m D nc l) := by
      have t := k.plus r
      intro L s q;have := t L s q;unfold bill;omega
    refine ⟨_,u.plus g,?_⟩
    intro i lt inv x
    by_cases o : i=l
    · subst i
      cases inv
      · obtain ⟨v,p,q⟩ := a x trivial
        exact ⟨v,.inr (.inl p),q⟩
      · obtain ⟨v,p,q⟩ := b x trivial
        exact ⟨v,.inr (.inr p),q⟩
    obtain ⟨v,p,q⟩ := e i (by omega) inv x
    exact ⟨v,.inl p,q⟩

theorem paid_all (hp : P.k=2) (be : Between P.N P.up) (pl : 0<l)
    (nc : Nat → Nat) (bd : ∀ i,i<l → P.m≤tier (extent D (2^i)) (nc i)) :
    ∃ F, Few F (Hit.total (bill P.m D nc) l) ∧ cover P D l F := by
  obtain ⟨F,t,e⟩ := combine hp be nc bd
  refine ⟨F,t,?_⟩
  intro X Y Z x y z a b u v j
  obtain ⟨i,lt,i₁,i₂,i₃,k⟩ := Dart.aligned pl x y z u v j
  exact e i lt Y.up ⟨X,Y,Z,⟨a,i₁⟩,⟨rfl,i₂⟩,⟨b,i₃⟩,u,v,j,k⟩

#print axioms paid_all
end Trio

end
end PrefixETV.Terminal.Front.Scale

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

variable {F : Pred} {X Y Z : Dart P}
def live (F : Pred) (X : Cup P) := ∀ v,F v → ¬X.has v
def ask (P : Space) (D l H : Nat) (F : Pred) (a b : Nat) :=
  a%H ≠ 0 ∧ (b%H=0 ∨ ∃ X : Dart P,
    X.allowed D l ∧ live F X.toCup ∧ X.give=a ∧ X.take=b)

theorem preference (P : Space) (D l H : Nat) (F : Pred) : prefer H (ask P D l H F) :=
  fun _ _ p q => ⟨p,.inl q⟩

theorem no_loop (f : Trio.cover P D l F)
    (x : X.allowed D l) (y : Y.allowed D l) (z : Z.allowed D l)
    (u : live F X.toCup) (v : live F Y.toCup) (w : live F Z.toCup)
    (a : X.up=(!Y.up)) (b : Z.up=(!Y.up))
    (p : X.give=Y.take) (q : Z.take=Y.give) (g : X=Z ∨ X.take=Z.give) : False := by
  obtain ⟨i,h,t⟩ := f X Y Z x y z a b p q g
  exact t.elim (u i h) (fun s => s.elim (v i h) (w i h))

theorem no_pair (f : Trio.cover P D l F)
    (x : X.allowed D l) (y : Y.allowed D l)
    (u : live F X.toCup) (v : live F Y.toCup)
    (p : X.give=Y.take) (q : X.take=Y.give) : False := by
  have e : X.up=(!Y.up) := by
    rcases Nat.lt_or_gt_of_ne X.distinct with h|h
    · rw [X.forwards.mp h,Y.backwards.mp (by omega)];rfl
    rw [X.backwards.mp h,Y.forwards.mp (by omega)];rfl
  exact no_loop f x y x u v u e e p q (.inl rfl)

theorem no_triangle (f : Trio.cover P D l F)
    (x : X.allowed D l) (y : Y.allowed D l) (z : Z.allowed D l)
    (u : live F X.toCup) (v : live F Y.toCup) (w : live F Z.toCup)
    (a : X.take=Y.give) (b : Y.take=Z.give) (c : Z.take=X.give) : False := by
  have p := no_loop f x z y u w v
  have q := no_loop f y x z v u w
  have r := no_loop f z y x w v u
  have ⟨i₁,i₂⟩ := X.forwards
  have ⟨j₁,j₂⟩ := Y.forwards
  have ⟨k₁,k₂⟩ := Z.forwards
  have u₁ := X.backwards.mpr
  have v₁ := Y.backwards.mpr
  have w₁ := Z.backwards.mpr
  cases ex : X.up <;> cases ey : Y.up <;> cases ez : Z.up
  · have := u₁ ex;have := v₁ ey;have := w₁ ez;omega
  · exact p (by rw [ex,ez];rfl) (by rw [ey,ez];rfl) c.symm b (.inr a)
  · exact r (by rw [ez,ey];rfl) (by rw [ex,ey];rfl) b.symm a (.inr c)
  · exact q (by rw [ey,ex];rfl) (by rw [ez,ex];rfl) a.symm c (.inr b)
  · exact q (by rw [ey,ex];rfl) (by rw [ez,ex];rfl) a.symm c (.inr b)
  · exact r (by rw [ez,ey];rfl) (by rw [ex,ey];rfl) b.symm a (.inr c)
  · exact p (by rw [ex,ez];rfl) (by rw [ey,ez];rfl) c.symm b (.inr a)
  have := i₂ ex;have := j₂ ey;have := k₂ ez;omega

theorem safe (f : Trio.cover P D l F) (H : Nat) : Safe (ask P D l H F) := by
  constructor
  · intro a h
    obtain ⟨W,_,_,p,q⟩ := h.2.resolve_left h.1
    exact W.distinct (p.trans q.symm)
  · intro a b r s
    obtain ⟨X,x,u,_,_⟩ := r.2.resolve_left s.1
    obtain ⟨Y,y,v,_,_⟩ := s.2.resolve_left r.1
    exact no_pair f x y u v (by omega) (by omega)
  · intro a b c r s t
    obtain ⟨X,x,u,_,_⟩ := r.2.resolve_left s.1
    obtain ⟨Y,y,v,_,_⟩ := s.2.resolve_left t.1
    obtain ⟨Z,z,w,_,_⟩ := t.2.resolve_left r.1
    exact no_triangle f x y z u v w (by omega) (by omega) (by omega)

#print axioms safe

end
end PrefixETV.Terminal.Front.Scale

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

variable {G : Nat → Nat → Prop} {V : List Nat} {p : Nat}

def guarded (G : Nat → Nat → Prop) (M t D : Nat) :=
 ∀ i, i+t≤M+1 → M+1≤i+t+D → G i t

theorem barrier (b : guarded G (P.mark w 2+P.mark w 3) t D)
    (r : Trip P V G w v i p q) :
    p+q ≤ P.mark w 2+P.mark w 3 ∧
    (P.mark w 2+P.mark w 3≤p+q+D →
      (P.mark w 2<t → P.mark w 3<t → p<t ∧ q<t) ∧
      (P.mark w 2<t → p<t ∨ q<t)) := by
  induction r with
  | start _ _ => omega
  | go _ _ _ _ _ _ _ ih | swap _ _ _ ih => exact ih
  | downL _ _ ih | downR _ _ ih => omega
  | @giveL x i p q _ _ _ e ih =>
    by_cases l : q+1=t
    · subst t
      have n : P.mark w 2+P.mark w 3>p+q+1+D := by
        apply Nat.lt_of_not_le;intro s
        exact e (b (p+1) (by omega) (by omega))
      omega
    omega
  | @giveR x i p q _ _ _ e ih =>
    by_cases l : p+1=t
    · subst t
      have n : P.mark w 2+P.mark w 3>p+q+1+D := by
        apply Nat.lt_of_not_le;intro s
        exact e (b (q+1) (by omega) (by omega))
      omega
    omega

theorem expand (D h : Nat) : period D (h*2)=4*period D h := by
  unfold period stride
  rw [← Nat.mul_assoc (radix D) h 2, ← Nat.mul_assoc _ h 2,
      Nat.mul_assoc (radix D*h) 2 h, Nat.mul_comm 2 h, ←Nat.mul_assoc (radix D*h) h 2]
  omega

theorem period_index (big : 12*period D 1≤x) (bound : x<12*period D (2^l)) :
    ∃ e,e<l ∧ 12*period D (2^e)≤x ∧ x<48*period D (2^e) := by
  induction l with
  | zero => rw [Nat.pow_zero] at bound;omega
  | succ l ih =>
    by_cases k : x<12*period D (2^l)
    · obtain ⟨e,v,j⟩ := ih k;exact ⟨e,by omega,j⟩
    rw [Nat.pow_succ,expand] at bound
    exact ⟨l,by omega,by omega,by omega⟩

structure Spec (D H l : Nat) where
  d : 1≤D
  pos : 0<l
  wall : 2*(D+1)≤H
  stop : H≤12*period D (2^l)

def signal (D l a b x t : Nat) :=
  (t=1 ∧ x<12*period D 1) ∨
  (∃ e,e<l ∧ 12*period D (2^e)≤x ∧ x<48*period D (2^e) ∧
      ∀ u,u≤a+1-t → a+1-t≤u+D → MarkPair D (2^e) u (b+t))

theorem time (par : Spec D H l) (ok : D<a%H) (px : 1≤x) (xa : x≤a) (xw : x<H) (b : Nat) :
    ∃ t, 1≤t ∧ t≤x ∧ (t=1 ∨ 4*t≤x) ∧ D<(a+1-t)%H ∧ signal D l a b x t := by
  by_cases e : x<12*period D 1
  · exact ⟨1,by decide,px,.inl rfl,by simpa using ok,.inl ⟨rfl,e⟩⟩
  obtain ⟨i,z,g,k⟩ := period_index (Nat.le_of_not_lt e) (l:=l)
    (Nat.lt_of_lt_of_le xw par.stop)
  obtain ⟨t,p,q,r,u⟩ := choose_step (h:=2^i) (D:=D) (a:=a) (H:=H)
    (Nat.pow_pos (by decide)) (by omega) (by omega) b
  exact ⟨t,p,by omega,.inr (by omega),r.1,.inr ⟨i,z,g,k,u⟩⟩

end
end PrefixETV.Terminal.Front.Scale

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

namespace Cup
variable {X : Cup P} {F : Pred}
def radius (X : Cup P) (d : Nat) :=
  X.A ≤ X.a+d ∧ X.a ≤ X.A+d ∧ X.B ≤ X.b+d ∧ X.b ≤ X.B+d

theorem pin {Y : Dart P} (g : signal D l a b x t) (e : Y.take=b+t)
    (u : Y.give ≤ a+1-t) (v : a+1-t ≤ Y.give+D)
    (i : Y.i ≤ Y.A+t+D) (j : Y.A ≤ Y.i+t+D)
    (k : Y.j ≤ Y.B+t+D) (q : Y.B ≤ Y.j+t+D)
    (p : Y.toCup.radius (x+D+1)) (st : t=1 ∨ 4*t≤x) :
    Y.allowed D l := by
  obtain ⟨_,_,_,_⟩ := p
  rcases g with ⟨f,z⟩|⟨e₁,h₁,_,h₂,h₃⟩
  · have r : period D 1=32*(D+1) := by simp [period,stride,radix]
    apply Or.inl
    unfold Dart.light Dart.near extent;omega
  refine Or.inr ⟨e₁,h₁,?_,e.symm ▸ h₃ Y.give u v⟩
  have ⟨_,_,_⟩ := size_order (Nat.pow_pos (by decide : 0<2) (n:=e₁)) D
  unfold Dart.near extent;omega

def flat (X : Cup P) (D : Nat) := X.a+X.b ≤ X.A+X.B+2 ∧ X.A+X.B+2 ≤ X.a+X.b+D

theorem right_up (hp : P.k=2) (par : Spec D H l)
    (lc : live F X) (ft : X.flat D) (gd : guard D H X.A X.B)
    (gap : X.A+100*(D+1)<X.B)
    (g : X.B+1<X.b) (u : X.b≤X.B+H) :
    ∃ s, X.B<s ∧ s<X.b ∧ guarded (ask P D l H F) (X.A+X.B) s D := by
  have := at_bds hp X.start
  have := at_bds hp X.finish
  obtain ⟨_,_⟩ := ft
  let x := X.b-1-X.B
  have e : x+1+X.B=X.b := by unfold x;omega
  obtain ⟨t,p,q,k,r,z⟩ := time par gd.1 (x:=x) (by omega) (by omega) (by omega) X.B
  refine ⟨X.B+t,by omega,by omega,?_⟩
  intro i y w
  have a : i≤X.A+1-t := by omega
  have b : X.A+1-t≤i+D := by omega
  have m := mod_down a b r
  refine ⟨m,.inr ?_⟩
  have := Nat.mod_le i H
  let Y : Dart P := ⟨X,i,X.B+t,true,by omega,by omega,by omega,by intros;omega,by simp⟩
  refine ⟨Y,?_,lc,rfl,rfl⟩
  exact pin (Y:=Y) z rfl a b (by dsimp [Y];omega) (by dsimp [Y];omega)
    (by dsimp [Y];omega) (by dsimp [Y];omega) (by dsimp [Y,radius];omega) k

theorem left_up (hp : P.k=2) (par : Spec D H l)
    (lc : live F X) (ft : X.flat D) (gd : guard D H X.A X.B)
    (gap : X.A+100*(D+1)<X.B)
    (g : X.A+1<X.a) (u : X.a≤X.A+H) :
    ∃ s, X.A<s ∧ s<X.a ∧ guarded (ask P D l H F) (X.A+X.B) s D := by
  have := at_bds hp X.start
  have := at_bds hp X.finish
  obtain ⟨_,_⟩ := ft
  let x := X.a-1-X.A
  have e : x+1+X.A=X.a := by unfold x;omega
  obtain ⟨t,p,q,k,r,z⟩ := time par gd.2.1 (x:=x) (by omega) (by omega) (by omega) X.A
  refine ⟨X.A+t,by omega,by omega,?_⟩
  intro j y w
  have a : j≤X.B+1-t := by omega
  have b : X.B+1-t≤j+D := by omega
  have m := mod_down a b r
  refine ⟨m,.inr ?_⟩
  let Y : Dart P := ⟨X,X.A+t,j,false,by omega,by omega,by omega,by simp,by intros;omega⟩
  refine ⟨Y,?_,lc,rfl,rfl⟩
  exact pin (Y:=Y) z rfl a b (by dsimp [Y];omega) (by dsimp [Y];omega)
    (by dsimp [Y];omega) (by dsimp [Y];omega) (by dsimp [Y,radius];omega) k

end Cup

end
end PrefixETV.Terminal.Front.Scale

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

variable {X : Cup P} {F : Pred} {V : List Nat}

theorem flat_pair (hp : P.k=2) (paid : Trio.cover P D l F)
    (lc : live F X) (ft : X.flat D) (gap : X.A+100*(D+1)<X.B)
    (p : X.a≤X.A+1) (q : X.b≤X.B+1) : False := by
  have := at_bds hp X.start
  have ⟨_,_⟩ := ft
  let Y : Dart P := ⟨X,X.A,X.B,true,by omega,by omega,by omega,fun _=>p,by simp⟩
  let Z : Dart P := ⟨X,X.A,X.B,false,by omega,by omega,by omega,by simp,fun _=>q⟩
  have a : Y.allowed D l := .inl (by
    dsimp [Dart.light,Dart.near,Y,extent,period,stride,radix];omega)
  have b : Z.allowed D l := .inl (by
    dsimp [Dart.light,Dart.near,Z,extent,period,stride,radix];omega)
  exact no_pair paid a b lc lc rfl rfl

theorem end_big (hp : P.k=2) (par : Spec D H l) (paid : Trio.cover P D l F)
    (bd : ∀ v∈V,v<P.N) (clear : ∀ v∈V, ¬F v)
    (keep : ∀ v∈V, P.mark v 1=1 → P.mark v 2+100*(D+1)<P.mark v 3 ∧
      guard D H (P.mark v 2) (P.mark v 3))
    (e : finalPair P V (ask P D l H F) w v) :
    P.mark v 1 + P.mark v 2 + D < P.mark w 2 + P.mark w 3 + 2 := by
  apply Nat.lt_of_not_le;intro bad
  obtain ⟨a,b,p,q,k⟩ := e.run
  let X : Cup P := ⟨w,v,P.mark w 2,P.mark w 3,P.mark v 1,P.mark v 2,
    ⟨bd _ a,p,rfl,rfl⟩,⟨bd _ b,rfl,rfl,q⟩,k⟩
  have lc : live F X := by
    intro i s t
    rcases t with u|u
    · exact clear i (u ▸ (show X.src ∈ V from a)) s
    exact clear i (u ▸ (show X.dst ∈ V from b)) s
  have ⟨l₀,c⟩ := keep _ a p
  have ht := par.wall
  have ht' : 0<H := by omega
  have j : X.A≤X.B := by dsimp [X];omega
  have ⟨lo,low,high,_,_⟩ := e.2.target j ht' (preference P D l H F) c
  have ⟨av,ab,_,_⟩ := at_bds hp X.finish
  dsimp [X] at av ab
  have hi : P.mark w 2+P.mark w 3 ≤ P.mark v 1-1+(P.mark v 2-1)+D := by omega
  have ft : X.flat D := by dsimp [Cup.flat,X];omega
  have i := low hi
  have z := high hi
  have := wall_prop ht' (P.mark w 2)
  have := wall_prop ht' (P.mark w 3)
  have g : X.A+100*(D+1)<X.B := l₀
  have l : X.a≤X.A+1 := by
    apply Nat.le_of_not_lt;intro u
    obtain ⟨s,r,t,h⟩ := Cup.left_up hp par lc ft c g u (by dsimp [X];omega)
    have y := ((barrier h e.2).2 hi).2 r
    dsimp [X] at t;omega
  have r : X.b≤X.B+1 := by
    apply Nat.le_of_not_lt;intro u
    obtain ⟨s,r,t,h⟩ := Cup.right_up hp par lc ft c g u (by dsimp [X];omega)
    have y := ((barrier h e.2).2 hi).1 (Nat.lt_of_le_of_lt j r) r
    dsimp [X] at t;omega
  exact flat_pair hp paid lc ft g l r

#print axioms end_big

end
end PrefixETV.Terminal.Front.Scale

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

structure Plan (m D H l : Nat) (nc : Nat → Nat) extends Spec D H l where
  bd : ∀ i,i<l → m≤tier (extent D (2^i)) (nc i)

def fee (m D H l : Nat) (nc : Nat → Nat) :=
  Hit.total (Trio.bill m D nc) l + (m*(6*(20*(D+1))+1)+3*(m*((D+1)*parts m H)))

variable {nc : Nat → Nat} {V : List Nat}

theorem get_long (h : P.k=2) (be : Between P.N P.up)
    (pm : Plan P.m D H l nc)
    (bd : ∀ v∈V,v<P.N) (lt : V.Pairwise (· < ·))
    (count : choose (P.m+1) 3 + fee P.m D H l nc < V.length) :
    ∃ w∈V, ∃ v∈V, P.mark w 1=1 ∧ P.mark v 3=P.m ∧ Chain P V w v 3 (P.m-1) ∧
      P.mark v 1 + P.mark v 2 + D < P.mark w 2 + P.mark w 3 + 2 := by
  obtain ⟨F,fe,paid⟩ := Trio.paid_all h be pm.pos nc pm.bd
  have p := pm.wall
  let T (v : Nat) := F v ∨ (narrowStart P (20*(D+1)) v ∨
     ((starts P h).good v ∧ ¬guard D H ((starts P h).x v) ((starts P h).y v)))
  have a : Few T (fee P.m D H l nc) :=
    fe.plus ((narrowFew h _).plus ((starts P h).noguard (by omega) _))
  let U := takeNat V (fun v => ¬T v)
  have e : ∀ v∈U,v∈V ∧ ¬T v := fun _ q => in_take.mp q
  have clear : ∀ v∈U, ¬F v := fun v k t => (e _ k).2 (.inl t)
  have keep : ∀ v∈U, P.mark v 1=1 → P.mark v 2 + 100*(D+1) < P.mark v 3 ∧
      guard D H (P.mark v 2) (P.mark v 3) := by
    intro v k r
    have ⟨j,q⟩ := e _ k
    constructor
    · exact Nat.lt_of_not_le (fun g => q (.inr (.inl ⟨bd _ j,r,by omega⟩)))
    exact Classical.byContradiction (fun g => q (.inr (.inr ⟨⟨bd _ j,r⟩,g⟩)))
  have t : (takeNat V T).length + U.length = V.length := take_length V T
  have := a (takeNat V T) (lt.filter _) (fun _ q=> (in_take.mp q).2)
  have u : ∀ v∈U,v<P.N := fun _ q=> bd _ (e _ q).1
  apply Classical.byContradiction;intro bad
  apply Nat.not_le.mpr (by omega : choose (P.m+1) 3 < U.length)
  apply compress h (safe paid H) u (lt.filter _)
  intro w v r
  obtain ⟨j,k,s,_,_,_,W⟩ := r.2.chain
  rw [r.1] at W
  obtain ⟨L,g,o,mem,i,q,z⟩ := W
  exact bad ⟨w,(e _ j).1,v,(e _ k).1,s,r.1,
    ⟨L,g,o,fun a b => (e _ (mem a b)).1,i,q,z⟩,end_big h pm.toSpec paid u clear keep r⟩

def need (N m D H l : Nat) (nc : Nat → Nat) := N-(choose (m+1) 3 + fee m D H l nc)

theorem avoid_small {z : Sign} (h : P.k=2) (be : Between P.N P.up)
    (r : rise P z) (pm : Plan P.m D H l nc)
    (A : Pred) (small : mass P.N A < need P.N P.m D H l nc) :
    ∃ T, deep z P.N P.m D P.mark T ∧ ∀ i,i<P.m → ¬A (T i) := by
  let Q := takeNat (List.range P.N) (fun v => ¬A v)
  have b : ∀ v∈Q,v<P.N ∧ ¬A v := by
    intro v l
    have t := in_take.mp l
    exact ⟨List.mem_range.mp t.1,t.2⟩
  have lc : mass P.N A + Q.length=P.N := by
    change (takeNat _ _).length + (takeNat _ _).length = _
    rw [take_length,List.length_range]
  have v : choose (P.m+1) 3 + fee P.m D H l nc < Q.length := by unfold need at small;omega
  obtain ⟨w,_,u,_,a,c,⟨T,j,k,d,e,f,_⟩,t⟩ :=
    get_long h be pm (fun _ q => (b _ q).1) (List.pairwise_lt_range.filter _) v
  have bd : ∀ i, i<P.m → T i<P.N := fun i l => (b _ (d i (by omega))).1
  refine ⟨T,⟨bd,fun i lt => e i (by omega),?_,by rw [j,a],by rw [k,c],by rw [j,k];exact t⟩,
    fun i lt => (b _ (d i (by omega))).2⟩
  intro i lt
  exact r (e i (by omega)) (e (i+1) (by omega)) (bd (i+2) lt) (f i (by omega))

theorem many_deep {z : Sign} (h : P.k=2) (be : Between P.N P.up)
    (r : rise P z) (pm : Plan P.m D H l nc) :
    Matching (mate z P.N P.m D P.mark) (need P.N P.m D H l nc) ∧
    ∀ i,i<P.m → need P.N P.m D H l nc ≤ mass P.N (atSlot z P.N P.m D P.mark i) := by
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
    (ap : Separate z N (m-1) 3) (pm : Plan m D H l nc) :
    Matching (mate z N m D (marks z m)) (need N m D H l nc) ∧
    ∀ i,i<m → need N m D H l nc ≤ mass N (atSlot z N m D (marks z m) i) := by
  apply many_deep (P:=input h sm cup cap ap) rfl _ _ pm
  · exact between_rank h (by change 1 ≤ m-1;omega)
  exact fun x y b a c d e => step_rev
      (range_rank (by decide : 1≤3)) (growth_rank (four_flip h) (by decide) cap) a c d e

#print axioms sign_drop

end
end PrefixETV.Terminal.Front.Scale

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

theorem cap_sum {f : Nat → Nat} (lim : ∀ i,i<n → f i ≤ k) :
    Hit.total f n ≤ n*k := by
  induction n with
  | zero => simp [Hit.total]
  | succ n ih =>
    rw [Hit.total,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i t => lim i (by omega))) (lim n (by omega))

theorem strip_cap (lim : w≤4096*m) (small : k ≤ w*c) :
    strips m w*k ≤ 4097*(m*c) := by
  have l : strips m w*w ≤ 4097*m := by
    unfold strips
    rw [Nat.succ_mul]
    have f := Nat.div_mul_le_self m w
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left _ small)
    (by rw [← Nat.mul_assoc,← Nat.mul_assoc];exact Nat.mul_le_mul_right _ l)

theorem trim_cap (lim : w≤L) (small : k ≤ w*c) :
    trim (s*L) w*k ≤ (s+3)*(L*c) := by
  have l : trim (s*L) w*w ≤ (s+3)*L := by
    unfold trim
    rw [Nat.add_mul,Nat.add_mul]
    have f := Nat.div_mul_le_self (s*L) w
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left _ small)
    (by rw [← Nat.mul_assoc,← Nat.mul_assoc];exact Nat.mul_le_mul_right _ l)

def cuts (m R n : Nat) := ∀ i,i<n → tier R i ≤ m

namespace Axis

theorem fix_gate (pw : 0<w) (pos : 1≤s) :
    gateCost w ≤ w*(200000000*s) := by
  have u := Nat.mul_le_mul_left (200000000*w) pos
  rw [Nat.mul_one] at u
  have : gateCost w ≤ 200000000*w := by unfold gateCost;omega
  simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.le_trans this u

theorem fix_first (p : 0<R) (pos : 1≤s) (bd : cuts m R n) :
    firstFee m R n ≤ n*(1000000000000*(m*s)) := by
  apply cap_sum
  intro i u
  have t := bd i u
  have b := strip_cap (by omega : tier R i ≤ 4096*m) (fix_gate (tier_pos p i) pos)
  rw [Nat.mul_left_comm m 200000000] at b
  omega

theorem one_near (lim : L≤m) (p : w≤L) (small : k≤w*c) :
    strips m L * (trim (2*(65*L)) w*(100*k)) ≤ 60000000*(m*c) := by
  have s : (trim (2*(65*L)) w*(100*k)) ≤ L*(13300*c) := by
    have b := trim_cap (s:=130) p small
    rw [show 2*(65*L)=130*L by omega,Nat.mul_left_comm _ 100,Nat.mul_left_comm L 13300]
    omega
  have z := strip_cap (by omega : L≤4096*m) s
  rw [Nat.mul_left_comm m 13300] at z
  omega

theorem fix_near (bd : cuts m R n) (lim : w≤4096*m) (small : k≤w*c) :
    nearFee m R n w k ≤ (n+1)*(60000000*(m*c)) := by
  rw [Nat.succ_mul n,nearFee,Nat.add_comm]
  apply Nat.add_le_add
  · apply cap_sum
    intro i u
    dsimp only
    split
    · exact one_near (bd i u) (by omega) small
    exact Nat.zero_le _
  have b := strip_cap lim small
  omega

theorem fix_either (bd : cuts m R n) (lim : w≤4096*m) (small : k≤w*c) :
    eitherFee m R n w k ≤ (n+1)*(70000000*(m*c)) := by
  have b := strip_cap lim small
  have f := fix_near bd lim small
  unfold eitherFee
  rw [Nat.succ_mul,Nat.mul_left_comm n 70000000]
  rw [Nat.succ_mul,Nat.mul_left_comm n 60000000] at f
  omega
end Axis

end
end PrefixETV.Terminal.Front.Scale

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

theorem str (ph : 0<h) (D : Nat) :
    1≤stride D h ∧ 1≤extent D h := by
  have ⟨x,y,z⟩ := size_order ph D
  unfold extent
  omega

theorem sparse_price (pos : 0<h) (D : Nat) :
    Border.seatCost D h ≤ extent D h*(100000000000*stride D h) := by
  have ⟨x,y,_⟩ := size_order pos D
  have p : stride D h + 2*(D+1) ≤ 3*stride D h := by omega
  have q : h*(radix D + 2*(D+1)) ≤ 3*stride D h := by
    have g := Nat.mul_le_mul_right h (show radix D + 2*(D+1) ≤ 3*radix D by omega)
    rw [Nat.mul_comm h,Nat.mul_assoc 3] at *
    exact g
  have u := (str pos D).2
  have w : 8300*extent D h + 1 ≤ 8301*extent D h := by omega
  have z := Nat.mul_le_mul p w
  have t := Nat.mul_le_mul q w
  rw [Nat.mul_mul_mul_comm, Nat.mul_comm (stride D h)] at z
  rw [Nat.mul_mul_mul_comm 3, Nat.mul_comm (stride D h),Nat.mul_assoc h] at t
  unfold Border.seatCost Border.oneCost Border.residueCost
  rw [Nat.mul_assoc 530000 h,Nat.mul_left_comm (extent D h) 100000000000]
  omega

namespace Axis

theorem local_price (lim : R≤w) (small : k≤R*(100000000000*s)) :
    localFee R w k ≤ w*(2000000000000000000000*s) := by
  have b := trim_cap (s:=16386) lim small
  rw [Nat.mul_left_comm w 100000000000] at b
  unfold localFee
  rw [show 2*(8193*w)=16386*w by omega,Nat.mul_left_comm _ 100,
      Nat.mul_left_comm w 2000000000000000000000]
  omega

theorem fix_band (pw : 0<w) (pos : 1≤s) (bd : cuts m R n)
    (lim : w≤4096*m) (wr : R≤w) (small : k≤R*(100000000000*s)) :
    bandFee m R n w k ≤ (n+1)*(150000000000000000000000000000*(m*s)) := by
  have b := fix_near bd lim (fix_gate pw pos)
  have z := fix_either bd lim (local_price wr small)
  rw [Nat.mul_left_comm m 200000000, ←Nat.mul_assoc 60000000,
      Nat.mul_left_comm (n+1)] at b
  rw [Nat.mul_left_comm m 2000000000000000000000, ←Nat.mul_assoc 70000000,
      Nat.mul_left_comm (n+1)] at z
  unfold bandFee
  rw [Nat.mul_left_comm (n+1)]
  omega

theorem fix_loop (p : 0<R) (pos : 1≤s) (bd : cuts m R n)
    (lim : R≤4096*m) (small : k≤R*(100000000000*s)) :
    loopFee m R n k ≤ (n+1)*((n+1)*(160000000000000000000000000000*(m*s))) := by
  have f := fix_first p pos bd
  have z := fix_either bd lim small
  have b : Hit.total (fun i => bandFee m R n (tier R i) k) n ≤
      n*((n+1)*(150000000000000000000000000000*(m*s))) := by
    apply cap_sum
    intro i u
    exact fix_band (tier_pos p _) pos bd (by have := bd _ u;omega) (tier_ge _ _) small
  rw [Nat.mul_left_comm n] at f
  rw [Nat.mul_left_comm m 100000000000, ←Nat.mul_assoc 70000000,
      Nat.mul_left_comm (n+1),Nat.succ_mul n] at z
  rw [Nat.mul_left_comm (n+1),Nat.mul_left_comm n (150000000000000000000000000000)] at b
  have ex : (n+1)*(m*s) = n*(m*s)+m*s := Nat.succ_mul n (m*s)
  unfold loopFee
  rw [Nat.succ_mul n, Nat.mul_left_comm (n+1),Nat.mul_left_comm n (160000000000000000000000000000)]
  omega

end Axis

end
end PrefixETV.Terminal.Front.Scale

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

theorem dyadic_total {f : Nat → Nat} (g : ∀ i,i<l → f i ≤ k*2^i) :
    Hit.total f l ≤ k*2^l := by
  induction l with
  | zero => simp [Hit.total]
  | succ l ih =>
    rw [Hit.total,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]
    exact Nat.add_le_add (ih (fun i u=> g i (by omega))) (g l (by omega))

theorem cumulative {nc : Nat → Nat}
    (r : ∀ i,i<l → extent D (2^i)≤4096*m)
    (u : ∀ i,i<l → cuts m (extent D (2^i)) (nc i))
    (bound : ∀ i,i<l → nc i≤t) :
    Hit.total (Trio.bill m D nc) l ≤
    21000000000000000000000000000000*(m*(D+1)*(t+1)^2)*2^l := by
  apply dyadic_total
  intro i p
  have pos : 0<(2:Nat)^i := Nat.pow_pos (by decide)
  obtain ⟨a,b⟩ := str pos D
  have v := Axis.fix_loop b a (u i p) (r i p) (sparse_price pos D)
  have f := Nat.mul_le_mul_left 4 (Nat.le_trans v (Nat.mul_le_mul
    (Nat.add_le_add_right (bound i p) 1)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (bound i p) 1))))
  unfold Trio.bill cost
  apply Nat.le_trans f
  unfold stride radix
  rw [Nat.pow_two]
  have eq : 4*((t+1)*((t+1)*(160000000000000000000000000000*(m*(32*(D+1)*2^i))))) =
    (4*160000000000000000000000000000*32)*(m*(D+1)*((t+1)*(t+1)))*2^i := by ac_rfl
  rw [eq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem get_cut (g : m ≤ tier R t) : ∃ n,n≤t ∧ m≤tier R n ∧ cuts m R n := by
  induction t with
  | zero => exact ⟨0,Nat.le_refl _,g,fun i u=> by omega⟩
  | succ t ih =>
    by_cases h : m≤tier R t
    · obtain ⟨n,x,y⟩ := ih h;exact ⟨n,by omega,y⟩
    refine ⟨t+1,Nat.le_refl _,g,fun i u=> ?_⟩
    have d : tier R i ≤ tier R t := Nat.mul_le_mul_left R
       (Nat.pow_le_pow_right (by decide) (by omega))
    omega

theorem pick_cut (b : m≤(D+1)*2^t) :
    ∃ nc : Nat → Nat, ∀ i,nc i≤t ∧ m≤tier (extent D (2^i)) (nc i) ∧
      cuts m (extent D (2^i)) (nc i) := by
  apply Classical.axiomOfChoice (β:=fun _ : Nat => Nat) (r:=fun i n =>
    n≤t ∧ m≤tier (extent D (2^i)) n ∧ cuts m (extent D (2^i)) n)
  intro i
  have ⟨x,y,z⟩ := size_order (by exact Nat.pow_pos (by decide) : 0<(2:Nat)^i) D
  have e : D+1≤extent D (2^i) := by unfold extent;omega
  exact get_cut (Nat.le_trans b (Nat.mul_le_mul_right _ e))

end
end PrefixETV.Terminal.Front.Scale

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

def pivot (d t z : Nat) := d*z^3*(t+1)^2
def pitch (d z : Nat) := 2*(d*z*z)

theorem pivot_bounds (lo : d*(t+1)^2 ≤ m) (up : m≤d*2^t) :
    ∃ j, pivot d t (2^j) ≤ m ∧ m≤8*pivot d t (2^j) := by
  have q : ∀ n,m≤pivot d t (2^n) →
      ∃ j, pivot d t (2^j) ≤ m ∧ m≤8*pivot d t (2^j) := by
    intro n
    induction n with
    | zero =>
      intro z
      refine ⟨0,?_,?_⟩ <;> simp [pivot] at * <;> omega
    | succ n ih =>
      intro z
      by_cases e : m≤pivot d t (2^n)
      · exact ih e
      refine ⟨n,by omega,?_⟩
      unfold pivot at z ⊢
      rw [Nat.pow_succ 2 n,Nat.mul_pow,show 2^3=8 by decide] at z
      exact Nat.le_trans z (Nat.le_of_eq (by ac_rfl))
  apply q t
  apply Nat.le_trans up
  unfold pivot
  have lt : 2^t≤((2:Nat)^t)^3 := by
    exact Nat.le_trans (Nat.le_of_eq (Nat.pow_one _).symm)
      (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by decide))
  have t0 : 1≤(t+1)^2 := Nat.pow_pos (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_left _ lt)
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ t0))

theorem pitch_limit (pos : 0<z) (d : Nat) :
    2*(d+1)≤pitch (d+1) z ∧ pitch (d+1) z≤12*period d (z*2) := by
  have a : d+1 ≤ (d+1)*z := by simpa using Nat.mul_le_mul_left (d+1) pos
  have b : (d+1)*z ≤ (d+1)*z*z := by simpa using Nat.mul_le_mul_left ((d+1)*z) pos
  rw [expand]
  unfold pitch period stride radix
  rw [Nat.mul_assoc 32, Nat.mul_assoc 32]
  omega

theorem parts_limit (pos : 0<z) (pd : 0<d) (pm : 0<m)
    (h : m ≤ 8*pivot d t z) :
    parts m (pitch d z) ≤ 4*z*(t+1)^2 := by
  have p : 0<pitch d z := Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos pd pos) pos)
  unfold parts
  apply Nat.succ_le_of_lt
  apply (Nat.div_lt_iff_lt_mul p).mpr
  have k : 8*pivot d t z=4*z*(t+1)^2*pitch d z := by
    unfold pivot pitch
    rw [Nat.pow_succ z 2,Nat.pow_two z,show 8=4*2 by decide]
    ac_rfl
  omega

theorem extent_limit (pos : 0<z) (lo : pivot (D+1) t z≤m) (u : h≤z) :
    extent D h ≤ 4096*m := by
  have a : (D+1)*h*h ≤ (D+1)*z*z := Nat.mul_le_mul (Nat.mul_le_mul_left _ u) u
  have b : (D+1)*z*z ≤ pivot (D+1) t z := by
    have t0 : 1≤(t+1)^2 := Nat.pow_pos (by omega)
    unfold pivot
    rw [Nat.pow_succ z 2,Nat.pow_two z,←Nat.mul_assoc,←Nat.mul_assoc]
    have q := Nat.mul_le_mul (Nat.mul_le_mul_left ((D+1)*z*z) pos) t0
    simpa only [Nat.mul_one] using q
  unfold extent period stride radix
  rw [Nat.mul_assoc 32,Nat.mul_assoc 32]
  omega

def pool (m d t z : Nat) := m*d*(t+1)^2*z
def constant : Nat := 43000000000000000000000000000000

theorem tune (pd : 1≤D) (pm : 0<m) (b : m≤(D+1)*2^t)
    (lo : pivot (D+1) t (2^j) ≤ m) (hi : m ≤ 8*pivot (D+1) t (2^j)) :
    ∃ nc : Nat → Nat, Plan m D (pitch (D+1) (2^j)) (j+1) nc ∧
      fee m D (pitch (D+1) (2^j)) (j+1) nc ≤ constant * pool m (D+1) t (2^j) := by
  have a : 0<(2:Nat)^j := Nat.pow_pos (by decide)
  obtain ⟨nc,c⟩ := pick_cut b
  obtain ⟨v,u⟩ := pitch_limit a D
  refine ⟨nc,⟨⟨pd,by omega,v,by rw [Nat.pow_succ];exact u⟩,fun i _ => (c i).2.1⟩,?_⟩
  have r : ∀ i,i<j+1 → extent D (2^i) ≤ 4096*m :=
    fun i k => extent_limit a lo (Nat.pow_le_pow_right (by decide) (by omega))
  have z := cumulative (t:=t) (nc:=nc) r (fun i _ => (c i).2.2) (fun i _ => (c i).1)
  have p := Nat.mul_le_mul_left m (Nat.mul_le_mul_left (D+1)
       (parts_limit a (by omega) pm hi))
  rw [show m*((D+1)*(4*2^j*(t+1)^2)) = 4*pool m (D+1) t (2^j) by unfold pool;ac_rfl] at p
  have q : m*(6*(20*(D+1))+1) ≤ 121*pool m (D+1) t (2^j) := by
    have f := Nat.mul_le_mul_left m (show 6*(20*(D+1))+1 ≤ 121*(D+1) by omega)
    rw [Nat.mul_left_comm m 121] at f
    apply Nat.le_trans f
    apply Nat.mul_le_mul_left
    have t0 : 1≤(t+1)^2 := Nat.pow_pos (by omega)
    simpa only [pool,Nat.mul_one] using Nat.mul_le_mul (Nat.mul_le_mul_left (m*(D+1)) t0) a
  rw [Nat.pow_succ 2 j,←Nat.mul_assoc, Nat.mul_assoc 21000000000000000000000000000000] at z
  unfold fee constant
  unfold pool at *
  omega

end
end PrefixETV.Terminal.Front.Scale

namespace PrefixETV.Terminal.Front.Scale
open Slice Turn Match
noncomputable section
open Classical
variable {P : Space} {α β : Type}
variable {A B C : α → Prop} {J : α → Nat → Prop}
variable {a b c d h i j k l m n q r s t u v w x y z D H R L : Nat}

def cube (m d t : Nat) := constant^3*m^4*d^2*(t+1)^4

theorem pivot_cube (lo : pivot d t z ≤ m) :
    (constant*pool m d t z)^3 ≤ cube m d t := by
  have eq : (constant*pool m d t z)^3 =
      constant^3*m^3*d^2*(t+1)^4 * pivot d t z := by
    unfold pool pivot
    rw [show 4=2+2 by decide,Nat.pow_add]
    repeat rw [Nat.mul_pow]
    rw [Nat.pow_succ d 2,Nat.pow_succ ((t+1)^2) 2]
    rw [Nat.pow_two ((t+1)^2)]
    ac_rfl
  rw [eq]
  unfold cube
  apply Nat.le_trans (Nat.mul_le_mul_left _ lo)
  rw [Nat.pow_succ m 3]
  exact Nat.le_of_eq (by ac_rfl)

theorem square_cube (hi : m≤d*(t+1)^2) : (m*m)^3 ≤ cube m d t := by
  have a := Nat.mul_le_mul_left (m^4) (Nat.pow_le_pow_left hi 2)
  have b : (m*m)^3 ≤ m^4*d^2*(t+1)^4 := by
    rw [Nat.mul_pow, ←Nat.pow_mul,←Nat.mul_assoc] at a
    rw [Nat.mul_pow,←Nat.pow_add]
    rw [←Nat.pow_add] at a
    exact a
  have c : 1≤constant^3 := by decide
  have e := Nat.mul_le_mul_right (m^4*d^2*(t+1)^4) c
  rw [Nat.one_mul, ←Nat.mul_assoc, ←Nat.mul_assoc] at e
  exact Nat.le_trans b e

theorem basic_gap (h : P.k=2) : P.N≤choose (P.m+1) 3+P.m*P.m := by
  let A (v : Nat) := v<P.N ∧ P.mark v 1=1
  have f : Few A (P.m*P.m) := by
    apply Few.box _ (fun v => P.mark v 2 - 1) (fun v => P.mark v 3 - 1)
    · intro v p
      have := at_bds h (show At P v 1 (P.mark v 2) (P.mark v 3) from ⟨p.1,p.2,rfl,rfl⟩)
      omega
    intro u v p q e eq
    let a : At P u 1 (P.mark u 2) (P.mark u 3) := ⟨p.1,p.2,rfl,rfl⟩
    let b : At P v 1 (P.mark v 2) (P.mark v 3) := ⟨q.1,q.2,rfl,rfl⟩
    have := at_bds h a
    have := at_bds h b
    exact at_eq h a ⟨q.1,q.2,by omega,by omega⟩
  have g : Safe (fun _ _ => False) := ⟨fun _ a=>a,fun a _=>a,fun a _ _=>a⟩
  let L := List.range P.N
  have t := f (takeNat L A) (List.pairwise_lt_range.filter _) (fun _ b=>(in_take.mp b).2)
  have u : (takeNat L (fun v=> ¬A v)).length ≤ choose (P.m+1) 3 := by
    apply compress h g (fun _ b=>List.mem_range.mp (in_take.mp b).1) (List.pairwise_lt_range.filter _)
    intro w v r
    obtain ⟨j,_,s,_⟩ := r.2.chain
    exact (in_take.mp j).2 ⟨List.mem_range.mp (in_take.mp j).1,s⟩
  have z := take_length L A
  have e : L.length=P.N := List.length_range
  omega

theorem cubic_drop {N : Nat} {z : Sign} (h : Four z N) (sm : 3≤m)
    (cup : Short z 0 N (m-1)) (cap : Short (flip z) 0 N 3)
    (ap : Separate z N (m-1) 3) (pd : 1≤D) (b : m≤(D+1)*2^t) :
    ∃ F,F^3 ≤ cube m (D+1) t ∧
    Matching (mate z N m D (marks z m)) (N-(choose (m+1) 3+F)) ∧
    ∀ i,i<m → N-(choose (m+1) 3+F) ≤ mass N (atSlot z N m D (marks z m) i) := by
  by_cases a : m≤(D+1)*(t+1)^2
  · have g : N≤choose (m+1) 3+m*m := basic_gap (P:=input h sm cup cap ap) rfl
    refine ⟨m*m,square_cube a,?_⟩
    rw [Nat.sub_eq_zero_of_le g]
    exact ⟨⟨[], Nat.le_refl _,List.Pairwise.nil,fun _ f => by cases f⟩,fun _ _=>Nat.zero_le _⟩
  obtain ⟨j,f,g⟩ := pivot_bounds (Nat.le_of_not_ge a) b
  obtain ⟨nc,p,e⟩ := tune pd (by omega) b f g
  exact ⟨_,Nat.le_trans (Nat.pow_le_pow_left e 3) (pivot_cube f),
    sign_drop h sm cup cap ap p⟩

#print axioms cubic_drop

end
end PrefixETV.Terminal.Front.Scale
