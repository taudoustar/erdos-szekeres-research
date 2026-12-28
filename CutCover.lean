import Std
/-!
# Packing, covering and a gap bound for matched cups

Standalone Lean 4.24.0 file using Std. See 截线与首尾错位.md for the definitions.
The statements sign_packing and sign_gap in PrefixETV.Terminal.Front.View
use signs on ordered triples and four-point constraints in the three-layer case.
The conversion from point coordinates to signs is external.
Parts of the sweep and counting lemmas are shared with ScaledDrop.lean.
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

def marks (z : Sign) (m : Nat) := label (rev 3 (rank (flip z) 3)) (rank z (m-1)) m

end
end PrefixETV.Terminal.Front

namespace PrefixETV.Terminal.Front.View
open Slice Turn
noncomputable section
open Classical
variable {P : Space}
variable {a b c d h i j k l m n q r s t u v w x y z A L R D G B : Nat}
variable {F : Field m}

def tile (i a : Nat) := (a-1)/2^i
def Sep (i a b : Nat) := tile i a < tile i b ∧ tile (i+1) a=tile (i+1) b

theorem tile_mono (p : a≤b) (i : Nat) : tile i a≤tile i b :=
  Nat.div_le_div_right (by omega)
theorem get_tile (p : 0<a) (l : a<b) (h : b≤2^n) :
    ∃ i,i<n ∧ Sep i a b := by
  have eq : tile n a=tile n b := by
    unfold tile
    rw [Nat.div_eq_of_lt (by omega),Nat.div_eq_of_lt (by omega)]
  clear h
  induction n with
  | zero => simp [tile] at eq;omega
  | succ n ih =>
    have := tile_mono (Nat.le_of_lt l) n
    by_cases k : tile n a=tile n b
    · obtain ⟨i,t,q⟩ := ih k;exact ⟨i,by omega,q⟩
    exact ⟨n,by omega,by omega,eq⟩

theorem tile_step (i a : Nat) : tile (i+1) a=tile i a/2 := by
  unfold tile
  rw [Nat.pow_succ,Nat.div_div_eq_div_mul]

theorem Sep.digit (h : Sep i a b) :
    tile i a=2*tile (i+1) a ∧ tile i b=2*tile (i+1) a+1 := by
  unfold Sep at h;rw [tile_step,tile_step i b] at h
  rw [tile_step]
  omega

theorem Sep.lt (h : Sep i a b) : a<b :=
  Nat.lt_of_not_le (fun p => Nat.not_lt_of_le (tile_mono p i) h.1)

theorem Sep.sep (h : Sep i a b) (g : Sep i c d) (l : a=c ∨ b=d) : c<b := by
  apply Nat.lt_of_not_le;intro e
  have a1 := h.digit
  have a2 := g.digit
  have := tile_mono e i
  rcases l with z|z <;> subst_vars <;> omega

theorem tile_stays (p : tile i x=tile i y) (l : i≤j) :
    tile j x=tile j y := by
  induction j with
  | zero => rw [show i=0 by omega] at p;exact p
  | succ j ih =>
    by_cases e : i=j+1
    · rwa [e] at p
    rw [tile_step,tile_step j y,ih (by omega)]

theorem Sep.unique (p : Sep i x y) (q : Sep j x y) : i=j := by
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact (Nat.ne_of_lt q.1 (tile_stays p.2 l)).elim
  · exact l
  exact (Nat.ne_of_lt p.1 (tile_stays q.2 l)).elim

theorem Sep.mid (p : Sep i x y) (q : Sep i x z) (l : y≤w) (h : w≤z) :
    Sep i x w := by
  have e := tile_mono l i
  have f := tile_mono h (i+1)
  have g := tile_mono l (i+1)
  unfold Sep at *
  omega

theorem Sep.lower (p : Sep i x z) (q : Sep i y z) (l : x≤w) (h : w≤y) :
    Sep i w z := by
  have e := tile_mono h i
  have f := tile_mono h (i+1)
  have g := tile_mono l (i+1)
  unfold Sep at *
  omega

end
end PrefixETV.Terminal.Front.View

namespace PrefixETV.Terminal.Front.View
open Slice Turn
noncomputable section
open Classical
variable {P : Space}
variable {a b c d h i j k l m n q r s t u v w x y z A L R D G B : Nat}
variable {F : Field m}

def fits (F : Field m) (i v : Nat) :=
  F.good v ∧ Sep i (F.x v) (F.y v)
def north (F : Field m) (i v z : Nat) :=
  fits F i z ∧ F.y z=F.y v ∧ F.x v<F.x z
def seed (F : Field m) (i v : Nat) :=
  fits F i v ∧ ∃ z,north F i v z
def east (F : Field m) (i v w : Nat) :=
  seed F i w ∧ F.x w=F.x v ∧ F.y v<F.y w
def ready (F : Field m) (i v : Nat) :=
  seed F i v ∧ ∃ w,east F i v w
def gone (F : Field m) (i v : Nat) := fits F i v ∧ ¬ ready F i v
def charge (F : Field m) (i v : Nat) :=
  if seed F i v then F.x v else F.y v

theorem no_charge (hv : gone F i v) (hw : gone F i w)
    (e : charge F i v=charge F i w) : v=w := by
  have s := hv.1.2.digit
  have t := hw.1.2.digit
  by_cases p : seed F i v
  · by_cases q : seed F i w
    · have f : F.x v=F.x w := by simpa [charge,p,q] using e
      rcases Nat.lt_trichotomy (F.y v) (F.y w) with l|l|l
      · exact (hv.2 ⟨p,w,q,f.symm,l⟩).elim
      · exact F.inject _ _ hv.1.1 hw.1.1 f l
      exact (hw.2 ⟨q,v,p,f,l⟩).elim
    have eq : F.x v=F.y w := by simpa [charge,p,q] using e
    rw [eq] at s;omega
  by_cases q : seed F i w
  · have eq : F.y v=F.x w := by simpa [charge,p,q] using e
    rw [eq] at s;omega
  have f : F.y v=F.y w := by simpa [charge,p,q] using e
  rcases Nat.lt_trichotomy (F.x v) (F.x w) with l|l|l
  · exact (p ⟨hv.1,w,hw.1,f.symm,l⟩).elim
  · exact F.inject _ _ hv.1.1 hw.1.1 l f
  exact (q ⟨hw.1,v,hv.1,f,l⟩).elim

theorem gone_few (F : Field m) (i : Nat) : Few (gone F i) m := by
  have b : ∀ v,gone F i v → 1≤charge F i v ∧ charge F i v≤m := by
    intro v g
    have u := F.bound v g.1.1
    unfold charge;split <;> omega
  conv => rhs;rw [←Nat.mul_one m]
  apply Few.stripe _ (fun v=>charge F i v-1) (fun v p=> by dsimp only;have := b v p;omega)
  intro j _
  apply Few.single
  rintro v w ⟨g,l⟩ ⟨h,k⟩
  have := b _ g
  have := b _ h
  exact no_charge g h (by omega)

def bad (F : Field m) (v : Nat) := F.good v ∧ ¬∃ i,ready F i v

theorem bad_few (hm : m≤2^l) (g : ∀ v,F.good v → F.x v≤F.y v) :
    Few (bad F) (m*(1+l)) := by
  have a : Few (fun v=>F.good v ∧ F.x v=F.y v) m := by
    conv => rhs;rw [←Nat.mul_one m]
    apply Few.stripe _ (fun v=>F.x v-1)
    · intro v p; have := F.bound v p.1;omega
    intro j _
    apply Few.single
    rintro v w ⟨⟨b,e⟩,f⟩ ⟨⟨b',e'⟩,f'⟩
    have := F.bound v b
    have := F.bound w b'
    exact F.inject _ _ b b' (by omega) (by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm m l]
  apply (a.plus (Few.many (q:=gone F) (fun i (_:i<l)=>gone_few F i))).lift
  rintro v ⟨u,k⟩
  have := g v u
  have := F.bound v u
  by_cases e : F.x v=F.y v
  · exact .inl ⟨u,e⟩
  obtain ⟨i,r,s⟩ := get_tile (a:=F.x v) (b:=F.y v) (n:=l) (by omega) (by omega) (by omega)
  exact .inr ⟨i,r,⟨u,s⟩,fun p=>k ⟨i,p⟩⟩

end
end PrefixETV.Terminal.Front.View

namespace PrefixETV.Terminal.Front.View
open Slice Turn
noncomputable section
open Classical
variable {P : Space}
variable {a b c d h i j k l m n q r s t u v w x y z A L R D G B : Nat}
variable {F : Field m}

theorem pick {p : Nat → Prop} {g : Nat → Nat} (h : ∃ v,p v) :
    ∃ v,p v ∧ ∀ u,p u → g v ≤ g u := by
  suffices ∀ n, (∃ v,p v ∧ g v≤n) → ∃ v,p v ∧ ∀ u,p u → g v ≤ g u by
    obtain ⟨u,q⟩ := h
    exact this (g u) ⟨u,q,Nat.le_refl _⟩
  intro n
  induction n with
  | zero =>
    rintro ⟨v,r,s⟩
    exact ⟨v,r,by intros;omega⟩
  | succ n ih =>
    rintro ⟨v,r,s⟩
    by_cases e : ∃ v,p v ∧ g v ≤ n
    · exact ih e
    exact ⟨v,r,fun u g=>Nat.le_of_not_lt (fun t=>e ⟨u,g,by omega⟩)⟩

structure Way (F : Field m) (v w z : Nat) (i : Nat) : Prop where
  src : seed F i v
  step : east F i v w
  last : north F i w z
  first : ∀ a,east F i v a → F.y w ≤ F.y a
  short : ∀ a,north F i w a → F.x z ≤ F.x a

theorem plan (g : F.good v) (live : ¬bad F v) : ∃ w z i,Way F v w z i := by
  obtain ⟨i,p,e⟩ : ∃ i,ready F i v := Classical.byContradiction (fun t=>live ⟨g,t⟩)
  obtain ⟨w,d,l⟩ := pick (g:=F.y) e
  obtain ⟨z,t,u⟩ := pick (g:=F.x) d.1.2
  exact ⟨w,z,i,p,d,t,l,u⟩

theorem Way.info (p : Way F v w z i) :
    F.good v ∧ F.good w ∧ F.good z ∧ F.x v=F.x w ∧ F.y w=F.y z ∧
    F.x v<F.x z ∧ F.y v<F.y w ∧ F.x z<F.y v := by
  have q := p.last.1.2
  rw [p.last.2.1] at q
  have t := p.step.1.1.2
  rw [p.step.2.1] at t
  have b : F.x z < F.y v := by
    apply Nat.lt_of_not_le;intro f
    have := tile_mono f i
    have := t.digit
    have := q.digit
    have := p.src.1.2.digit
    omega
  have u := p.step.2.1
  have := p.last.2
  exact ⟨p.src.1.1,p.step.1.1.1,p.last.1.1,u.symm,by omega,by omega,p.step.2.2,by omega⟩

theorem Way.gap (p : Way F v w z i) (lt : F.x w<u) (hi : u<F.x z)
    (q : F.good a) (x : F.x a=u) (y : F.y a=F.y w) : False := by
  have g := p.step.1.1.2
  have t := p.last.1.2
  rw [p.last.2.1] at t
  have l := p.short a ⟨⟨q,by rw [x,y];exact g.lower t (by omega) (by omega)⟩,y,by omega⟩
  omega

theorem Way.col_after (p : Way F v w z i) (q : Way F a b c j)
    (e : F.y w=F.y b) (l : F.x w<F.x b) : F.x z≤F.x b :=
  Nat.le_of_not_lt (fun h => p.gap l h q.info.2.1 rfl e.symm)

theorem Way.row_after (p : Way F v w z i) (q : Way F a b c j)
    (e : F.x v=F.x a) (l : F.y v<F.y a) : F.y w≤F.y a := by
  apply Nat.le_of_not_lt;intro k
  have t := p.step.1.1.2
  rw [p.step.2.1] at t
  have f := p.src.1.2.mid t (Nat.le_of_lt l) (Nat.le_of_lt k)
  rw [e] at f
  have r := f.unique q.src.1.2
  subst j
  exact Nat.not_le.mpr k (p.first a ⟨q.src,e.symm,l⟩)

theorem Way.row_inv (p : Way F v w z i) (q : Way F a b c j) (e : w=b) : v=a := by
  subst b
  have ⟨g,_,_,s,_,_,r,_⟩ := p.info
  have ⟨t,_,_,h,_,_,u,_⟩ := q.info
  rcases Nat.lt_trichotomy (F.y v) (F.y a) with l|l|l
  · have := p.row_after q (s.trans h.symm) l;omega
  · exact F.inject _ _ g t (s.trans h.symm) l
  have := q.row_after p (h.trans s.symm) l;omega

end
end PrefixETV.Terminal.Front.View

namespace PrefixETV.Terminal.Front.View
open Slice Turn
noncomputable section
open Classical
variable {P : Space}
variable {a b c d h i j k l m n q r s t u v w x y z A L R D G B : Nat}
variable {F : Field m}

/-- An initial segment in the order along the lines of a field. -/
def closed (F : Field m) (p : Nat → Prop) :=
    ∀ u v,F.good u → F.good v → F.x u ≤ F.x v → F.y u ≤ F.y v → p v → p u
def across (F : Field m) (p : Nat → Prop) (v : Nat) :=
    ∃ w z i, Way F v w z i ∧ p v ∧ ¬p z
def edgeY (F : Field m) (p : Nat → Prop) (v : Nat) :=
    ∃ w z i, Way F v w z i ∧ p v ∧ ¬p w
def edgeX (F : Field m) (p : Nat → Prop) (a v : Nat) :=
    ∃ w z i, Way F v w z i ∧ p w ∧ ¬p z ∧ F.y w=a

variable {p : Nat → Prop}

theorem row_one (f : closed F p) (u : edgeY F p v) (u' : edgeY F p a)
    (l : F.x v=F.x a) : v=a := by
  obtain ⟨w,z,i,g,t,k⟩ := u
  obtain ⟨b,c,j,h,r,e⟩ := u'
  have ⟨G,T,_,s,_⟩ := g.info
  have ⟨H,R,_,q,_⟩ := h.info
  rcases Nat.lt_trichotomy (F.y v) (F.y a) with lt|eq|lt
  · exact (k (f _ _ T H (by omega) (g.row_after h l lt) r)).elim
  · exact F.inject _ _ G H l eq
  exact (e (f _ _ R G (by omega) (h.row_after g l.symm lt) t)).elim

theorem col_one (f : closed F p) (u : edgeX F p r v) (u' : edgeX F p r a) : v=a := by
  obtain ⟨w,z,i,g,t,k,j⟩ := u
  obtain ⟨b,c,o,h,y,e,l⟩ := u'
  have ⟨_,G,T,_,s,_⟩ := g.info
  have ⟨_,H,R,_,q,_⟩ := h.info
  rcases Nat.lt_trichotomy (F.x w) (F.x b) with lt|eq|lt
  · exact (k (f _ _ T H (g.col_after h (by omega) lt) (by omega) y)).elim
  · exact g.row_inv h (F.inject _ _ G H eq (by omega))
  exact (e (f _ _ R G (h.col_after g (by omega) lt) (by omega) t)).elim

theorem cover_few (f : closed F p) : Few (across F p) (2*m) := by
  have y : Few (edgeY F p) m := by
    have b : ∀ v,edgeY F p v → 1≤F.x v ∧ F.x v≤m := by
      rintro v ⟨_,_,_,g,_⟩
      have := F.bound _ g.info.1;omega
    conv => rhs;rw [←Nat.mul_one m]
    apply Few.stripe _ (fun v=>F.x v-1)
    · intro v g;have := b v g;omega
    intro r _
    apply Few.single
    rintro v w ⟨h,l⟩ ⟨k,t⟩
    have := b _ h
    have := b _ k
    exact row_one f h k (by omega)
  have x : Few (fun v=>∃ r,r<m ∧ edgeX F p (r+1) v) m := by
    conv => rhs;rw [←Nat.mul_one m]
    exact Few.many (q:=fun r=>edgeX F p (r+1)) (fun _ _=>Few.single (fun _ _=>col_one f))
  rw [Nat.two_mul]
  apply (y.plus x).lift
  rintro v ⟨w,z,i,g,e,l⟩
  by_cases t : p w
  · have := F.bound w g.info.2.1
    exact .inr ⟨F.y w-1,by omega,w,z,i,g,t,l,by omega⟩
  exact .inl ⟨w,z,i,g,e,t⟩

end
end PrefixETV.Terminal.Front.View

namespace PrefixETV.Terminal.Front.View
open Slice Turn
noncomputable section
open Classical
variable {P : Space}
variable {a b c d h i j k l m n q r s t u v w x y z A L R D G B : Nat}
variable {F : Field m}

def avoid (P : Space) (x w : Nat) :=
    ∀ y z,x<y → y<z → z<w → P.up y z ≤ P.up x y → P.up z w ≤ P.up y z → False

def goal (P : Space) (x w : Nat) :=
    x<w ∧ w<P.N ∧ P.mark x 1=1 ∧ P.mark w 3=P.m ∧
    P.mark w 1≤P.mark x 2+1 ∧ P.mark w 2≤P.mark x 3+1 ∧ avoid P x w

theorem bridge_two (h : P.k=2) (l : y<P.N) (r : t<P.N)
    (p : P.ord 1 y<P.ord 1 t) (q : P.ord 2 t<P.ord 2 y) :
    y<t ∧ P.hue y t=2 := by
  by_cases a : y<t
  · have := P.exchange a r 1 (by omega)
    have := P.exchange a r 2 (by omega)
    omega
  by_cases e : y=t
  · subst y;omega
  have v : t<y := by omega
  have := P.exchange v l 1 (by omega)
  have := P.exchange v l 2 (by omega)
  omega

variable {e f : Nat}

theorem cross (h : P.k=2) (p : avoid P x w)
    (start : At P x 1 A L) (finish : At P w a b P.m)
    (R1 : At P y 1 A D) (R2 : At P z 1 c D)
    (F1 : At P t e b P.m) (F2 : At P q e f P.m)
    (pa : a≤A+1) (pb : b≤L+1)
    (inc : A<c) (inc' : L<D) (dec : e<a) (dec' : f<b)
    (sep : c<L) (sep' : a<f) (zw : z<w) (xq : x<q) : False := by
  have ⟨xy,p1⟩ := compare_three h start R1 (by omega) (by omega) (by omega) (by omega)
  have ⟨yz,p2⟩ := compare_three h R1 R2 (by omega) (by omega) (by omega) (by omega)
  have ⟨qt,p4⟩ := compare_three h F2 F1 (by omega) (by omega) (by omega) (by omega)
  have ⟨tw,p5⟩ := compare_three h F1 finish (by omega) (by omega) (by omega) (by omega)
  have hi : 1<P.hue z w := by
    apply Nat.lt_of_not_le;intro v
    have := P.bounds zw finish.1
    have l := P.step zw finish.1
    rw [show P.hue z w=1 by omega,finish.2.1] at l
    exact p _ _ xy yz zw (by omega) (by omega)
  have lo : P.hue x q ≤ 2 := by
    apply Nat.le_of_not_lt;intro v
    have := P.bounds xq F2.1
    have l := P.step xq F2.1
    rw [show P.hue x q=3 by omega,start.2.2.2] at l
    exact p _ _ xq qt tw (by omega) (by omega)
  have a1 := order_after yz R2.1 (by omega : 1≤P.k+1) (by omega)
  have a2 := order_after zw finish.1 (by omega) hi
  have a3 := order_before tw finish.1 (by omega : 1≤P.k+1) (by omega)
  have b1 := order_after xy R1.1 (by omega : 2≤P.k+1) (by omega)
  have b2 := order_before xq F2.1 (by omega : 2≤P.k+1) lo
  have b3 := order_before qt F1.1 (by omega : 2≤P.k+1) (by omega)
  have ⟨yt,u⟩ := bridge_two h R1.1 F1.1 (by omega) (by omega)
  have v := P.step yt F1.1
  rw [u,R1.2.2.1,F1.2.2.1] at v
  exact p _ _ xy yt tw (by omega) (by omega)

end
end PrefixETV.Terminal.Front.View

namespace PrefixETV.Terminal.Front.View
open Slice Turn
noncomputable section
open Classical
variable {P : Space}
variable {a b c d h i j k l m n q r s t u v w x y z A L R D G B : Nat}
variable {F : Field m}

variable {hp : P.k=2}

theorem start_scan (p : Way (starts P hp) x y z i) :
    At P x 1 (P.mark x 2) (P.mark x 3) ∧ At P y 1 (P.mark x 2) (P.mark y 3) ∧
    At P z 1 (P.mark z 2) (P.mark y 3) ∧ P.mark x 2<P.mark z 2 ∧
    P.mark x 3<P.mark y 3 ∧ P.mark z 2<P.mark x 3 := by
  have ⟨a,b,c,s,t,u,v,g⟩ := p.info
  exact ⟨⟨a.1,a.2,rfl,rfl⟩,⟨b.1,b.2,s.symm,rfl⟩,⟨c.1,c.2,rfl,t.symm⟩,u,v,g⟩

theorem end_scan (p : Way (ends P hp) w t q j) :
    At P w (P.mark w 1) (P.mark w 2) P.m ∧ At P t (P.mark t 1) (P.mark w 2) P.m ∧
    At P q (P.mark t 1) (P.mark q 2) P.m ∧ P.mark t 1<P.mark w 1 ∧
    P.mark q 2<P.mark w 2 ∧ P.mark w 1<P.mark q 2 := by
  have ⟨a,b,c,s,t',u,v,g⟩ := p.info
  dsimp [ends] at *
  have ps := at_bds hp (show At P w (P.mark w 1) (P.mark w 2) P.m from ⟨a.1,rfl,rfl,a.2⟩)
  have pt := at_bds hp (show At P t (P.mark t 1) (P.mark t 2) P.m from ⟨b.1,rfl,rfl,b.2⟩)
  have pq := at_bds hp (show At P q (P.mark q 1) (P.mark q 2) P.m from ⟨c.1,rfl,rfl,c.2⟩)
  exact ⟨⟨a.1,rfl,rfl,a.2⟩,⟨b.1,rfl,by omega,b.2⟩,⟨c.1,by omega,rfl,c.2⟩,
    by omega,by omega,by omega⟩

theorem account (p : goal P x w) (r : Way (starts P hp) x y z i) (f : Way (ends P hp) w t q j) :
    (w<z ∧ P.mark w 2<P.mark z 2) ∨ (q<x ∧ P.mark q 2<P.mark x 2) := by
  obtain ⟨sx,sy,sz,u,v,g⟩ := start_scan r
  obtain ⟨ew,et,eq,e,h,b⟩ := end_scan f
  obtain ⟨_,_,_,_,pa,pb,t'⟩ := p
  have z0 := at_bds hp sz
  have t0 := at_bds hp et
  by_cases a : w<z
  · exact .inl ⟨a,Nat.lt_of_not_le (fun l=>Nat.not_le.mpr a
          (ordered hp sz ew (by omega) l (by omega)))⟩
  by_cases a' : q<x
  · exact .inr ⟨a',Nat.lt_of_not_le (fun l=>Nat.not_le.mpr a'
          (ordered hp sx eq (by omega) l (by omega)))⟩
  have zw : z<w := by
    by_cases k : z=w
    · subst z; have := sz.2.1;omega
    omega
  have xq : x<q := by
    by_cases k : x=q
    · subst q; have := eq.2.2.2;omega
    omega
  exact (cross hp t' sx ew sy sz et eq pa pb u v e h g b zw xq).elim

#print axioms account

end
end PrefixETV.Terminal.Front.View

namespace PrefixETV.Terminal.Front.View
open Slice Turn
noncomputable section
open Classical
variable {P : Space}
variable {a b c d h i j k l m n q r s t u v w x y z A L R D G B : Nat}
variable {F : Field m}

variable {hp : P.k=2}

theorem start_close (h : P.k=2) (s : Nat) :
    closed (starts P h) (· ≤ s) := by
  intro u v g f x y e
  have a : At P u 1 (P.mark u 2) (P.mark u 3) := ⟨g.1,g.2,rfl,rfl⟩
  have b : At P v 1 (P.mark v 2) (P.mark v 3) := ⟨f.1,f.2,rfl,rfl⟩
  exact Nat.le_trans (ordered h a b (Nat.le_refl _) x y) e

theorem end_close (h : P.k=2) (s : Nat) :
    closed (ends P h) (s ≤ ·) := by
  intro u v g f x y e
  have a : At P u (P.mark u 1) (P.mark u 2) P.m := ⟨g.1,rfl,rfl,g.2⟩
  have b : At P v (P.mark v 1) (P.mark v 2) P.m := ⟨f.1,rfl,rfl,f.2⟩
  have := at_bds h a
  have := at_bds h b
  dsimp [ends] at x y
  exact Nat.le_trans e (ordered h b a (by omega) (by omega) (by omega))

abbrev ignoreLeft (h : P.k=2) := bad (starts P h)
abbrev ignoreRight (h : P.k=2) := bad (ends P h)
abbrev fence (h : P.k=2) (s : Nat) := across (starts P h) (· ≤ s)
abbrev bank (h : P.k=2) (s : Nat) := across (ends P h) (s ≤ ·)

theorem fewLeft (h : P.k=2) (size : P.m≤2^l) :
    Few (ignoreLeft h) (P.m*(1+l)) := by
  apply bad_few size
  intro v g
  have t := at_bds h (show At P v 1 (P.mark v 2) (P.mark v 3) from ⟨g.1,g.2,rfl,rfl⟩)
  exact t.2.2.1

theorem fewRight (h : P.k=2) (size : P.m≤2^l) :
    Few (ignoreRight h) (P.m*(1+l)) := by
  apply bad_few size
  intro v g
  have t := at_bds h (show At P v (P.mark v 1) (P.mark v 2) P.m from ⟨g.1,rfl,rfl,g.2⟩)
  dsimp [ends];omega

theorem at_cut (h : P.k=2) (s : Nat) (g : goal P x w) (lo : x≤s) (hi : s≤w)
    (a : ¬ignoreLeft h x) (b : ¬ignoreRight h w) :
    fence h s x ∨ bank h s w := by
  obtain ⟨y,z,i,r⟩ := plan (F:=starts P h) (v:=x) ⟨Nat.lt_trans g.1 g.2.1,g.2.2.1⟩ a
  obtain ⟨t,q,j,f⟩ := plan (F:=ends P h) (v:=w) ⟨g.2.1,g.2.2.2.1⟩ b
  rcases account g r f with ⟨u,_⟩|⟨u,_⟩
  · exact .inl ⟨y,z,i,r,lo,by dsimp only;omega⟩
  exact .inr ⟨t,q,j,f,hi,by dsimp only;omega⟩

#print axioms at_cut

end
end PrefixETV.Terminal.Front.View

namespace PrefixETV.Terminal.Front.View
open Slice Turn
noncomputable section
open Classical
variable {P : Space}
variable {a b c d h i j k l m n q r s t u v w x y z A L R D G B : Nat}
variable {F : Field m}

abbrev Edge := Nat × Nat
def distinct (M : List Edge) :=
    M.Pairwise (fun e f=>e.1≠f.1 ∧ e.2≠f.2)
variable {M : List Edge} {p q' : Nat → Prop}

theorem few_use {l : List Nat} (f : Few p k) (A : l.Nodup)
    (g : ∀ v∈l,p v) : l.length≤k := by
  let le (a b : Nat) := decide (a≤b)
  have a := List.sorted_mergeSort (le:=le) (by simp [le];omega)
    (by simp [le];omega) l
  have b : (l.mergeSort le).Pairwise (· ≠ ·) := (List.mergeSort_perm l le).nodup_iff.mpr A
  have e : (l.mergeSort le).Pairwise (· < ·) :=
    (a.and b).imp (by intro x y h;dsimp [le] at h;simp at h;omega)
  have z := f _ e (fun v t=>g v (List.mem_mergeSort.mp t))
  rwa [List.length_mergeSort] at z

theorem use_cover (d : distinct M) (a : Few p k) (b : Few q' n)
    (g : ∀ e∈M,p e.1 ∨ q' e.2) : M.length ≤ k+n := by
  let r : Edge → Bool := fun v=>decide (p v.1)
  let X := M.filter r
  let Y := M.filter (fun e=> !r e)
  have x : (X.map Prod.fst).Nodup := List.pairwise_map.mpr
    ((List.Pairwise.filter _ d).imp (fun z=>z.1))
  have y : (Y.map Prod.snd).Nodup := List.pairwise_map.mpr
    ((List.Pairwise.filter _ d).imp (fun z=>z.2))
  have u := few_use a x (by
    intro v t
    obtain ⟨e,j,rfl⟩ := List.mem_map.mp t
    exact of_decide_eq_true (List.mem_filter.mp j).2)
  have v := few_use b y (by
    intro v t
    obtain ⟨e,j,rfl⟩ := List.mem_map.mp t
    obtain ⟨l,s⟩ := List.mem_filter.mp j
    exact (g _ l).resolve_left (by simpa [r] using s))
  have f : X.length+Y.length=M.length := cut_len r M
  rw [List.length_map] at u v
  omega

theorem all_few {F : Nat → Nat → Prop} (a : ∀ s,Few (F s) k) (L : List Nat) :
    Few (fun v=>∃ s∈L,F s v) (L.length*k) := by
  induction L with
  | nil =>
    intro B _ p
    cases B with
    | nil => simp
    | cons x xs => obtain ⟨_,h,_⟩ := p x List.mem_cons_self;cases h
  | cons h L ih =>
    rw [List.length_cons,Nat.succ_mul]
    apply (ih.plus (a h)).lift
    rintro v ⟨s,t,f⟩
    rcases List.mem_cons.mp t with l|l
    · subst s;exact .inr f
    exact .inl ⟨s,l,f⟩

def meets (M : List Edge) (L : List Nat) := ∀ e∈M, ∃ s∈L,e.1≤s ∧ s≤e.2

theorem with_lines (h : P.k=2) (size : P.m≤2^l) (d : distinct M)
    (g : ∀ e∈M,e.1<e.2 ∧ (¬ignoreLeft h e.1 → ¬ignoreRight h e.2 → goal P e.1 e.2)) (L : List Nat) (c : meets M L) :
    M.length ≤ 2*(P.m*(1+l)) + 4*(L.length*P.m) := by
  have a := all_few (F:=fence h) (fun s=>cover_few (start_close h s)) L
  have b := all_few (F:=bank h) (fun s=>cover_few (end_close h s)) L
  have q := use_cover d ((fewLeft h size).plus a) ((fewRight h size).plus b) (by
    intro e t
    obtain ⟨s,z,r,k⟩ := c e t
    by_cases u : ignoreLeft h e.1
    · exact .inl (.inl u)
    by_cases v : ignoreRight h e.2
    · exact .inr (.inl v)
    rcases at_cut h s ((g e t).2 u v) r k u v with l|l
    · exact .inl (.inr ⟨s,z,l⟩)
    exact .inr (.inr ⟨s,z,l⟩))
  rw [Nat.mul_left_comm L.length 2] at q
  omega

end
end PrefixETV.Terminal.Front.View

namespace PrefixETV.Terminal.Front.View
open Slice Turn
noncomputable section
open Classical
variable {P : Space}
variable {a b c d h i j k l m n q r s t u v w x y z A L R D G B : Nat}
variable {F : Field m}

variable {M : List Edge}
def pack (M : List Edge) (k : Nat) :=
  ∀ A : List Edge,(∀ e∈A,e∈M) → A.Pairwise (fun e f=>e.2<f.1) → A.length ≤ k

theorem pierce (p : pack M k) (b : ∀ e∈M,e.1≤e.2) :
    ∃ L : List Nat,L.length≤k ∧ meets M L := by
  induction k generalizing M with
  | zero =>
    refine ⟨[],Nat.le_refl _,?_⟩
    intro e q
    have t := p [e] (by simpa) (by simp)
    simp at t
  | succ k ih =>
    by_cases empty : ∀ e,e∉M
    · exact ⟨[],Nat.zero_le _,fun e t=>(empty e t).elim⟩
    have f : ∃ x,∃ e∈M,e.2=x := by
      apply Classical.byContradiction;intro n
      exact empty (fun e t=>n ⟨e.2,e,t,rfl⟩)
    obtain ⟨s,⟨u,q,c⟩,min⟩ := pick (g:=id) f
    let L := M.filter (fun e=>decide (s<e.1))
    have mem : ∀ e, e∈L ↔ e∈M ∧ s<e.1 := fun e => by simp [L]
    have sm : pack L k := by
      intro A t d
      have w : (u::A).Pairwise (fun e f=>e.2<f.1) := by
        apply List.pairwise_cons.mpr
        exact ⟨fun e l=>by rw [c];exact ((mem e).mp (t e l)).2,d⟩
      have a := p (u::A) (by
        intro e l
        rcases List.mem_cons.mp l with h|h
        · rwa [h]
        exact ((mem e).mp (t e h)).1) w
      rwa [List.length_cons,Nat.succ_le_succ_iff] at a
    obtain ⟨J,h,r⟩ := ih sm (fun e l=>b _ ((mem e).mp l).1)
    refine ⟨s::J,Nat.succ_le_succ h,?_⟩
    intro e l
    by_cases k : e.1≤s
    · exact ⟨s,List.mem_cons_self,k,min e.2 ⟨e,l,rfl⟩⟩
    obtain ⟨v,u,w⟩ := r e ((mem e).mpr ⟨l,by omega⟩)
    exact ⟨v,List.mem_cons_of_mem s u,w⟩

theorem packing_bound (h : P.k=2) (size : P.m≤2^l) (d : distinct M)
    (g : ∀ e∈M,e.1<e.2 ∧ (¬ignoreLeft h e.1 → ¬ignoreRight h e.2 → goal P e.1 e.2)) (p : pack M k) :
    M.length ≤ 2*(P.m*(1+l))+4*(k*P.m) := by
  obtain ⟨L,j,s⟩ := pierce p (fun _ t => Nat.le_of_lt (g _ t).1)
  have := with_lines h size d g L s
  have := Nat.mul_le_mul_right P.m j
  omega

end
end PrefixETV.Terminal.Front.View

namespace PrefixETV.Terminal.Front.View
open Slice Turn
noncomputable section
open Classical
variable {P : Space}
variable {a b c d h i j k l m n q r s t u v w x y z A L R D G B : Nat}
variable {F : Field m}

def hole (F : Field m) (e : Edge) :=
  1≤e.1 ∧ e.1≤e.2 ∧ e.2≤m ∧ ∀ v,F.good v → F.x v=e.1 → F.y v=e.2 → False
def spare (F : Field m) (n : Nat) :=
  ∀ L : List Edge,L.Nodup → (∀ e∈L,hole F e) → L.length≤n
def slot (F : Field m) (v : Nat) (e : Edge) :=
  ∃ w z i,Way F v w z i ∧ F.x v<e.1 ∧ e.1<F.x z ∧ F.y w=e.2
def pay (F : Field m) (v r : Nat) :=
  ∃ w z i,Way F v w z i ∧ F.x v+r<F.x z
variable {e : Edge}
theorem empty_slot (p : slot F v e) : hole F e := by
  obtain ⟨w,z,i,l,a,b,t⟩ := p
  obtain ⟨_,g,_,s,_,_,u,f⟩ := l.info
  have := F.bound _ g
  exact ⟨by omega,by omega,by omega,fun _ h x y=>l.gap (by omega : F.x w<e.1)
    b h x (by omega)⟩

theorem single_slot (p : slot F v e) (q : slot F a e) : v=a := by
  obtain ⟨w,z,i,u,l,r,t⟩ := p
  obtain ⟨b,c,j,h,k,y,g⟩ := q
  have s := u.info
  have z := h.info
  rcases Nat.lt_trichotomy (F.x w) (F.x b) with f|f|f
  · have := u.col_after h (by omega) f;omega
  · exact u.row_inv h (F.inject _ _ s.2.1 z.2.1 f (by omega))
  have := h.col_after u (by omega) f;omega

theorem coins (p : pay F v r) :
    ∃ L : List Edge,L.Nodup ∧ L.length=r ∧ ∀ e∈L,slot F v e := by
  obtain ⟨w,z,i,g,b⟩ := p
  let f (a : Nat) : Edge := (F.x v+a+1,F.y w)
  refine ⟨(List.range r).map f,?_,by simp,?_⟩
  · apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp
    intro x y l
    simp [f];omega
  intro e a
  obtain ⟨u,t,rfl⟩ := List.mem_map.mp a
  have := List.mem_range.mp t
  exact ⟨w,z,i,g,by dsimp [f];omega,by dsimp [f];omega,rfl⟩


def allocated (F : Field m) (f : Edge → Nat) (M L : List Edge) :=
  L.Nodup ∧ ∀ e∈L,∃ t∈M,slot F (f t) e

variable {f : Edge → Nat} {L M : List Edge}

theorem allocated.bill (g : allocated F f M L) (p : spare F k) : L.length≤k := by
  apply p _ g.1
  intro e t
  obtain ⟨_,_,s⟩ := g.2 e t
  exact empty_slot s

theorem allocated.more (g : allocated F f M L)
    (dif : ∀ t∈M,f e≠f t) (p : pay F (f e) r) :
    ∃ B,allocated F f (e::M) B ∧ B.length=r+L.length := by
  obtain ⟨B,m,s,q⟩ := coins p
  refine ⟨B++L,⟨List.nodup_append.mpr ⟨m,g.1,?_⟩,?_⟩,by rw [List.length_append,s]⟩
  · intro a t b u eq
    subst b
    obtain ⟨y,i,v⟩ := g.2 a u
    exact dif y i (single_slot (q a t) v)
  intro a t
  rcases List.mem_append.mp t with k|k
  · exact ⟨e,List.mem_cons_self,q a k⟩
  obtain ⟨v,u,r⟩ := g.2 a k
  exact ⟨v,List.mem_cons_of_mem _ u,r⟩

theorem allocated.weaken (g : allocated F f M L) (e : Edge) :
    allocated F f (e::M) L := by
  refine ⟨g.1,?_⟩
  intro a t
  obtain ⟨v,u,r⟩ := g.2 a t
  exact ⟨v,List.mem_cons_of_mem _ u,r⟩


end
end PrefixETV.Terminal.Front.View

namespace PrefixETV.Terminal.Front.View
open Slice Turn
noncomputable section
open Classical
variable {P : Space}
variable {a b c d h i j k l m n q r s t u v w x y z A L R D G B : Nat}
variable {F : Field m}

variable {M : List Edge} {hp : P.k=2}
def gap (P : Space) (e : Edge) := P.mark e.2 2 - P.mark e.1 2
def trimmed (h : P.k=2) (e : Edge) :=
   goal P e.1 e.2 ∧ ¬ignoreLeft h e.1 ∧ ¬ignoreRight h e.2

theorem pay_one {e : Edge} (d : trimmed hp e) :
    pay (starts P hp) e.1 (gap P e) ∨ pay (ends P hp) e.2 (gap P e) := by
  obtain ⟨g,a,b⟩ := d
  obtain ⟨y,z,i,r⟩ := plan (F:=starts P hp) (v:=e.1) ⟨Nat.lt_trans g.1 g.2.1,g.2.2.1⟩ a
  obtain ⟨t,q,j,f⟩ := plan (F:=ends P hp) (v:=e.2) ⟨g.2.1,g.2.2.2.1⟩ b
  rcases account g r f with ⟨_,u⟩|⟨_,u⟩
  · have := start_scan r
    exact .inl ⟨y,z,i,r,by dsimp [starts,gap];omega⟩
  have h := end_scan f
  have := at_bds hp h.1
  have := at_bds hp h.2.2.1
  exact .inr ⟨t,q,j,f,by dsimp [ends,gap];omega⟩

theorem bills (d : distinct M) (g : ∀ e∈M,trimmed hp e) :
    ∃ X Y,allocated (starts P hp) Prod.fst M X ∧ allocated (ends P hp) Prod.snd M Y ∧
      (M.map (gap P)).sum=X.length+Y.length := by
  induction M with
  | nil => exact ⟨[],[],by simp [allocated],by simp [allocated],rfl⟩
  | cons e M ih =>
    obtain ⟨a,u⟩ := List.pairwise_cons.mp d
    obtain ⟨X,Y,h,k,s⟩ := ih u (fun _ t=>g _ (List.mem_cons_of_mem _ t))
    rw [List.map_cons,List.sum_cons,s]
    rcases pay_one (g e List.mem_cons_self) with l|l
    · obtain ⟨B,v,r⟩ := h.more (e:=e) (fun _ t=>(a _ t).1) l
      exact ⟨B,Y,v,k.weaken e,by omega⟩
    obtain ⟨B,v,r⟩ := k.more (e:=e) (fun _ t=>(a _ t).2) l
    exact ⟨X,B,h.weaken e,v,by omega⟩

theorem gap_bound (d : distinct M) (g : ∀ e∈M,trimmed hp e) (a : spare (starts P hp) u)
    (b : spare (ends P hp) v) :
    (M.map (gap P)).sum ≤ u+v := by
  obtain ⟨X,Y,h,k,s⟩ := bills d g
  rw [s]
  exact Nat.add_le_add (h.bill a) (k.bill b)

#print axioms gap_bound

end
end PrefixETV.Terminal.Front.View

namespace PrefixETV.Terminal.Front.View
open Slice Turn
noncomputable section
open Classical
variable {P : Space}
variable {a b c d h i j k l m n q r s t u v w x y z A L R D G B : Nat}
variable {F : Field m}

variable {hp : P.k=2} {N : Nat} {Z : Sign}
theorem first_last (h : Four Z N) (sm : 3≤m) (cup : Short Z 0 N (m-1))
    (cap : Short (flip Z) 0 N 3) (p : Walk Z x a b w (m-1)) (wn : w<N) :
    marks Z m x 1=1 ∧ marks Z m w 3=m := by
  obtain ⟨xa,aw,bw,_⟩ := p.order
  have bound : Bound N 3 (rank (flip Z) 3) := range_rank (by decide)
  have down : Growth (flip Z) N (rank (flip Z) 3) := growth_rank (four_flip h) (by decide) cap
  constructor
  · unfold marks label
    by_cases v : 0<mx (fun r => ∃ u,u<x ∧ rev 3 (rank (flip Z) 3) u x≤1 ∧
        r=rank Z (m-1) u x) (m-1)
    · obtain ⟨u,ux,t,_⟩ := mx_get v
      have aa := rev_bounds bound xa (by omega)
      have q := step_rev bound down ux xa (by omega) (Nat.le_trans t aa.1)
      have := cup (p.front ux q) (Nat.zero_le _) wn
      omega
    omega
  · have b1 := rev_bounds bound bw wn
    have b2 := lower_rank p (Nat.le_refl _)
    have b3 := mx_le (fun r => Road Z r b w) (m-1)
    change rank Z (m-1) b w ≤ m-1 at b3
    unfold marks label
    have t : m-1 ≤ mx (fun r => ∃ u, u<w ∧ rev 3 (rank (flip Z) 3) u w≤3 ∧
        r=rank Z (m-1) u w) (m-1) := le_mx (Nat.le_refl _) ⟨b,bw,b1.2,by omega⟩
    have := Nat.le_antisymm (mx_le _ _) t
    omega

theorem outerLeft (hp : P.k=2) (lt : x<w) (wn : w<P.N) (first : P.mark x 1=1)
    (last : P.mark w 3=P.m) (av : avoid P x w) (a : ¬ignoreLeft hp x)
    (hue : P.hue x w=1) (pa : P.mark w 1 ≤ P.mark x 2+1) :
    ∃ y z i,Way (starts P hp) x y z i ∧ y<w ∧ w<z ∧ P.mark w 2<P.mark z 2 ∧
      P.mark z 2<P.mark x 3 ∧ P.hue w z=2 := by
  obtain ⟨y,z,i,r⟩ := plan (F:=starts P hp) (v:=x) ⟨Nat.lt_trans lt wn,first⟩ a
  obtain ⟨sx,sy,sz,u,v,g⟩ := start_scan r
  have ew : At P w (P.mark w 1) (P.mark w 2) P.m := ⟨wn,rfl,rfl,last⟩
  have ⟨xy,b1⟩ := compare_three hp sx sy (by omega) (by omega) (by omega) (by omega)
  have ⟨yz,b2⟩ := compare_three hp sy sz (by omega) (by omega) (by omega) (by omega)
  have h := P.step lt wn
  rw [hue,first] at h
  have h1 := order_before lt wn (by omega : 1≤P.k+1) (Nat.le_of_eq hue)
  have h2 := order_after xy sy.1 (by omega : 1≤P.k+1) (by omega)
  have h3 := order_after yz sz.1 (by omega : 1≤P.k+1) (by omega)
  have bl : P.ord 1 w<P.ord 1 z := by omega
  have wz : w<z := by
    by_cases e : w=z
    · subst w;omega
    apply Nat.lt_of_not_le;intro b
    have c : z<w := by omega
    have := P.exchange c wn 1 (by omega)
    have := P.bounds c wn
    have l := P.step c wn
    rw [show P.hue z w=1 by omega] at l
    exact av _ _ xy yz c (by omega) (by omega)
  have e := P.bounds wz sz.1
  have f := P.step wz sz.1
  have m := at_bds hp sz
  have j : P.hue w z=2 := by
    have := order_force wz sz.1 (by omega : 1≤P.k+1) bl
    by_cases p : P.hue w z=3
    · rw [p,sz.2.2.2] at f;omega
    omega
  rw [j] at f
  have yw : y<w := by
    have g1 := order_after xy sy.1 (by omega : 2≤P.k+1) (by omega)
    have g2 := order_before lt wn (by omega : 2≤P.k+1) (by omega)
    by_cases k : w=y
    · subst w;omega
    apply Nat.lt_of_not_le;intro l
    have p : w<y := by omega
    have b := order_force p sy.1 (by omega : 2≤P.k+1) (by omega)
    have := P.bounds p sy.1
    have q := P.step p sy.1
    rw [show P.hue w y=3 by omega] at q
    omega
  exact ⟨y,z,i,r,yw,wz,by omega,g,j⟩

theorem outerRight (hp : P.k=2) (lt : x<w) (wn : w<P.N) (first : P.mark x 1=1)
    (last : P.mark w 3=P.m) (av : avoid P x w) (b : ¬ignoreRight hp w)
    (hue : P.hue x w=3) (pb : P.mark w 2 ≤ P.mark x 3+1) :
    ∃ t q j,Way (ends P hp) w t q j ∧ q<x ∧ x<t ∧ P.mark q 2<P.mark x 2 ∧
      P.mark w 1<P.mark q 2 ∧ P.hue q x=2 := by
  obtain ⟨t,q,j,f⟩ := plan (F:=ends P hp) (v:=w) ⟨wn,last⟩ b
  obtain ⟨ew,et,eq,u,v,g⟩ := end_scan f
  have sx : At P x 1 (P.mark x 2) (P.mark x 3) := ⟨Nat.lt_trans lt wn,first,rfl,rfl⟩
  have ⟨qt,b1⟩ := compare_three hp eq et (by omega) (by omega) (by omega) (by omega)
  have ⟨tw,b2⟩ := compare_three hp et ew (by omega) (by omega) (by omega) (by omega)
  have h := P.step lt wn
  rw [hue,last] at h
  have h1 := order_after lt wn (by omega : 2≤P.k+1) (by omega)
  have h2 := order_before tw wn (by omega : 2≤P.k+1) (by omega)
  have h3 := order_before qt et.1 (by omega : 2≤P.k+1) (by omega)
  have bl : P.ord 2 x<P.ord 2 q := by omega
  have qx : q<x := by
    by_cases e : q=x
    · subst q;omega
    apply Nat.lt_of_not_le;intro c
    have z : x<q := by omega
    have := order_force z eq.1 (by omega : 2≤P.k+1) bl
    have := P.bounds z eq.1
    have l := P.step z eq.1
    rw [show P.hue x q=3 by omega] at l
    exact av _ _ z qt tw (by omega) (by omega)
  have e := P.bounds qx sx.1
  have g1 := P.step qx sx.1
  have m := at_bds hp eq
  have c : P.hue q x=2 := by
    have := P.exchange qx sx.1 2 (by omega)
    by_cases p : P.hue q x=1
    · rw [p,eq.2.1] at g1;omega
    omega
  rw [c] at g1
  have xt : x<t := by
    have k1 := order_before tw wn (by omega : 1≤P.k+1) (by omega)
    have k2 := order_after lt wn (by omega : 1≤P.k+1) (by omega)
    by_cases k : x=t
    · subst t;omega
    apply Nat.lt_of_not_le;intro l
    have p : t<x := by omega
    have := P.exchange p sx.1 1 (by omega)
    have := P.bounds p sx.1
    have r := P.step p sx.1
    rw [show P.hue t x=1 by omega] at r
    omega
  exact ⟨t,q,j,f,qx,xt,by omega,g,c⟩

#print axioms outerLeft
#print axioms outerRight

end
end PrefixETV.Terminal.Front.View

namespace PrefixETV.Terminal.Front.View
open Slice Turn
noncomputable section
open Classical
variable {P : Space}
variable {a b c d h i j k l m n q r s t u v w x y z A L R D G B : Nat}
variable {F : Field m}

variable {N : Nat} {Z : Sign} {M : List Edge}
def qualifies (Z : Sign) (N m x w : Nat) :=
   (∃ a b,Walk Z x a b w (m-1)) ∧ w<N ∧
   ((marks Z m w 1 ≤ marks Z m x 2 + 1 ∧ marks Z m w 2 ≤ marks Z m x 3 + 1) ∨
    (rev 3 (rank (flip Z) 3) x w = 1 ∧ marks Z m w 1 ≤ marks Z m x 2 + 1) ∨
    (rev 3 (rank (flip Z) 3) x w = 3 ∧ marks Z m w 2 ≤ marks Z m x 3 + 1))

theorem real_goal (h : Four Z N) (sm : 3≤m) (cup : Short Z 0 N (m-1))
    (cap : Short (flip Z) 0 N 3) (ap : Separate Z N (m-1) 3)
    (g : qualifies Z N m x w) :
    let P := input h sm cup cap ap
    let hp : P.k=2 := rfl
    x<w ∧ (¬ignoreLeft hp x → ¬ignoreRight hp w → goal P x w) := by
  intro P hp
  obtain ⟨⟨a,b,p⟩,wn,g⟩ := g
  have f := p.order
  have lt : x<w := by omega
  have ⟨s,t⟩ := first_last h sm cup cap p wn
  have sx : P.mark x 1=1 := s
  have ew : P.mark w 3=P.m := t
  refine ⟨lt,?_⟩
  intro a' b'
  suffices av : avoid P x w by
    rcases g with both|⟨c,l⟩|⟨c,r⟩
    · exact ⟨lt,wn,sx,ew,both.1,both.2,av⟩
    · have ⟨_,_,_,_,_,_,q,u,_⟩ := outerLeft hp lt wn sx ew av a' c l
      exact ⟨lt,wn,sx,ew,l,by omega,av⟩
    have ⟨_,_,_,_,_,_,q,u,_⟩ := outerRight hp lt wn sx ew av b' c r
    exact ⟨lt,wn,sx,ew,by omega,r,av⟩
  intro y u xy yu uw ab bc
  have up : Growth Z N (rank Z (m-1)) := growth_rank h (by omega) cup
  change rank Z (m-1) y u ≤ rank Z (m-1) x y at ab
  change rank Z (m-1) u w ≤ rank Z (m-1) y u at bc
  have one : flip Z x y u=true := by
    cases e : Z x y u with
    | false => simp [flip,e]
    | true => have := up xy yu (by omega) e;omega
  have two : flip Z y u w=true := by
    cases e : Z y u w with
    | false => simp [flip,e]
    | true => have := up yu uw wn e;omega
  exact ap p (((Walk.one xy).more yu one).more uw two) wn

theorem sign_packing (h : Four Z N) (sm : 3≤m) (cup : Short Z 0 N (m-1))
    (cap : Short (flip Z) 0 N 3) (ap : Separate Z N (m-1) 3) (size : m≤2^l)
    (d : distinct M) (f : ∀ e∈M,qualifies Z N m e.1 e.2) (p : pack M k) :
    M.length ≤ 2*(m*(1+l))+4*(k*m) := by
  exact packing_bound (P:=input h sm cup cap ap) rfl size d
    (fun e a=>real_goal h sm cup cap ap (f e a)) p

theorem sign_gap (h : Four Z N) (sm : 3≤m) (cup : Short Z 0 N (m-1))
    (cap : Short (flip Z) 0 N 3) (ap : Separate Z N (m-1) 3) (size : m≤2^l) :
    let P := input h sm cup cap ap
    let hp : P.k=2 := rfl
    ∃ A B : Nat → Prop,Few A (m*(1+l)) ∧ Few B (m*(1+l)) ∧
      (∀ s,∃ X Y : Nat → Prop,Few X (2*m) ∧ Few Y (2*m) ∧
        ∀ x w,qualifies Z N m x w → x≤s → s≤w → ¬A x → ¬B w → X x ∨ Y w) ∧
      (∀ L : List Edge,distinct L →
        (∀ e∈L,qualifies Z N m e.1 e.2 ∧ ¬A e.1 ∧ ¬B e.2) →
        ∀ u v,spare (starts P hp) u → spare (ends P hp) v →
          (L.map (fun e=>marks Z m e.2 2 - marks Z m e.1 2)).sum ≤ u+v) := by
  intro P hp
  refine ⟨ignoreLeft hp,ignoreRight hp,fewLeft hp size,fewRight hp size,?_,?_⟩
  · intro s
    exact ⟨fence hp s,bank hp s,cover_few (start_close hp s),cover_few (end_close hp s),
      fun _ _ p l r a b=>at_cut hp s ((real_goal h sm cup cap ap p).2 a b) l r a b⟩
  intro L d f _ _ a b
  exact gap_bound d (fun e q=>⟨(real_goal h sm cup cap ap (f e q).1).2 (f e q).2.1 (f e q).2.2,
    (f e q).2⟩) a b

#print axioms sign_packing
#print axioms sign_gap

end
end PrefixETV.Terminal.Front.View
