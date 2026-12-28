import MultiShift
import OffsetPath
/-!
# The first two terms for a fixed cap limit

Lean 4.24.0. The theorem fixed_cap proves the finite inequality (2) in
固定帽长的前两项.md. It uses the certificates described in Section 9.
The two forbidden pairs in Separate and the bounds in Short count edges.
Asymptotics, the lower construction and interpretation for geometric points
are given in the accompanying text.
-/

/- Partition into blocks -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}

structure Grid (m q r K : Nat) where
  s : Row
  pos : 1≤q
  start : s 0=1
  finish : s r=m-q+1
  room : q<m
  step : ∀ i, i<r → s i+q≤s (i+1)
  lim : ∀ i, i<r → s (i+1)≤s i+K

namespace Grid
variable (G : Grid m q r K)

theorem mono (a : i≤j) (b : j≤r) : G.s i≤G.s j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i=j+1
    · subst i;exact Nat.le_refl _
    have := ih (by omega) (by omega)
    have := G.step j b
    omega

theorem gap (a : i<j) (b : j≤r) : G.s i+q≤G.s j :=
  Nat.le_trans (G.step i (by omega)) (G.mono a b)
theorem lo (a : i≤r) : 1≤G.s i :=
  G.start ▸ G.mono (Nat.zero_le _) a
theorem hi (a : i≤r) : G.s i≤m-q+1 := by
  have t := G.mono a (Nat.le_refl _)
  rwa [G.finish] at t
def startOf (j : Nat) := G.s (j-1)
def width (j : Nat) := G.s j-G.startOf j
theorem width_eq (h : Index r j) : G.startOf j+G.width j=G.s j := by
  unfold Index at h
  exact Nat.add_sub_of_le (G.mono (by omega) h.2)
theorem width_pos (h : Index r j) : q≤G.width j := by
  unfold Index at h
  have := G.gap (i:=j-1) (by omega) h.2
  unfold width startOf;omega
theorem width_le (h : Index r j) : G.width j≤K := by
  unfold Index at h
  have u := G.lim (j-1) (by omega)
  rw [show j-1+1=j by omega] at u
  unfold width startOf;omega
def part (x : Nat) := mx (fun i=>G.s i≤x) r
def idx (x : Nat) := G.part x+1
def plain (j x : Nat) := Index r j ∧ G.startOf j+q≤x ∧ x<G.s j
def ext (j x : Nat) := Index r j ∧ G.startOf j≤x ∧ x<G.s j+q
def wall (b x : Nat) := b≤r ∧ G.s b≤x ∧ x<G.s b+q
def cell (j x : Nat) := Index r j ∧ G.startOf j≤x ∧ x<G.s j
def inner (j x : Nat) := Index r j ∧ G.startOf j<x ∧ x<G.s j
def edge (x : Nat) := ∃ b, G.wall b x


theorem part_le (x : Nat) : G.part x≤r := mx_le _ _
theorem part_start (p : 1≤x) : G.s (G.part x)≤x := by
  by_cases h : G.part x=0
  · rwa [h,G.start]
  exact mx_get (Nat.pos_of_ne_zero h)

theorem part_eq (h : G.wall b x) : G.part x=b := by
  have l : b≤G.part x := le_mx h.1 h.2.1
  have a := Nat.le_trans (G.lo h.1) h.2.1
  have u := G.part_start a
  apply Nat.le_antisymm _ l
  apply Nat.le_of_not_gt;intro v
  have := G.gap v (G.part_le x)
  have := h.2;omega

theorem cell_of (u : 1≤x) (h : x≤m-q) : G.cell (G.idx x) x := by
  have a := G.part_start u
  have b : G.part x<r := by
    have := G.part_le x
    apply Nat.lt_of_not_ge;intro v
    rw [show G.part x=r by omega,G.finish] at a
    omega
  refine ⟨⟨by unfold idx;omega,b⟩,a,?_⟩
  apply Nat.lt_of_not_ge;intro e
  have : G.part x+1≤G.part x := le_mx b e
  omega

theorem idx_eq (u : G.cell j x) : G.idx x=j := by
  obtain ⟨⟨a,b⟩,c,e⟩ := u
  have l : j-1≤G.part x := le_mx (by omega) c
  have p := G.lo (i:=j-1) (by omega)
  unfold startOf at c
  have f := G.part_start (x:=x) (by omega)
  have : G.part x<j := by
    apply Nat.lt_of_not_ge;intro v; have := G.mono v (G.part_le x);omega
  unfold idx;omega

theorem plain_of (p : 1≤x) (a : x≤m) (n : ¬G.edge x) : G.plain (G.idx x) x := by
  have b := G.part_le x
  have s := G.part_start p
  have t : G.s (G.part x)+q≤x := Nat.le_of_not_gt fun v=>n ⟨_,b,s,v⟩
  have h : x≤m-q := by
    apply Nat.le_of_not_gt;intro w
    apply n;refine ⟨r,Nat.le_refl _,?_,?_⟩ <;> rw [G.finish] <;> omega
  have c := G.cell_of p h
  exact ⟨c.1,t,c.2.2⟩

theorem plain_idx (h : G.plain j x) : G.idx x=j :=
  G.idx_eq ⟨h.1,Nat.le_trans (Nat.le_add_right ..) h.2.1,h.2.2⟩

theorem plain_ne (h : G.plain j x) : ¬ G.edge x := by
  rintro ⟨b,t⟩
  have e := G.part_eq t
  have a := G.plain_idx h
  unfold idx at a
  have c := h.2.1
  unfold startOf at c
  rw [show j-1=b by omega] at c
  have := t.2;omega

theorem before (l : i<j) (u : j≤r) : G.s i≤G.startOf j :=
  G.mono (by omega) (by omega)

theorem plain_ext (h : G.plain j x) (a : G.ext i x) : i=j := by
  rcases Nat.lt_trichotomy i j with v|v|v
  · have := G.before v h.1.2;have := h.2;have := a.2;omega
  · exact v
  have := G.before v a.1.2;have := h.2;have := a.2;omega

theorem ext_of (h : G.plain j x) : G.ext j x :=
  ⟨h.1,by have := h.2;omega,by have := h.2;omega⟩
theorem plain_sep (h : G.plain i x) (v : G.plain j y) (l : i<j) : x<y := by
  have := G.before l v.1.2;have := h.2;have := v.2;omega
theorem bounds (h : G.plain j x) : q<x ∧ x≤m-q := by
  have a : 1≤G.startOf j := G.lo (Nat.le_trans (Nat.sub_le ..) h.1.2)
  have := G.hi h.1.2;have := h.2;omega

end Grid

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks

/- Two chains of auxiliary points -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}

def same (G : Grid m q r K) (d : Nat) (X Y : Row) :=
  ∀ j, Index d j → ∀ k, G.plain k (X j) → G.plain k (Y j)

theorem same_self (G : Grid m q r K) (d : Nat) (X : Row) : same G d X X :=
  fun _ _ _=>id
theorem same_next (h : same G d X Y) (v : same G d Y Z) : same G d X Z :=
  fun j hj k a=>v j hj k (h j hj k a)

def left (G : Grid m q r K) (P : Board z N m d) (l x : Nat) :=
  ∃ R : Row, R 0=x ∧ Rail P m (l+1) l R ∧ ∀ i, i≤l → same G d (P.t x) (P.t (R i))

def right (G : Grid m q r K) (P : Board z N m d) (l y : Nat) :=
  ∃ S : Row, S l=y ∧ Rail P m (d-1) l S ∧ ∀ i, i≤l → same G d (P.t y) (P.t (S i))

theorem left0 (G : Grid m q r K) (P : Board z N m d) (xn : x<N) : left G P 0 x :=
  ⟨fun _=>x,rfl,⟨fun _ _=>xn,fun _ a=>False.elim (Nat.not_lt_zero _ a)⟩,
    fun _ _=>same_self G d _⟩

theorem right0 (G : Grid m q r K) (P : Board z N m d) (yn : y<N) : right G P 0 y :=
  ⟨fun _=>y,rfl,⟨fun _ _=>yn,fun _ a=>False.elim (Nat.not_lt_zero _ a)⟩,
    fun _ _=>same_self G d _⟩

theorem left_step (xn : x<N) (a : Axis P m (l+2) x y)
    (e : same G d (P.t x) (P.t y)) (b : left G P l y) : left G P (l+1) x := by
  obtain ⟨R,r,t,v⟩ := b
  refine ⟨fun i=>if i=0 then x else R (i-1),rfl,⟨?_,?_⟩,?_⟩
  · intro i h;dsimp only;split
    · exact xn
    exact t.valid _ (by omega)
  · intro i h
    cases i with
    | zero => simpa [r] using a
    | succ i =>
      simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,show l+1+1-(i+1)=l+1-i by omega]
      exact t.move i (by omega)
  intro i h;dsimp only;split
  · exact same_self _ _ _
  exact same_next e (v _ (by omega))

theorem right_step (yn : y<N) (a : Axis P m (d-1-l) x y)
    (e : same G d (P.t y) (P.t x)) (b : right G P l x) : right G P (l+1) y := by
  obtain ⟨S,s,t,v⟩ := b
  refine ⟨fun i=>if i≤l then S i else y,if_neg (by omega),⟨?_,?_⟩,?_⟩
  · intro i h;dsimp only;split
    · exact t.valid _ (by omega)
    exact yn
  · intro i h;dsimp only
    by_cases f : i=l
    · subst i;rw [if_pos (by omega),if_neg (by omega),s];exact a
    rw [if_pos (by omega),if_pos (by omega)]
    exact t.move i (by omega)
  intro i h;dsimp only;split
  · exact same_next e (v _ (by omega))
  exact same_self _ _ _

def side (G : Grid m q r K) (P : Board z N m d) (s x : Nat) :=
  face P s x≤q ∧ ∀ j, Index d j → j≠s → G.plain (G.idx (P.t x j)) (P.t x j)

def lack (G : Grid m q r K) (P : Board z N m d) (s : Nat) (A : Nat → Prop) (x : Nat) :=
  side G P s x ∧ ¬A x

theorem lack0 {A : Nat → Prop} (ok : ∀ x, x<N → A x) :
    count N (lack G P s A)≤0 := by
  have h := cnt_sub (N:=N) (A:=lack G P s A) (B':=fun _=>False)
    (fun x u t=>t.2 (ok x u))
  rwa [cnt_nil] at h

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- Loss on the first and last faces -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}

theorem same_of (v : Except d j X Y) (t : G.plain l (Y j))
    (e : G.idx (X j)=l) : same G d X Y := by
  intro i hi k a
  by_cases h : i=j
  · subst i
    rwa [←G.plain_idx a,e]
  rwa [←v i hi h]

theorem lack_step {A B : Nat → Prop} (hs : Index d s) (hj : Index d j) (ne : s≠j)
    (mk : ∀ x y, x<N → y<N → (if s=1 then Axis P m j x y else Axis P m j y x) →
      same G d (P.t x) (P.t y) → A y → B x)
    (h : count N (lack G P s A)≤l*(r*rate m d q)) :
    count N (lack G P s B)≤(l+1)*(r*rate m d q) := by
  let V := fun x=>lack G P s B x ∧ A x
  have a : count N V≤r*rate m d q := by
    apply strips P hs hj ne (fun x=>G.idx (P.t x j))
    · intro x _ w;exact ⟨w.1.1.1,(w.1.1.2 j hj ne.symm).1⟩
    intro x y xy yn u v e ex
    have xn : x<N := by omega
    have axis : Axis P m j x y :=
      ⟨xy,ex,by have := (P.good y yn).1 j hj.1 hj.2;omega⟩
    by_cases f : s=1
    · exact u.1.2 (mk x y xn yn (by rwa [if_pos f])
        (same_of ex (v.1.1.2 j hj ne.symm) e) v.2)
    exact v.1.2 (mk y x yn xn (by rwa [if_neg f])
      (same_of (fun i h a=>(ex i h a).symm) (u.1.1.2 j hj ne.symm) e.symm) u.2)
  have b : count N (lack G P s B)≤count N (lack G P s A)+count N V := by
    apply cnt_union;intro x _ w
    by_cases f : A x
    · exact Or.inr ⟨w,f⟩
    exact Or.inl ⟨w.1,f⟩
  rw [Nat.succ_mul];omega

theorem left_count (G : Grid m q r K) (P : Board z N m d) (t : l≤d-1) :
    count N (lack G P 1 (left G P l))≤l*(r*rate m d q) := by
  have w := P.wide
  induction l with
  | zero => rw [Nat.zero_mul];exact lack0 (fun _=>left0 G P)
  | succ l ih =>
    apply lack_step (j:=l+2) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
      (by omega) _ (ih (by omega))
    intro x y xn _ v
    rw [if_pos rfl] at v
    exact left_step xn v

theorem right_count (G : Grid m q r K) (P : Board z N m d) (t : l≤d-1) :
    count N (lack G P d (right G P l))≤l*(r*rate m d q) := by
  have w := P.wide
  induction l with
  | zero => rw [Nat.zero_mul];exact lack0 (fun _=>right0 G P)
  | succ l ih =>
    apply lack_step (j:=d-1-l) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
      (by omega) _ (ih (by omega))
    intro x y xn _ v
    rw [if_neg (by omega)] at v
    exact right_step xn v

def unarmed (G : Grid m q r K) (P : Board z N m d) (x : Nat) :=
  lack G P 1 (left G P (d-1)) x ∨ lack G P d (right G P (d-1)) x

theorem unarmed_count (G : Grid m q r K) (P : Board z N m d) :
    count N (unarmed G P)≤2*((d-1)*(r*rate m d q)) := by
  have t := cnt_union (A:=unarmed G P) (N:=N)
    (B':=lack G P 1 (left G P (d-1))) (C:=lack G P d (right G P (d-1))) (fun _ _=>id)
  have := left_count G P (Nat.le_refl _)
  have := right_count G P (Nat.le_refl _)
  omega

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- Pairs of separated chains -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}

def strict (d : Nat) (J : Row) : Prop :=
  ∀ i j, 1≤i → i<j → j≤d → J i<J j

def rest (G : Grid m q r K) (d : Nat) (J : Row) (i : Nat) (X : Row) :=
  ∀ h, Index (d-1) h → G.plain (J h) (drop i X h)

structure Source (G : Grid m q r K) (P : Board z N m d) (J : Row) (x : Nat) : Prop where
  lt : x<N
  front : P.t x 1≤q
  parts : rest G d J 1 (P.t x)
  full : left G P (d-1) x

structure Sink (G : Grid m q r K) (P : Board z N m d) (J : Row) (y : Nat) : Prop where
  lt : y<N
  back : m-q<P.t y d
  parts : rest G d J d (P.t y)
  full : right G P (d-1) y

theorem rest_after (h : rest G d J 1 X) (u : Index (d-1) i) :
    G.plain (J i) (X (i+1)) := by
  simpa only [drop,if_neg (Nat.not_lt_of_le u.1)] using h i u

theorem rest_before (h : rest G d J d X) (u : Index (d-1) i) :
    G.plain (J i) (X i) := by
  unfold Index at u;simpa only [drop,if_pos (show i<d by omega)] using h i u

structure Twins (G : Grid m q r K) (P : Board z N m d) (J R S : Row) : Prop where
  sd : 3≤d
  inc : strict (d-1) J
  L : Rail P m d (d-1) R
  E : Rail P m (d-1) (d-1) S
  lo : P.t (R 0) 1≤q
  hi : m-q<P.t (S (d-1)) d
  red : ∀ i, i≤d-1 → ∀ j, Index (d-1) j → G.plain (J j) (P.t (R i) (j+1))
  blue : ∀ i, i≤d-1 → ∀ j, Index (d-1) j → G.plain (J j) (P.t (S i) j)

variable {R S : Row}

theorem rails (sd : 3≤d) (inc : strict (d-1) J) (a : Source G P J x) (b : Sink G P J y) :
    ∃ R S, R 0=x ∧ S (d-1)=y ∧ Twins G P J R S := by
  obtain ⟨R,e,lr,u⟩ := a.full
  obtain ⟨S,f,rs,v⟩ := b.full
  rw [show d-1+1=d by omega] at lr
  subst x;subst y
  refine ⟨R,S,rfl,rfl,sd,inc,lr,rs,a.front,b.back,?_,?_⟩
  · intro i h j hj
    exact u i h _ ⟨by omega,by have := hj.2;omega⟩ _ (rest_after a.parts hj)
  intro i h j hj
  exact v i h _ ⟨hj.1,by have := hj.2;omega⟩ _ (rest_before b.parts hj)

namespace Twins
variable (pair : Twins G P J R S)
include pair

theorem ahead (p : i≤d-1) (v : j≤d-1) : R i<S j := by
  have sd := pair.sd
  apply order_rows P (pair.L.valid _ p) (pair.E.valid _ v)
  intro h hh;unfold Index at hh
  by_cases u : h=1
  · subst h
    have a := pair.L.start p ⟨by omega,by omega⟩ (show 1≤d-i by omega)
    have := G.bounds (pair.blue j v 1 ⟨by omega,by omega⟩)
    have := pair.lo;omega
  by_cases t : h=d
  · subst h
    have a := pair.E.stop v ⟨by omega,by omega⟩ (show d-1-j<d by omega)
    have b := G.bounds (pair.red i p (d-1) ⟨by omega,by omega⟩)
    rw [show d-1+1=d by omega] at b
    have := pair.hi;omega
  have a := pair.red i p (h-1) ⟨by omega,by omega⟩
  rw [show h-1+1=h by omega] at a
  exact G.plain_sep a (pair.blue j v h ⟨by omega,by omega⟩)
    (pair.inc _ _ (by omega) (by omega) (by omega))

theorem passL : Passage P (d-1) R := by
  have sd := pair.sd
  apply pair.L.passage (by omega) (by omega)
  intro i h
  have a := pair.red (d-1) (by omega) (d-2-i) ⟨by omega,by omega⟩
  have b := pair.red 0 (by omega) (d-1-i) ⟨by omega,by omega⟩
  rw [show d-2-i+1=d-(i+1) by omega] at a
  rw [show d-1-i+1=d-i by omega] at b
  exact Nat.le_of_lt (G.plain_sep a b (pair.inc _ _ (by omega) (by omega) (by omega)))

theorem passR : Passage P (d-1) S := by
  apply pair.E.passage (by omega) (by omega)
  intro i h
  have a := pair.blue (d-1) (by omega) (d-1-(i+1)) ⟨by omega,by omega⟩
  have b := pair.blue 0 (by omega) (d-1-i) ⟨by omega,by omega⟩
  exact Nat.le_of_lt (G.plain_sep a b (pair.inc _ _ (by omega) (by omega) (by omega)))

end Twins

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks

/- Forbidden endpoint pairs -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}

structure Law (G : Grid m q r K) (P : Board z N m d) : Prop where
  sd : 3≤d
  four : Four z N
  up : Rise P
  many : Separate z N (m-q+1) (d-1)
  tight : Separate z N (m-q) d

variable {R S : Row}

theorem Twins.trim (a : Twins G P J R S) :
    Paired P (d-2) R (fun i=>S (i+1)) := by
  have sd := a.sd
  refine ⟨⟨fun i h=>a.passL.valid i (by omega),fun i h=>a.passL.inc i (by omega),
    fun i h=>a.passL.down i (by omega)⟩,
    ⟨fun i h=>a.passR.valid (i+1) (by omega),fun i h=>a.passR.inc (i+1) (by omega),
    fun i h=>a.passR.down (i+1) (by omega)⟩,
    fun i j u v=>a.ahead (i:=i) (j:=j+1) (by omega) (by omega),?_⟩
  intro i h
  have l := a.L.ink (i:=i) (by omega) ⟨by omega,by omega⟩
  have t := a.E.ink (i:=i+1) (by omega) ⟨by omega,by omega⟩
  have x := a.red 0 (by omega) (d-1-i) ⟨by omega,by omega⟩
  rw [show d-1-i+1=d-i by omega] at x
  have y := a.blue (d-1) (by omega) (d-1-(i+1)) ⟨by omega,by omega⟩
  have := G.plain_sep y x (a.inc _ _ (by omega) (by omega) (by omega))
  omega

theorem Twins.close (a : Twins G P J R S)
    (b : ∀ i, Index (d-1) i → P.t (S (d-1)) i≤P.t (R 0) (i+1)+1) :
    Paired P (d-1) R S := by
  have sd := a.sd
  refine ⟨a.passL,a.passR,fun _ _=>a.ahead,?_⟩
  intro i h
  have l := a.L.ink h ⟨by omega,by omega⟩
  have t := a.E.ink h ⟨by omega,by omega⟩
  have v := b (d-1-i) ⟨by omega,by omega⟩
  rw [show d-1-i+1=d-i by omega] at v
  omega

namespace Law
variable (law : Law G P)
include law

theorem no_more (a : Source G P J x) (b : Sink G P J y)
    (s : strict (d-1) J) (walk : Walk z x i j y (m-q+1)) : False := by
  obtain ⟨R,S,e,f,v⟩ := rails law.sd s a b
  obtain ⟨_,_,w⟩ := splice law.four v.trim
  have := law.sd
  rw [show d-2+1=d-1 by omega,e,f] at w
  exact law.many walk w b.lt

theorem no_same (a : Source G P J x) (b : Sink G P J y)
    (s : strict (d-1) J) (walk : Walk z x i j y (m-q))
    (u : ∀ i, Index (d-1) i → P.t y i≤P.t x (i+1)+1) : False := by
  obtain ⟨R,S,e,f,v⟩ := rails law.sd s a b
  subst x;subst y
  obtain ⟨_,_,w⟩ := splice law.four (v.close u)
  have := law.sd
  rw [show d-1+1=d by omega] at w
  exact law.tight walk w b.lt

end Law

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- Deleting a coordinate -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}

def skip (i h : Nat) := if h<i then h else h+1
def below (i j : Nat) := if j<i then j else j-1

theorem dskip (i h : Nat) (X : Row) : drop i X h=X (skip i h) := by
  unfold drop skip;split <;> rfl

theorem skip_ok (a : Index d i) (b : Index (d-1) h) : Index d (skip i h) := by
  unfold Index at *;unfold skip;split <;> omega
theorem skip_ne (i h : Nat) : skip i h≠i := by unfold skip;split <;> omega
theorem skip_order (i : Nat) (l : h<j) : skip i h<skip i j := by
  unfold skip;split <;> split <;> omega
theorem below_ok (a : Index d i) (b : Index d j) (t : j≠i) : Index (d-1) (below i j) := by
  unfold Index at *;unfold below;split <;> omega
theorem skip_below (_a : Index d i) (b : Index d j) (t : j≠i) : skip i (below i j)=j := by
  unfold Index at b;unfold skip below;split <;> (first | omega | split <;> omega)

theorem rest_at (e : rest G d J i X) (a : Index d i) (b : Index d j) (t : j≠i) :
    G.plain (G.idx (X j)) (X j) := by
  have v := e _ (below_ok a b t)
  rw [dskip,skip_below a b t] at v
  rwa [G.plain_idx v]

theorem rest_of (a : Index d i)
    (e : ∀ j, Index d j → j≠i → G.plain (D j) (X j)) : rest G d (drop i D) i X := by
  intro h b;rw [dskip,dskip]
  exact e _ (skip_ok a b) (skip_ne _ _)

theorem rest_equal (a : rest G d J i X) (h : Equal (d-1) J D) : rest G d D i X := by
  intro j v;rw [←h j v];exact a _ v

theorem strict_drop (p : strict d D) (a : Index d i) : strict (d-1) (drop i D) := by
  intro j k u h b;rw [dskip,dskip]
  exact p _ _ (skip_ok a (h:=j) ⟨u,by omega⟩).1 (skip_order _ h)
    (skip_ok a (h:=k) ⟨by omega,b⟩).2

def twice (G : Grid m q r K) (d : Nat) (X : Row) :=
  ∃ i j, Index d i ∧ Index d j ∧ i≠j ∧ G.edge (X i) ∧ G.edge (X j)

structure Safe (G : Grid m q r K) (P : Board z N m d) (x : Nat) : Prop where
  lt : x<N
  clean : ¬unarmed G P x
  solo : ¬twice G d (P.t x)

theorem Safe.ordinary (v : Safe G P x) (a : Index d i) (b : Index d j)
    (t : j≠i) (e : G.edge (P.t x i)) :
    G.plain (G.idx (P.t x j)) (P.t x j) :=
  G.plain_of ((P.good x v.lt).1 _ b.1 b.2).1 ((P.good x v.lt).1 _ b.1 b.2).2
    (fun f=>v.solo ⟨j,i,b,a,t,f,e⟩)

theorem Safe.val (v : Safe G P x) (a : Index d i) : Index m (P.t x i) :=
  (P.good x v.lt).1 _ a.1 a.2

def localAt (G : Grid m q r K) (d : Nat) (J : Row) (i : Nat) (X : Row) :=
  G.edge (X i) → rest G d J i X

theorem Safe.at_blocks (v : Safe G P x) (a : Index d i)
    (b : ∀ j, Index d j → j≠i → G.ext (D j) (P.t x j)) :
    localAt G d (drop i D) i (P.t x) := by
  intro e;apply rest_of a
  intro j u t
  have f := v.ordinary a u t e
  rwa [G.plain_ext f (b j u t)]

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks

/- The first and last positions -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}

theorem Safe.start (v : Safe G P x) (a : Index d i) (lo : P.t x i≤q) : i=1 := by
  have t := P.wide
  have w : ∀ j, Index d j → j≤i → G.edge (P.t x j) := by
    intro j h le
    have := (v.val h).1
    have := mono P v.lt h.1 le a.2
    exact ⟨0,Nat.zero_le _,by rw [G.start];omega,by rw [G.start];omega⟩
  apply Classical.byContradiction;intro n
  have e : Index d 1 := ⟨by omega,by omega⟩
  exact v.solo ⟨i,1,a,e,n,w i a (by omega),w 1 e a.1⟩

theorem Safe.endAt (v : Safe G P x) (a : Index d i) (hi : m-q<P.t x i) : i=d := by
  have t := P.wide
  have w : ∀ j, Index d j → i≤j → G.edge (P.t x j) := by
    intro j h le
    have := (v.val h).2
    have := mono P v.lt a.1 le h.2
    exact ⟨r,Nat.le_refl _,by rw [G.finish];omega,by rw [G.finish];omega⟩
  apply Classical.byContradiction;intro n
  have e : Index d d := ⟨by omega,by omega⟩
  exact v.solo ⟨i,d,a,e,n,w i a (by omega),w d e a.2⟩

theorem Safe.source (v : Safe G P x) (a : Index d i) (lo : P.t x i≤q)
    (locality : localAt G d J i (P.t x)) : Source G P J x := by
  have first := v.start a lo;subst i
  have l := (v.val a).1
  have f := locality ⟨0,Nat.zero_le _,by rw [G.start];omega,by rw [G.start];omega⟩
  refine ⟨v.lt,lo,f,?_⟩
  apply Classical.byContradiction;intro n
  exact v.clean (Or.inl ⟨⟨by simpa [face] using lo,fun j h w=>rest_at f a h w⟩,n⟩)

theorem Safe.sink (v : Safe G P x) (a : Index d i) (hi : m-q<P.t x i)
    (locality : localAt G d J i (P.t x)) : Sink G P J x := by
  have last := v.endAt a hi;subst i
  have l := (v.val a).2
  have f := locality ⟨r,Nat.le_refl _,by rw [G.finish];omega,by rw [G.finish];omega⟩
  refine ⟨v.lt,hi,f,?_⟩
  apply Classical.byContradiction;intro n
  have := P.wide
  exact v.clean (Or.inr ⟨⟨by rw [face,if_neg (by omega)];omega,
                            fun j h w=>rest_at f a h w⟩,n⟩)

theorem Source.eq (h : Source G P J x) (e : Equal (d-1) J D) : Source G P D x :=
  ⟨h.lt,h.front,rest_equal h.parts e,h.full⟩

theorem strict_eq (p : strict d J) (e : Equal d J D) : strict d D := by
  intro i j pi ij jd
  rw [←e i ⟨pi,by omega⟩,←e j ⟨by omega,jd⟩]
  exact p _ _ pi ij jd

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- The first compression -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}

def fromS (G : Grid m q r K) (P : Board z N m d) (J : Row) (y i t : Nat) :=
    ∃ x l, Source G P J x ∧ Line P x y i l ∧
      P.t x 1+l≤P.t y i ∧ t≤l+1

def level (G : Grid m q r K) (P : Board z N m d) (J : Row) (y i : Nat) :=
    max (P.t y i-(q-1)) (mx (fromS G P J y i) m)

theorem fromS_le (_v : Safe G P y) (_a : Index d i) (h : fromS G P J y i t) : t≤P.t y i := by
  obtain ⟨x,l,s,_,p,f⟩ := h
  have := ((P.good x s.lt).1 1 (by omega) (by have := P.wide;omega)).1
  omega

theorem use_fromS (v : Safe G P y) (a : Index d i) (h : fromS G P J y i t) :
    t≤level G P J y i :=
  Nat.le_trans (le_mx (Nat.le_trans (fromS_le v a h) (v.val a).2) h) (Nat.le_max_right _ _)

theorem level_witness (gt : P.t y i-(q-1)<level G P J y i) :
    fromS G P J y i (level G P J y i) := by
  unfold level at *
  rw [Nat.max_eq_right (by omega)]
  exact mx_get (by omega)

theorem level_fit (v : Safe G P y) (hi : Index d i) (b : localAt G d J i (P.t y)) :
    Band (q-1) (P.t y i) (level G P J y i) := by
  have a : P.t y i-(q-1)≤level G P J y i := Nat.le_max_left _ _
  have l : 1≤level G P J y i := by
    by_cases t : P.t y i≤q
    · exact use_fromS v hi ⟨y,0,v.source hi t b,Or.inl ⟨rfl,rfl⟩,by have := v.start hi t;subst i;omega,by decide⟩
    omega
  refine ⟨l,?_,by omega⟩
  by_cases t : P.t y i-(q-1)<level G P J y i
  · exact fromS_le v hi (level_witness t)
  omega

theorem level_top (law : Law G P) (v : Safe G P y) (hi : Index d i)
    (b : localAt G d J i (P.t y)) (j : strict (d-1) J) : level G P J y i≤m-q+1 := by
  have h := (v.val hi).2
  have := G.room
  have := G.pos
  apply Nat.le_of_not_gt;intro gt
  have f := level_witness (P:=P) (G:=G) (J:=J) (y:=y) (i:=i) (by omega)
  have a := fromS_le v hi f
  have k := v.sink hi (by omega) b
  obtain ⟨x,l,s,t,_,e⟩ := f
  rcases t with ⟨_,_⟩|⟨_,_,t,_⟩
  · omega
  obtain ⟨_,_,w⟩ := cut_to law.four v.lt t (by omega : 0<m-q+1) (by omega)
  exact law.no_more s k j w

theorem level_next (law : Law G P) (v : Safe G P x) (w : Safe G P y) (lt : x<y)
    (c : P.c x y=i) (b : localAt G d J i (P.t x)) (e : Equal (d-1) J D) :
    level G P J x i<level G P D y i := by
  have h := P.step lt w.lt
  have iok : Index d i := c ▸ P.gc lt w.lt
  rw [c] at h
  have a : P.t y i-(q-1)≤level G P D y i := Nat.le_max_left _ _
  by_cases p : P.t x i-(q-1)<level G P J x i
  · obtain ⟨s,l,f,t,b,d⟩ := level_witness p
    exact use_fromS w iok ⟨s,l+1,f.eq e,line_add law.up t lt w.lt c,by omega,by omega⟩
  have := G.pos
  by_cases u : P.t y i≤q
  · have q' : P.t x i≤q-1 := by omega
    have := (level_fit v iok b).1
    omega
  omega

theorem level_mono (v : Safe G P x) (a : Index d i) (b : Index d j) (p : i≤j)
    (e : Equal (d-1) J D) : level G P J x i≤level G P D x j := by
  have k := mono P v.lt a.1 p b.2
  have h : P.t x j-(q-1)≤level G P D x j := Nat.le_max_left _ _
  by_cases g : P.t x i-(q-1)<level G P J x i
  · obtain ⟨s,l,f,t,w,d⟩ := level_witness g
    refine use_fromS v b ⟨s,l,f.eq e,?_,by omega,d⟩
    rcases t with u|⟨c,h,r,z⟩
    · exact Or.inl u
    exact Or.inr ⟨c,h,r,Nat.le_trans z p⟩
  omega

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- Certificates with a budget -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}

def budget (q r H : Nat) := H+q*r
def owed (q r H b j : Nat) := if j≤b then budget q r H else 0

def token (G : Grid m q r K) (P : Board z N m d) (H : Nat) (J : Row)
    (x i n b p : Nat) (Y : Row) :=
  ∃ s, Source G P J s ∧ Line P s x i (n-1) ∧
       ∀ h, Index (d-1) h → Y h+owed q r H b (J h) ≤ P.t s (h+1)+q*b+p

def flag (G : Grid m q r K) (P : Board z N m d) (H : Nat) (J : Row) (x i b p : Nat) :=
    token G P H J x i (G.s b) b p (drop i (P.t x))

theorem refl_eq (d : Nat) (X : Row) : Equal d X X := fun _ _=>rfl
theorem sym_eq (e : Equal d X Y) : Equal d Y X := fun i h=>(e i h).symm
theorem trans_eq (e : Equal d X Y) (f : Equal d Y Z) : Equal d X Z :=
    fun i h=>Eq.trans (e i h) (f i h)

theorem token_move {p' : Nat} (a : token G P H J x i n b p X)
    (e : Equal (d-1) J D) (le : ∀ h, Index (d-1) h → Y h+p≤X h+p') :
    token G P H D x i n b p' Y := by
  obtain ⟨s,h,k,f⟩ := a
  refine ⟨s,h.eq e,k,?_⟩
  intro j v;rw [←e j v]
  have := f j v;have := le j v;omega

theorem token_add (law : Law G P) (a : token G P H J x i n b p X)
    (pos : 1≤n) (lt : x<y) (yn : y<N) (col : P.c x y=i) :
    token G P H J y i (n+1) b p X := by
  obtain ⟨s,h,k,f⟩ := a
  have w := line_add law.up k lt yn col
  rw [show n-1+1=n+1-1 by omega] at w
  exact ⟨s,h,w,f⟩

theorem flag_eq {u : Nat} (a : flag G P H J x i b p)
    (e : Equal (d-1) J D) (w : p≤u) : flag G P H D x i b u :=
  token_move a e (fun _ _=>Nat.add_le_add_left w _)

theorem flag_first (w : Safe G P x) (hi : Index d i) (f : localAt G d J i (P.t x))
    (s : P.t x i≤q) (H p : Nat) : flag G P H J x i 0 p := by
  have g := w.source hi s f
  have e := w.start hi s;subst i
  refine ⟨x,g,Or.inl ⟨rfl,by rw [G.start]⟩,?_⟩
  intro j hj
  have l := (rest_after g.parts hj).1.1
  rw [drop,if_neg (Nat.not_lt_of_le hj.1),owed,if_neg (by omega)];omega

theorem flag_final (law : Law G P) (w : Safe G P x) (hi : Index d i)
    (f : localAt G d J i (P.t x)) (s : m-q<P.t x i) (j : strict (d-1) J)
    (le : p≤H) : ¬flag G P H J x i r p := by
  have sn := w.sink hi s f
  have e := w.endAt hi s;subst i
  rintro ⟨a,g,v,z⟩
  rw [G.finish,Nat.add_sub_cancel] at v
  rcases v with ⟨_,l⟩|⟨_,_,v,_⟩
  · have := G.room;omega
  apply law.no_same g sn j v
  intro h hh
  have a := z h hh
  have l := (rest_after g.parts hh).1.2
  rw [drop,if_pos (by unfold Index at hh;omega),owed,if_pos l,budget] at a;omega

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- The choice of side at a wall -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {θ : Row}

def assign (G : Grid m q r K) (P : Board z N m d) (H : Nat) (θ J : Row)
    (x i k : Nat) :=
  let t := level G P J x i
  let a := θ (tallyN (d-1) J)
  Index r k ∧ G.startOf k≤t ∧ t≤G.s k ∧
    (t=G.startOf k → flag G P H J x i (k-1) a) ∧
    (t=G.s k → ¬flag G P H J x i k a)

theorem level_eq (e : Equal (d-1) J D) :
    level G P J x i=level G P D x i := by
  have f : fromS G P J x i=fromS G P D x i := by
    funext t;apply propext
    constructor <;> rintro ⟨a,l,h,k,u,v⟩
    · exact ⟨a,l,h.eq e,k,u,v⟩
    exact ⟨a,l,h.eq (sym_eq e),k,u,v⟩
  unfold level;rw [f]

theorem assign_eq (a : assign G P H θ J x i k) (e : Equal (d-1) J D) :
    assign G P H θ D x i k := by
  unfold assign at *;dsimp only at *
  rw [←level_eq e,←total_eq e]
  exact ⟨a.1,a.2.1,a.2.2.1,fun h=>flag_eq (a.2.2.2.1 h) e (Nat.le_refl _),
    fun h f=>a.2.2.2.2 h (flag_eq f (sym_eq e) (Nat.le_refl _))⟩

theorem assign_plain (v : Safe G P x) (hi : Index d i) (a : G.plain k (P.t x i)) :
    assign G P H θ J x i k := by
  have b := level_fit v hi (J:=J) (fun e=>False.elim (G.plain_ne a e))
  have t := a.2
  have := G.pos
  unfold Band at b
  unfold assign;dsimp only
  exact ⟨a.1,by omega,by omega,fun h=>by omega,fun h=>by omega⟩

def thresholds (H : Nat) (θ : Row) := ∀ i, θ i≤H

theorem assign_wall (law : Law G P) (w : Safe G P x) (hi : Index d i)
    (a : G.wall b (P.t x i)) (h : rest G d J i (P.t x))
    (j : strict (d-1) J) (th : thresholds H θ) :
    ∃ k, (k=b ∨ k=b+1) ∧ G.ext k (P.t x i) ∧ assign G P H θ J x i k := by
  let t := level G P J x i
  let p := θ (tallyN (d-1) J)
  have f : localAt G d J i (P.t x) := fun _=>h
  have l : 1≤t ∧ t≤P.t x i ∧ P.t x i≤t+(q-1) := level_fit w hi f
  have u : t≤m-q+1 := level_top law w hi f j
  obtain ⟨br,s,y⟩ := a
  have pq := G.pos
  by_cases e : t<G.s b ∨ (t=G.s b ∧ ¬flag G P H J x i b p)
  · have hp : 1≤b := by
      apply Nat.le_of_not_gt;intro q
      have rb : b=0 := by omega
      subst b;rw [G.start] at e s
      rcases e with a|⟨a,z⟩
      · omega
      apply z
      exact flag_first w hi f (by omega) _ _
    have bd : Index r b := ⟨hp,br⟩
    have c : G.startOf b+q≤G.s b := G.gap (by omega) br
    refine ⟨b,Or.inl rfl,⟨bd,by omega,y⟩,bd,?_,?_,?_,?_⟩
    · change _≤t;omega
    · change t≤_;omega
    · change t=_→_;intro;omega
    change t=_→¬flag G P H J x i b p
    intro h;exact (e.resolve_left (by omega)).2
  have hbr : b<r := by
    apply Nat.lt_of_not_ge;intro v
    have eq : b=r := by omega
    subst b
    have a := flag_final law w hi f (by rw [G.finish] at s;omega) j (th (tallyN (d-1) J))
    apply e;rw [G.finish]
    by_cases o : t<m-q+1
    · exact Or.inl o
    exact Or.inr ⟨by omega,a⟩ 
  have bd : Index r (b+1) := ⟨by omega,hbr⟩
  have c := G.step b hbr
  have hl : G.s b≤t := Nat.le_of_not_gt (fun h=>e (Or.inl h))
  refine ⟨b+1,Or.inr rfl,⟨bd,s,by omega⟩,bd,hl,?_,?_,?_⟩
  · change t≤_;omega
  · change t=G.s b→flag G P H J x i b p
    intro z;apply Classical.byContradiction;exact fun n=>e (Or.inr ⟨z,n⟩)
  change t=_→_;intro;omega

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- Two candidate assignments -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {θ : Row}

def hidden (G : Grid m q r K) (d : Nat) (X : Row) :=
  ¬ ∃ i J, Index d i ∧ strict (d-1) J ∧ rest G d J i X

def options (G : Grid m q r K) (X : Row) (a : Bool) : Row :=
  fun i=>if a=true ∧ G.edge (X i) then G.part (X i) else G.idx (X i)

structure Plan (G : Grid m q r K) (P : Board z N m d) (H : Nat) (θ : Row)
    (x : Nat) (D : Row) : Prop where
  safe : Safe G P x
  ok : ∀ i, Index d i → G.ext (D i) (P.t x i)
  posted : ∀ i, Index d i → assign G P H θ (drop i D) x i (D i)

theorem plan_of (law : Law G P) (w : Safe G P x) (th : thresholds H θ)
    (hi : Index d i) (inc : strict (d-1) J) (f : rest G d J i (P.t x)) :
    ∃ a, let D := options G (P.t x) a
         Plan G P H θ x D ∧ strict (d-1) (drop i D) := by
  have c : ∀ j, Index d j → j≠i → G.plain (J (below i j)) (P.t x j) := by
    intro j hj n
    have u := f _ (below_ok hi hj n)
    rwa [dskip,skip_below hi hj n] at u
  have aux : ∀ a, Equal (d-1) J (drop i (options G (P.t x) a)) := by
    intro a h u
    have t := f h u;rw [dskip] at t
    rw [dskip,options,if_neg (fun e=>G.plain_ne t e.2),G.plain_idx t]
  have get : ∃ a, G.ext (options G (P.t x) a i) (P.t x i) ∧
      assign G P H θ J x i (options G (P.t x) a i) := by
    by_cases g : G.edge (P.t x i)
    · obtain ⟨b,e⟩ := g
      obtain ⟨k,o,p,h⟩ := assign_wall law w hi e f inc th
      rcases o with u|u
      · subst k;refine ⟨true,?_⟩
        rw [options,if_pos ⟨rfl,b,e⟩,G.part_eq e]
        exact ⟨p,h⟩
      subst k;refine ⟨false,?_⟩
      rw [options,if_neg (by simp),Grid.idx,G.part_eq e];exact ⟨p,h⟩
    have t := G.plain_of (w.val hi).1 (w.val hi).2 g
    exact ⟨false,G.ext_of t,assign_plain w hi t⟩
  obtain ⟨a,p,g⟩ := get
  have pl : ∀ j, Index d j → j≠i →
      G.plain (options G (P.t x) a j) (P.t x j) := by
    intro j hj n
    have t := c j hj n
    rw [options,if_neg (fun e=>G.plain_ne t e.2),G.plain_idx t];exact t
  refine ⟨a,⟨w,?_,?_⟩,strict_eq inc (aux a)⟩
  · intro j u;by_cases q : j=i
    · subst j;exact p
    exact G.ext_of (pl j u q)
  intro j u;by_cases q : j=i
  · subst j;exact assign_eq g (aux a)
  exact assign_plain w u (pl j u q)

theorem Plan.loc (v : Plan G P H θ x D) (hi : Index d i) :
    localAt G d (drop i D) i (P.t x) := v.safe.at_blocks hi (fun _ h _=>v.ok _ h)

theorem Plan.ord (v : Plan G P H θ x D) : Good d r D := by
  refine ⟨fun _ a b=>(v.ok _ ⟨a,b⟩).1,?_⟩
  intro i j pi ij jd
  have a := v.ok i ⟨pi,by omega⟩
  have b := v.ok j ⟨by omega,jd⟩
  have y := a.2
  have z := b.2
  have p := mono P v.safe.lt pi ij jd
  apply Nat.le_of_not_gt;intro l
  have h := G.before l a.1.2
  have e : G.edge (P.t x i) := ⟨D j,b.1.2,by omega,by omega⟩
  have f : G.edge (P.t x j) := ⟨D j,b.1.2,by omega,by omega⟩
  exact v.safe.solo ⟨i,j,⟨pi,by omega⟩,⟨by omega,jd⟩,by intro eq;subst i;omega,e,f⟩

theorem Plan.clean (v : Plan G P H θ x D) (hi : Index d i) (t : ¬ G.edge (P.t x i)) :
    G.plain (D i) (P.t x i) := by
  have p := G.plain_of (v.safe.val hi).1 (v.safe.val hi).2 t
  rwa [G.plain_ext p (v.ok _ hi)]

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- Identifying the repeated block -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {θ : Row}

def pairAt (d i : Nat) (D : Row) :=
  1≤i ∧ i<d ∧ D i=D (i+1) ∧ strict (d-1) (drop i D)

theorem drop_neighbors (e : D i=D (i+1)) : Equal (d-1) (drop i D) (drop (i+1) D) := by
  intro j hj
  by_cases h : i=j
  · subst j;rw [drop,if_neg (by omega),drop,if_pos (by omega),e]
  unfold drop;split <;> split <;> (first | omega | rfl)

theorem repeat_found (a : Good d r D) (hi : Index d i) (e : strict (d-1) (drop i D))
    (n : ¬strict d D) : ∃ j, pairAt d j D ∧ (i=j ∨ i=j+1) := by
  have u : ∃ j, 1≤j ∧ j<d ∧ D j=D (j+1) := by
    apply Classical.byContradiction;intro t;apply n
    intro j k l y b
    have k1 := a.2 j (j+1) l (by omega) (by omega)
    have k2 := a.2 (j+1) k (by omega) y b
    apply Nat.lt_of_not_ge;intro z
    exact t ⟨j,l,by omega,by omega⟩
  obtain ⟨j,p,q,b⟩ := u
  have t : i=j ∨ i=j+1 := by
    by_cases f : i<j
    · have s := e (j-1) j (by unfold Index at hi;omega) (by omega) (by omega)
      rw [drop,if_neg (by omega),drop,if_neg (by omega),show j-1+1=j by omega] at s
      omega
    by_cases g : j+1<i
    · have s := e j (j+1) p (by omega) (by unfold Index at hi;omega)
      rw [drop,if_pos (by omega),drop,if_pos (by omega)] at s
      omega
    omega
  refine ⟨j,⟨p,q,b,?_⟩,t⟩
  rcases t with o|o
  · subst i;exact e
  subst i;exact strict_eq e (sym_eq (drop_neighbors b))

theorem pair_unique (a : pairAt d i D) (j1 : 1≤j) (jd : j<d) (w : D j=D (j+1)) : j=i := by
  obtain ⟨pi,h,e,t⟩ := a
  rcases Nat.lt_trichotomy j i with l|l|l
  · by_cases p : j+1=i
    · have s := t j i j1 l (by omega)
      rw [drop,if_pos l,drop,if_neg (by omega)] at s
      rw [p] at w;omega
    have s := t j (j+1) j1 (by omega) (by omega)
    rw [drop,if_pos l,drop,if_pos (by omega)] at s;omega
  · exact l
  have s := t (j-1) j (by omega) (by omega) (by omega)
  rw [drop,if_neg (by omega),drop,if_neg (by omega),show j-1+1=j by omega] at s;omega

def apart (i j : Nat) := j≠i ∧ j≠i+1

structure Double (G : Grid m q r K) (P : Board z N m d) (H : Nat) (θ : Row)
    (x i : Nat) (D : Row) : Prop extends Plan G P H θ x D where
  pair : pairAt d i D
  outside : ∀ j, Index d j → apart i j → G.plain (D j) (P.t x j)

theorem classify (law : Law G P) (w : Safe G P x) (th : thresholds H θ)
    (nh : ¬ hidden G d (P.t x)) :
    ∃ a, let D := options G (P.t x) a
         (Plan G P H θ x D ∧ strict d D) ∨ ∃ j, Double G P H θ x j D := by
  obtain ⟨i,J,hi,h,f⟩ := Classical.byContradiction nh
  obtain ⟨a,p,s⟩ := plan_of law w th hi h f
  refine ⟨a,?_⟩
  by_cases y : strict d (options G (P.t x) a)
  · exact Or.inl ⟨p,y⟩
  obtain ⟨j,e,c⟩ := repeat_found p.ord hi s y
  right;refine ⟨j,p,e,?_⟩
  intro k hk g;unfold apart at g
  exact p.clean hk (G.plain_ne (rest_at f hi hk (by omega)))

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- The projection lemma -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {θ : Row}

open Nearby (Tag Panel Valid)
def pairCol (i : Nat) (b : Bool) := if b then i+1 else i

structure Strip (P : Board z N m d) (i l : Nat) (W : Nat → Prop) (f : Nat → Tag) : Prop where
  ok : ∀ x, W x → x<N ∧ Valid (l+1) (f x)
  move : ∀ x y, W x → W y → x<y →
      ((f x).1<(f y).1 ∧ P.c x y=i) ∨ ((f x).2<(f y).2 ∧ P.c x y=i+1)

variable {W : Nat → Prop} {f : Nat → Tag}
namespace Strip
variable (M : Strip P i l W f)
include M

theorem inj (v : W x) (w : W y) (e : f x=f y) : x=y := by
  rcases Nat.lt_trichotomy x y with h|h|h
  · have a := M.move _ _ v w h;rw [e] at a;omega
  · exact h
  have a := M.move _ _ w v h;rw [e] at a;omega

def panel (_M : Strip P i l W f) : Panel where
  live a := ∃ x, W x ∧ f x=a
  edge a b c := ∀ x y, W x → W y → f x=a → f y=b → x<y ∧ P.c x y=pairCol i c
  rule := by
    rintro _ _ ⟨x,u,rfl⟩ ⟨y,v,rfl⟩ e
    have h : ∀ x y, W x → W y → x<y →
        ((f x).1<(f y).1 ∧ ∀ r s, W r → W s → f r=f x → f s=f y → r<s ∧ P.c r s=pairCol i false)
        ∨ ((f x).2<(f y).2 ∧ ∀ r s, W r → W s → f r=f x → f s=f y → r<s ∧ P.c r s=pairCol i true) := by
      intro a b k t l
      rcases _M.move a b k t l with c|c
      · left;refine ⟨c.1,?_⟩
        intro r s w z q p;rw [_M.inj w k q,_M.inj z t p];exact ⟨l,c.2⟩
      right;refine ⟨c.1,?_⟩
      intro r s w z q p;rw [_M.inj w k q,_M.inj z t p];exact ⟨l,c.2⟩
    rcases Nat.lt_trichotomy x y with o|o|o
    · rcases h _ _ u v o with k|k
      · exact Or.inl k
      exact Or.inr (Or.inl k)
    · subst y;contradiction
    exact Or.inr (Or.inr (h _ _ v u o))

theorem mapped (a : 1≤l)
    (many : (l+1)*l/2+Panel.cost p<count N W) :
    ∃ v c, M.panel.Offset (l+1) p v c := by
  let L := (pick N W).map f
  have mem : ∀ x ∈ pick N W, W x := by
    intro x h;exact of_decide_eq_true (List.mem_filter.mp h).2
  have live : ∀ a ∈ L, M.panel.live a := by
    intro e h;obtain ⟨x,u,v⟩ := List.mem_map.mp h
    exact ⟨x,mem _ u,v⟩
  have ok : ∀ a ∈ L, Valid (l+1) a := by
    intro a t;obtain ⟨x,b,rfl⟩ := live _ t;exact (M.ok _ b).2
  have nd : L.Nodup := by
    have e : List.Pairwise (fun (x y : Nat)=>x<y) (pick N W) :=
      List.pairwise_lt_range.filter _
    exact List.pairwise_map.mpr (e.imp_of_mem (fun x y h g=>Nat.ne_of_lt h (M.inj (mem _ x) (mem _ y) g)))
  have b : (l+1)*(l+1-1)/2+Panel.cost p<L.length := by simpa [L,count] using many
  exact Panel.offset (by omega) nd ok live b

theorem path (a : 1≤l) (many : (l+1)*l/2+Panel.cost p<count N W) :
    ∃ R : Row, (∀ j, j≤l → W (R j)) ∧
      (∀ j, j<l → R j<R (j+1) ∧ i≤P.c (R j) (R (j+1)) ∧ P.c (R j) (R (j+1))≤i+1) ∧
      (∀ j, j+1<l → P.c (R j) (R (j+1))≤P.c (R (j+1)) (R (j+2))) ∧
      (f (R 0)).1=0 ∧ (f (R l)).2=l ∧ (f (R l)).1+p≤(f (R 0)).2 := by
  obtain ⟨v,c,h⟩ := M.mapped a many
  have get : ∀ j, ∃ x, j≤l → W x ∧ f x=v j := by
    intro j;by_cases t : j≤l
    · obtain ⟨x,y,u⟩ := h.live j (by omega);exact ⟨x,fun _=>⟨y,u⟩⟩
    exact ⟨0,fun w=>False.elim (t w)⟩
  let R := fun j=>Classical.choose (get j)
  have atj : ∀ j, j≤l → W (R j) ∧ f (R j)=v j := fun j=>Classical.choose_spec (get j)
  have step : ∀ j, j<l → R j<R (j+1) ∧ P.c (R j) (R (j+1))=pairCol i (c j) := by
    intro j u
    have w := atj j (by omega);have z := atj (j+1) u
    exact (h.step j (by omega)).1 _ _ w.1 z.1 w.2 z.2
  refine ⟨R,fun j u=>(atj j u).1,?_,?_,?_⟩
  · intro j u
    have e := step j u
    unfold pairCol at e;split at e <;> omega
  · intro j u
    rw [(step j (by omega)).2,(step (j+1) u).2]
    have e := h.mono j (by omega)
    unfold pairCol;split
    · next r=>rw [if_pos (e r)];omega
    split <;> omega
  rw [(atj 0 (by omega)).2,(atj l (by omega)).2];exact h.ends

end Strip

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- Chains in a group -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {θ : Row}

def outside (d i : Nat) (X Y : Row) := ∀ j, Index d j → apart i j → X j=Y j

def group (G : Grid m q r K) (P : Board z N m d) (H : Nat) (θ : Row)
    (i k : Nat) (X : Row) (x : Nat) :=
  ∃ D, Double G P H θ x i D ∧ D i=k ∧ outside d i (P.t x) X

def pile (G : Grid m q r K) (P : Board z N m d) (H : Nat) (θ : Row)
    (i : Nat) (D X : Row) (x : Nat) :=
  Double G P H θ x i D ∧ outside d i (P.t x) X

theorem group_eq (a : outside d i X Y) :
    group G P H θ i k X=group G P H θ i k Y := by
  funext y;apply propext
  constructor <;> rintro ⟨D,u,t,b⟩
  · exact ⟨D,u,t,fun j h e=>Eq.trans (b j h e) (a j h e)⟩
  exact ⟨D,u,t,fun j h e=>Eq.trans (b j h e) (a j h e).symm⟩

theorem Double.eq (v : Double G P H θ x i D) (w : Double G P H θ y i J)
    (e : D i=J i) (a : Blocks.outside d i (P.t x) (P.t y)) : Equal d D J := by
  intro j h
  by_cases l : j=i
  · subst j;exact e
  by_cases u : j=i+1
  · subst j;rw [←v.pair.2.2.1,←w.pair.2.2.1,e]
  rw [←G.plain_idx (v.outside j h ⟨l,u⟩),a j h ⟨l,u⟩,G.plain_idx (w.outside j h ⟨l,u⟩)]

theorem Double.replace (v : Double G P H θ x i D) (e : Equal d D J) :
    Double G P H θ x i J := by
  obtain ⟨p,t,b,u⟩ := v.pair
  refine ⟨⟨v.safe,?_,?_⟩,⟨p,t,?_,strict_eq u (drop_eq e i)⟩,?_⟩
  · intro j h;rw [←e j h];exact v.ok _ h
  · intro j h;rw [←e j h];exact assign_eq (v.posted _ h) (drop_eq e j)
  · rw [←e i ⟨p,by omega⟩,←e (i+1) ⟨by omega,t⟩,b]
  intro j h a;rw [←e j h];exact v.outside _ h a

theorem group_pile (v : Double G P H θ x i D) :
    group G P H θ i (D i) (P.t x)=pile G P H θ i D (P.t x) := by
  funext y;apply propext
  constructor
  · rintro ⟨J,t,e,a⟩
    exact ⟨t.replace (t.eq v e a),a⟩
  rintro ⟨w,t⟩;exact ⟨D,w,rfl,t⟩

theorem line_inc (f : Line P x y i l) (h : i≤j) : Line P x y j l := by
  rcases f with a|⟨b,c,t,v⟩
  · exact Or.inl a
  exact Or.inr ⟨b,c,t,Nat.le_trans v h⟩

theorem line_path (up : Rise P) (R : Row) (v : Line P x (R 0) i n)
    (a : ∀ j, j≤l → R j<N)
    (b : ∀ j, j<l → R j<R (j+1) ∧ i≤P.c (R j) (R (j+1)) ∧ P.c (R j) (R (j+1))≤i+1)
    (c : ∀ j, j+1<l → P.c (R j) (R (j+1))≤P.c (R (j+1)) (R (j+2))) :
    Line P x (R l) (i+1) (n+l) := by
  have step : ∀ j, j<l → Line P x (R (j+1)) (P.c (R j) (R (j+1))) (n+j+1) := by
    intro j;induction j with
    | zero =>
      intro h
      have e := b 0 h
      exact line_add up (line_inc v e.2.1) e.1 (a 1 h) rfl
    | succ j ih =>
      intro h
      exact line_add up (line_inc (ih (by omega)) (c j h)) (b _ h).1 (a _ h) rfl
  cases l with
  | zero => exact line_inc v (by omega)
  | succ l => exact line_inc (step l (by omega)) (b _ (by omega : l<l+1)).2.2

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- Projection to a triangular panel -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {θ : Row}

namespace Double
variable (dou : Double G P H θ x i D)
include dou

theorem first : Index d i := ⟨dou.pair.1,Nat.le_of_lt dou.pair.2.1⟩
theorem last : Index d (i+1) := ⟨by omega,dou.pair.2.1⟩
theorem block : Index r (D i) := (dou.ok i dou.first).1

theorem local2 : localAt G d (drop i D) (i+1) (P.t x) := by
  intro e
  exact rest_equal (dou.toPlan.loc dou.last e) (sym_eq (drop_neighbors dou.pair.2.2.1))

theorem post1 : assign G P H θ (drop i D) x i (D i) := dou.posted i dou.first
theorem post2 : assign G P H θ (drop i D) x (i+1) (D i) := by
  have w := dou.posted (i+1) dou.last
  rw [←dou.pair.2.2.1] at w
  exact assign_eq w (sym_eq (drop_neighbors dou.pair.2.2.1))

theorem two :
    G.startOf (D i)≤level G P (drop i D) x i ∧
    level G P (drop i D) x i≤level G P (drop i D) x (i+1) ∧
    level G P (drop i D) x (i+1)≤G.s (D i) :=
  ⟨dou.post1.2.1,level_mono dou.safe dou.first dou.last (by omega) (refl_eq _ _),dou.post2.2.2.1⟩
end Double

def tags (G : Grid m q r K) (P : Board z N m d) (D : Row) (i x : Nat) : Nearby.Tag :=
  (level G P (drop i D) x i-G.startOf (D i),
   level G P (drop i D) x (i+1)-G.startOf (D i))

theorem projection (law : Law G P) (D X : Row) (i H : Nat) (θ : Row) :
    Strip P i (G.width (D i)) (pile G P H θ i D X) (tags G P D i) := by
  constructor
  · intro x v
    have b := v.1.two
    refine ⟨v.1.safe.lt,?_⟩
    unfold Nearby.Valid tags Grid.width;dsimp only;omega
  intro x y v w l
  have p := P.gc l w.1.safe.lt
  have u := v.1.two
  have t := w.1.two
  unfold tags;dsimp only
  by_cases c : P.c x y=i
  · have := level_next law v.1.safe w.1.safe l c (v.1.toPlan.loc v.1.first)
      (refl_eq _ (drop i D))
    exact Or.inl ⟨by omega,c⟩
  by_cases e : P.c x y=i+1
  · have := level_next law v.1.safe w.1.safe l e v.1.local2 (refl_eq _ _)
    exact Or.inr ⟨by omega,e⟩
  have a := v.2 _ p ⟨c,e⟩
  have b := w.2 _ p ⟨c,e⟩
  have h := P.step l w.1.safe.lt;omega

theorem no_cost (p : 1≤k) (a : j≠k) : owed q r H k j=owed q r H (k-1) j := by
  unfold owed;split <;> split <;> (first | omega | rfl)

theorem advance {s : Nat} (a : Double G P H θ x i D) (_b : Double G P H θ y i D)
    (v : outside d i (P.t x) X) (w : outside d i (P.t y) X)
    (u : P.t y i+budget q r H≤P.t x (i+1)+q)
    (h : Index (d-1) j)
    (p : drop i (P.t x) j+owed q r H (D i-1) (drop i D j) ≤ t+q*(D i-1)+s) :
    drop (i+1) (P.t y) j+owed q r H (D i) (drop i D j) ≤ t+q*(D i)+s := by
  have ik := a.block.1
  have qk : q*(D i)=q*(D i-1)+q := by
    conv => lhs;rhs;rw [←Nat.sub_add_cancel ik]
    rw [Nat.mul_add,Nat.mul_one]
  rw [qk]
  have ii : Index (d-1) i := ⟨a.pair.1,by have := a.pair.2.1;omega⟩
  have z : drop i D i=D i := by rw [drop,if_neg (by omega),←a.pair.2.2.1]
  by_cases e : j=i
  · subst j
    rw [drop,if_neg (by omega),z,owed,if_neg (by omega)] at p
    rw [drop,if_pos (by omega),z,owed,if_pos (by omega)]
    omega
  have ne : drop i D j≠D i := by
    rw [←z]
    rcases Nat.lt_trichotomy j i with f|f|f
    · exact Nat.ne_of_lt (a.pair.2.2.2 j i h.1 f ii.2)
    · contradiction
    exact (Nat.ne_of_lt (a.pair.2.2.2 i j ii.1 f h.2)).symm
  rw [no_cost ik ne]
  have eq : drop (i+1) (P.t y) j=drop i (P.t x) j := by
    have hj := skip_ok a.first h
    rw [dskip,dskip,show skip (i+1) j=skip i j by
        unfold skip;split <;> split <;> (first | omega | rfl)]
    have ap : apart i (skip i j) := by unfold apart skip;split <;> omega
    rw [v _ hj ap,w _ hj ap]
  rw [eq];omega

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks

/- Capacity of a group -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {θ : Row}

def tri (n : Nat) := (n+1)*n/2

theorem pile_bound (law : Law G P) (v : Double G P H θ x i D) (X : Row) :
    count N (pile G P H θ i D X)≤tri (G.width (D i))+Nearby.Panel.cost (budget q r H) := by
  let k := D i
  let n := G.width k
  let J := drop i D
  let p := θ (tallyN (d-1) J)
  have ki : Index r k := v.block
  have a : 1≤n := Nat.le_trans G.pos (G.width_pos ki)
  have e : G.startOf k+n=G.s k := G.width_eq ki
  apply Nat.le_of_not_gt;intro u
  obtain ⟨R,t,step,inc,lo,hi,shift⟩ := (projection law D X i H θ).path a u
  have b := t 0 (by omega)
  have c := t n (Nat.le_refl _)
  have left := b.1.two
  have right := c.1.two
  change level G P J (R 0) i-G.startOf k=0 at lo
  change level G P J (R n) (i+1)-G.startOf k=n at hi
  change level G P J (R n) i-G.startOf k+budget q r H ≤
      level G P J (R 0) (i+1)-G.startOf k at shift
  change G.startOf k≤level G P J (R 0) i ∧
    level G P J (R 0) i≤level G P J (R 0) (i+1) ∧ _ at left
  change G.startOf k≤level G P J (R n) i ∧
    level G P J (R n) i≤level G P J (R n) (i+1) ∧ level G P J (R n) (i+1)≤G.s k at right
  have l : flag G P H J (R 0) i (k-1) p :=
    b.1.post1.2.2.2.1 (by change level G P J (R 0) i=G.startOf k;omega)
  have h : ¬flag G P H J (R n) (i+1) k p :=
    c.1.post2.2.2.2.2 (by change level G P J (R n) (i+1)=G.s k;omega)
  have fee : P.t (R n) i+budget q r H≤P.t (R 0) (i+1)+q := by
    have j : Band (q-1) (P.t (R n) i) (level G P J (R n) i) :=
      level_fit c.1.safe c.1.first (c.1.toPlan.loc c.1.first)
    have z : Band (q-1) (P.t (R 0) (i+1)) (level G P J (R 0) (i+1)) :=
      level_fit b.1.safe b.1.last b.1.local2
    unfold Band at j z;have := G.pos;omega
  obtain ⟨s,o,v,w⟩ := l
  have d := line_path law.up R v (l:=n) (fun j y=>(t _ y).1.safe.lt) step inc
  have z : G.s (k-1)-1+n=G.s k-1 := by
    have h : 1≤G.startOf k := G.lo (by have := ki.2;omega)
    unfold Grid.startOf at h e;omega
  rw [z] at d
  apply h
  refine ⟨s,o,d,?_⟩
  intro j hj
  exact advance b.1 c.1 b.2 c.2 fee hj (w j hj)

theorem group_bound (law : Law G P) (v : Double G P H θ x i D) :
    count N (group G P H θ i (D i) (P.t x))≤
      tri (G.width (D i))+Nearby.Panel.cost (budget q r H) := by
  rw [group_pile v];exact pile_bound law v _

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- Three nonconstant equations are necessary for failure -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {θ : Row}

abbrev Mask := Nat → Prop
abbrev System := Nat → Mask → Prop

def decreasing (d : Nat) (F : System) :=
  ∀ i, Index d i → ∀ X Y : Mask, (∀ j, Index d j → j≠i → X j → Y j) → F i Y → F i X
def live (F : System) (i : Nat) := F i (fun _=>False) ∧ ¬F i (fun _=>True)
def solved (d : Nat) (F : System) (X : Mask) := ∀ i, Index d i → (X i ↔ F i X)
def three (d : Nat) (F : System) :=
  ∃ i j k, Index d i ∧ Index d j ∧ Index d k ∧ i≠j ∧ i≠k ∧ j≠k ∧
    live F i ∧ live F j ∧ live F k

variable {F : System}
theorem base (s : decreasing d F) (a : Index d i) (Y : Mask) :
    F i Y → F i (fun _=>False) := s _ a _ Y (fun _ _ _ h=>False.elim h)

theorem end_of (s : decreasing d F) (a : Index d i) (Y : Mask)
    (h : F i (fun _=>False)) (n : ¬F i Y) : live F i :=
  ⟨h,fun e=>n (s _ a Y (fun _=>True) (fun _ _ _ _=>trivial) e)⟩

theorem stuck (s : decreasing d F) (n : ¬∃ X, solved d F X) : three d F := by
  let A := fun i=>F i (fun _=>False)
  have first : ∃ i, Index d i ∧ A i ∧ ¬F i A := by
    apply Classical.byContradiction;intro z
    apply n;refine ⟨A,fun i h=>⟨?_,base s h _⟩⟩
    intro a;apply Classical.byContradiction;exact fun e=>z ⟨i,h,a,e⟩
  obtain ⟨i,hi,a,p⟩ := first
  let B := fun j=>j≠i ∧ A j
  have settle : ¬F i B := fun e=>p (s _ hi A B (fun _ _ ne y=>⟨ne,y⟩) e)
  have second : ∃ j, Index d j ∧ B j ∧ ¬F j B := by
    apply Classical.byContradiction;intro z
    apply n;refine ⟨B,?_⟩
    intro j h
    constructor
    · intro b;apply Classical.byContradiction;exact fun e=>z ⟨j,h,b,e⟩
    intro b
    exact ⟨fun e=>settle (e ▸ b),base s h B b⟩
  obtain ⟨j,hj,b,f⟩ := second
  let C := fun k=>k≠j ∧ B k
  let D := fun k=>(k=i ∧ F i C) ∨ C k
  have fixi : D i ↔ F i D := by
    constructor
    · rintro (⟨_,t⟩|t)
      · apply s _ hi D C _ t
        intro k _ y w;exact w.resolve_left (fun e=>y e.1)
      exact False.elim (t.2.1 rfl)
    intro e;exact Or.inl ⟨rfl,s _ hi C D (fun _ _ _ w=>Or.inr w) e⟩
  have fixj : D j ↔ F j D := by
    constructor
    · rintro (t|t)
      · exact False.elim (b.1 t.1)
      exact False.elim (t.1 rfl)
    intro e;exact False.elim (f (s _ hj B D (fun _ _ u v=>Or.inr ⟨u,v⟩) e))
  apply Classical.byContradiction;intro z
  apply n;refine ⟨D,?_⟩
  intro k h
  by_cases y : k=i
  · subst k;exact fixi
  by_cases w : k=j
  · subst k;exact fixj
  constructor
  · intro e
    have c := (e.resolve_left (fun v=>y v.1)).2.2
    apply Classical.byContradiction;intro u
    exact z ⟨i,j,k,hi,hj,h,b.1.symm,Ne.symm y,Ne.symm w,end_of s hi A a p,
      end_of s hj B b.2 f,end_of s h D c u⟩
  intro e;exact Or.inr ⟨w,y,base s h D e⟩

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- Critical thresholds -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {θ : Row}

def levels (G : Grid m q r K) (P : Board z N m d) (D : Row) (x : Nat) : Row :=
  fun i=>level G P (drop i D) x i

def values (T : Row) (X : Mask) : Row := fun i=>T i-1+bit (X i)

def key (d : Nat) (D : Row) (i : Nat) := tallyN (d-1) (drop i D)

def reach (G : Grid m q r K) (P : Board z N m d) (H : Nat)
    (D : Row) (x i p : Nat) (X : Mask) :=
  let T := levels G P D x
  token G P H (drop i D) x i (T i) (D i-1) p (drop i (values T X))

def equations (G : Grid m q r K) (P : Board z N m d) (H : Nat)
    (θ D : Row) (x : Nat) : System := fun i=>reach G P H D x i (θ (key d D i))

theorem key_distinct (s : strict d D) (a : Index d i) (b : Index d j) (n : i≠j) :
    key d D i≠key d D j := by
  have u := drop_total a D
  have v := drop_total b D
  unfold key
  rcases Nat.lt_trichotomy i j with e|e|e
  · have := s _ _ a.1 e b.2;omega
  · contradiction
  have := s _ _ b.1 e a.2;omega

theorem values_le (T : Row) (X : Mask) (j : Nat) :
    T j-1≤values T X j ∧ values T X j≤T j-1+1 := by
  unfold values bit;split <;> omega

theorem rule (G : Grid m q r K) (P : Board z N m d) (H : Nat) (θ D : Row) (x : Nat) :
    decreasing d (equations G P H θ D x) := by
  intro i hi a b m h
  apply token_move h (refl_eq _ _)
  intro j hj
  have f := m _ (skip_ok hi hj) (skip_ne _ _)
  rw [dskip,dskip]
  unfold values bit
  split <;> split <;> (first | omega | contradiction | exact False.elim (by solve_by_elim))

theorem allowance {A B : Mask} (u : reach G P H D x i a A) (l : a<b) :
    reach G P H D x i b B := by
  apply token_move u (refl_eq _ _)
  intro j _
  rw [dskip,dskip]
  have := values_le (levels G P D x) A (skip i j)
  have := values_le (levels G P D x) B (skip i j)
  omega

def critical (G : Grid m q r K) (P : Board z N m d) (H : Nat) (D : Row)
    (x i a : Nat) :=
  reach G P H D x i a (fun _=>False) ∧ ¬reach G P H D x i a (fun _=>True)

theorem critical_unique (u : critical G P H D x i a) (v : critical G P H D x i b) :
    a=b := by
  rcases Nat.lt_trichotomy a b with l|l|l
  · exact False.elim (v.2 (allowance u.1 l))
  · exact l
  exact False.elim (u.2 (allowance v.1 l))

theorem crit (A : Prop) (p : A) : bit A=1 := if_pos p
theorem notcrit (A : Prop) (p : ¬A) : bit A=0 := if_neg p

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- At the ends of a block -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {θ : Row}

variable {A B : Mask}

theorem Plan.range (v : Plan G P H θ x D) (h : Index d i) :
    Band (q-1) (P.t x i) (levels G P D x i) := level_fit v.safe h (v.loc h)

theorem Plan.passive (v : Plan G P H θ x D) (h : Index d i) (A : Mask) :
    values (levels G P D x) A i≤P.t x i ∧ P.t x i≤values (levels G P D x) A i+q := by
  have u := v.range h
  have := values_le (levels G P D x) A i
  have := G.pos
  unfold Band at u;omega

theorem Plan.enter (v : Plan G P H θ x D) (h : Index d i) (A : Mask)
    (eq : levels G P D x i=G.startOf (D i)) : equations G P H θ D x i A := by
  have a := (v.posted i h).2.2.2.1 eq
  unfold equations reach
  dsimp only;rw [eq]
  apply token_move a (refl_eq _ _)
  intro j hj;rw [dskip,dskip];exact Nat.add_le_add_right (v.passive (skip_ok h hj) A).1 _

theorem Plan.leave (v : Plan G P H θ x D) (s : strict d D) (h : Index d i) (A : Mask)
    (eq : levels G P D x i=G.s (D i)) : ¬equations G P H θ D x i A := by
  intro z
  apply (v.posted i h).2.2.2.2 eq
  unfold equations reach at z;dsimp only at z
  rw [eq] at z
  obtain ⟨w,f,a,p⟩ := z
  refine ⟨w,f,a,?_⟩
  intro j hj
  have e := p j hj
  have u := v.passive (skip_ok h hj) A
  have c : drop i D j≠D i := by
    rw [dskip]
    have w := skip_ok h hj
    rcases Nat.lt_trichotomy (skip i j) i with b|b|b
    · exact Nat.ne_of_lt (s _ _ w.1 b h.2)
    · exact False.elim (skip_ne _ _ b)
    exact Ne.symm (Nat.ne_of_lt (s _ _ h.1 b w.2))
  have lo := (v.ok _ h).1.1
  have t : q*D i=q*(D i-1)+q := by
    conv => lhs;rhs;rw [←Nat.sub_add_cancel lo]
    rw [Nat.mul_add,Nat.mul_one]
  rw [no_cost lo c,t,dskip i j (P.t x)]
  rw [dskip i j (values _ _)] at e
  unfold key at e;omega

def placed (G : Grid m q r K) (d : Nat) (D X : Row) := ∀ i, Index d i → G.cell (D i) (X i)

theorem compressed (v : Plan G P H θ x D) (s : strict d D)
    (a : solved d (equations G P H θ D x) A) :
    placed G d D (values (levels G P D x) A) := by
  intro i h
  let z := levels G P D x i
  have r := v.posted _ h
  have low : G.startOf (D i)≤z := r.2.1
  have high : z≤G.s (D i) := r.2.2.1
  have bounds : z-1≤values (levels G P D x) A i ∧ values (levels G P D x) A i≤z-1+1 :=
    values_le (levels G P D x) A i
  have pos : 1≤z := (v.range h).1
  refine ⟨r.1,?_,?_⟩
  · by_cases e : z=G.startOf (D i)
    · have g := (a i h).2 (v.enter h A e)
      change _≤z-1+bit (A i)
      rw [crit _ g];omega
    omega
  by_cases e : z=G.s (D i)
  · have g : ¬A i := fun p=>v.leave s h A e ((a _ h).1 p)
    change z-1+bit (A i)<_
    rw [notcrit _ g];omega
  omega

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- Injection for distinct blocks -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {θ : Row}

theorem placed_equal (u : placed G d D X) (v : placed G d J Y) (e : Equal d X Y) :
    Equal d D J := by
  intro j h;rw [←G.idx_eq (u j h),e j h,G.idx_eq (v j h)]

theorem placed_good (u : placed G d D X) (v : Good d r D)
    (eq : ∀ i j, 1≤i → i<j → j≤d → D i=D j → X i≤X j) : Good d (m-q) X := by
  constructor
  · intro i h k
    have c := u i ⟨h,k⟩
    have l : 1≤G.startOf (D i) := G.lo (by have := c.1.2;omega)
    have s := G.hi c.1.2
    have := c.2;omega
  intro i j h a b
  by_cases l : i=j
  · subst i;omega
  by_cases f : D i=D j
  · exact eq i j h (by omega) b f
  have t := v.2 i j h a b
  have x := (u i ⟨h,by omega⟩).2
  have y := (u j ⟨by omega,b⟩).2
  have := G.before (show D i<D j by omega) (by have := v.1 j (by omega) b;omega)
  omega

def single (G : Grid m q r K) (P : Board z N m d) (H : Nat) (θ : Row)
    (x : Nat) (X : Row) :=
  ∃ D A, Plan G P H θ x D ∧ strict d D ∧ solved d (equations G P H θ D x) A ∧
    X=values (levels G P D x) A

theorem single_good (a : single G P H θ x X) :
    Good d (m-q) X ∧ ∃ D, strict d D ∧ placed G d D X := by
  obtain ⟨D,A,p,h,v,rfl⟩ := a
  have f := compressed p h v
  exact ⟨placed_good f p.ord (fun _ _ i j k e=>Nat.ne_of_lt (h _ _ i j k) e |>.elim),D,h,f⟩

theorem single_disjoint (law : Law G P) (u : single G P H θ x X) (v : single G P H θ y Y)
    (l : x<y) (e : Equal d X Y) : False := by
  obtain ⟨D,A,a,f,z,rfl⟩ := u
  obtain ⟨J,B,b,g,t,rfl⟩ := v
  have h := placed_equal (compressed a f z) (compressed b g t) e
  let i := P.c x y
  have hi : Index d i := P.gc l b.safe.lt
  have eq := drop_eq h i
  have step : levels G P D x i<levels G P J y i :=
    level_next law a.safe b.safe l rfl (a.loc hi) eq
  have px := (a.range hi).1
  have py := (b.range hi).1
  have k := e i hi
  unfold values at k
  have ex : A i ∧ ¬B i ∧ levels G P J y i=levels G P D x i+1 := by
    by_cases p : A i
    · rw [crit _ p] at k
      by_cases q : B i
      · rw [crit _ q] at k;omega
      rw [notcrit _ q] at k;exact ⟨p,q,by omega⟩
    rw [notcrit _ p] at k;omega
  have co : token G P H (drop i D) x i (levels G P D x i) (D i-1) (θ (key d D i))
      (drop i (values (levels G P D x) A)) := (z i hi).1 ex.1
  have r := token_add law co px l b.safe.lt rfl
  apply ex.2.1;apply (t _ hi).2
  unfold equations reach key;dsimp only
  rw [ex.2.2,←h _ hi,←total_eq eq]
  apply token_move r eq
  intro j hj;rw [drop_eq e i j hj];exact Nat.le_refl _

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- Uniform sums over thresholds -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {θ : Row}

theorem sum_m (u : Nat) (f : Row) (n : Nat) :
    sumN n (fun i=>u*f i)=u*sumN n f := by
  induction n with
  | zero => rw [sumN,sumN,Nat.mul_zero]
  | succ n ih => rw [sumN,ih,sumN,Nat.mul_add]

theorem sum_eq {f g : Row} (e : ∀ i, i<n → f i=g i) : sumN n f=sumN n g :=
  Nat.le_antisymm (sumLe (fun i h=>Nat.le_of_eq (e i h)))
    (sumLe (fun i h=>Nat.le_of_eq (e i h).symm))

theorem exchange (m n : Nat) (f : Nat → Row) :
    sumN m (fun i=>sumN n (f i))=sumN n (fun j=>sumN m (fun i=>f i j)) := by
  induction m with
  | zero => simp [sumN,sumConst]
  | succ m ih =>
    rw [sumN,ih]
    exact (sumAdd n (fun j=>sumN m (fun i=>f i j)) (f m)).symm

def av (H : Nat) : Nat → (Row → Nat) → Nat
  | 0,f => f (fun _=>0)
  | n+1,f => sumN (H+1) (fun a=>av H n (fun θ=>f (setAt θ n a)))

variable {f g : Row → Nat}

theorem av_le (a : ∀ θ, thresholds H θ → f θ≤g θ) : av H n f≤av H n g := by
  induction n generalizing f g with
  | zero => exact a _ (fun _=>Nat.zero_le _)
  | succ n ih =>
    rw [av,av];apply sumLe
    intro i l;apply ih
    intro θ h;apply a
    intro j;unfold setAt;split
    · omega
    exact h _

theorem av_add (H n : Nat) (f g : Row → Nat) :
    av H n (fun θ=>f θ+g θ)=av H n f+av H n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [av,ih,sumAdd]

theorem av_scale (H n c : Nat) (f : Row → Nat) :
    av H n (fun θ=>c*f θ)=c*av H n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [av,ih,sum_m]

theorem av_const (H n c : Nat) :
    av H n (fun _=>c)=c*av H n (fun _=>1) := by
  rw [←av_scale];simp

theorem av_pos (H n : Nat) : 0<av H n (fun _=>1) := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [av,sumConst];exact Nat.mul_pos (by omega) ih

theorem av_sum (H n k : Nat) (F : Nat → Row → Nat) :
    av H n (fun θ=>sumN k (fun i=>F i θ))=sumN k (fun i=>av H n (F i)) := by
  induction k with
  | zero => rw [sumN];simp only [sumN];rw [av_const,Nat.zero_mul]
  | succ k ih =>
    simp only [sumN,av_add,ih]

theorem twice_at (θ : Row) (i a b : Nat) :
    setAt (setAt θ i a) i b=setAt θ i b := by
  funext j;unfold setAt;split <;> rfl

theorem commute (θ : Row) (a b : Nat) (ne : i≠j) :
    setAt (setAt θ i a) j b=setAt (setAt θ j b) i a := by
  funext l;unfold setAt;split <;> split <;> (first | rfl | omega)

theorem resample (f : Row → Nat) (H : Nat) (h : i<n) :
    (H+1)*av H n f=av H n (fun θ=>sumN (H+1) (fun a=>f (setAt θ i a))) := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    rw [av,av]
    by_cases eq : i=n
    · subst i
      simp only [twice_at]
      rw [sumConst,av_sum]
    rw [←sum_m]
    apply sum_eq;intro b _
    rw [ih _ (by omega)]
    simp only [commute (i:=i) (j:=n) _ _ _ eq]

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- Resampling three distinct keys -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {θ : Row}

def freq (H n : Nat) (A : Row → Prop) := av H n (fun θ=>bit (A θ))
def totalWays (H n : Nat) := av H n (fun _=>1)
def cube (H : Nat) := (H+1)*((H+1)*(H+1))

variable {A B C : Row → Prop}
theorem fmono (a : ∀ θ, A θ → B θ) : freq H n A≤freq H n B := by
  apply av_le;intro θ _
  apply bitLe;exact a _

theorem fsum (a : ∀ θ, A θ → B θ ∨ C θ) :
    freq H n A≤freq H n B+freq H n C := by
  unfold freq;rw [←av_add]
  apply av_le;intro θ _
  by_cases h : A θ
  · rcases a _ h with u|u
    · rw [crit _ h,crit _ u];omega
    rw [crit _ h,crit _ u];omega
  rw [notcrit _ h];omega

theorem empty (a : ∀ θ, ¬A θ) : freq H n A=0 := by
  unfold freq;simp only [notcrit _ (a _)]
  rw [av_const,Nat.zero_mul]

theorem full (A : Row → Prop) : freq H n A ≤ totalWays H n := by
  apply av_le;intro θ _;unfold bit;split <;> omega

theorem hit_at_most_one (p : Nat → Prop) (n : Nat) (u : ∀ a b, p a → p b → a=b) :
    sumN n (fun a=>bit (p a))≤1 := by
  by_cases e : ∃ i, i<n ∧ p i
  · obtain ⟨i,h,w⟩ := e
    rw [←oneSum n i 1 h]
    apply sumLe;intro j _
    by_cases t : p j
    · rw [if_pos (u _ _ t w),crit _ t];omega
    rw [notcrit _ t];omega
  have h := sumLe (n:=n) (f:=fun a=>bit (p a)) (g:=fun _=>0) (by
    intro i hi;dsimp only;rw [notcrit _ (fun a=>e ⟨i,hi,a⟩)];omega)
  rw [sumConst,Nat.mul_zero] at h;omega

theorem remove_key (a : i<n)
    (u : ∀ θ b c, A (setAt θ i b) → A (setAt θ i c) → b=c)
    (v : ∀ θ b, A (setAt θ i b) → B θ) :
    (H+1)*freq H n A≤freq H n B := by
  unfold freq;rw [resample _ _ a]
  apply av_le;intro θ _
  by_cases b : B θ
  · rw [crit _ b];exact hit_at_most_one _ _ (u θ)
  have t : ∀ i', ¬ A (setAt θ i i') := fun j w=>b (v _ _ w)
  simp only [notcrit _ (t _),notcrit _ b,sumConst,Nat.mul_zero,Nat.le_refl]

theorem sample_three {p q r : Nat → Prop}
    (a : i<n) (b : j<n) (c : k<n) (h : i≠j) (l : i≠k) (t : j≠k)
    (u : ∀ x y, p x → p y → x=y) (v : ∀ x y, q x → q y → x=y)
    (w : ∀ x y, r x → r y → x=y) :
    cube H*freq H n (fun θ=>p (θ i) ∧ q (θ j) ∧ r (θ k))≤totalWays H n := by
  have x : (H+1)*freq H n (fun θ=>p (θ i) ∧ q (θ j) ∧ r (θ k))≤
      freq H n (fun θ=>q (θ j) ∧ r (θ k)) := by
    apply remove_key a
    · intro θ x y f g
      exact u x y (by simpa only [selfat] using f.1) (by simpa only [selfat] using g.1)
    intro θ x g
    simpa only [away _ _ h.symm,away _ _ l.symm] using g.2
  have y : (H+1)*freq H n (fun θ=>q (θ j) ∧ r (θ k))≤freq H n (fun θ=>r (θ k)) := by
    apply remove_key b
    · intro θ x y f g
      exact v x y (by simpa only [selfat] using f.1) (by simpa only [selfat] using g.1)
    intro θ x g;simpa only [away _ _ t.symm] using g.2
  have z : (H+1)*freq H n (fun θ=>r (θ k))≤freq H n (fun _=>True) := by
    apply remove_key c
    · intro θ x y f g
      exact w x y (by simpa only [selfat] using f) (by simpa only [selfat] using g)
    exact fun _ _ _=>trivial
  unfold cube;rw [Nat.mul_assoc (H+1) ((H+1)*(H+1)),Nat.mul_assoc (H+1) (H+1)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ x) y))
    (Nat.le_trans z (full _))

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- Counting triples -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {θ : Row}

abbrev Event := Row → Prop
def small (H n : Nat) (A : Event) (u : Nat) := cube H*freq H n A≤u

variable {A B C : Event}

theorem none (h : ∀ θ, ¬A θ) : small H n A 0 := by
  unfold small;rw [empty h,Nat.mul_zero];omega

theorem union (a : small H n A u) (b : small H n B v)
    (c : ∀ θ, C θ → A θ ∨ B θ) : small H n C (u+v) := by
  unfold small
  apply Nat.le_trans (Nat.mul_le_mul_left _ (fsum c))
  rw [Nat.mul_add];exact Nat.add_le_add a b

theorem any1 {F : Nat → Event} (b : ∀ i, Index d i → small H n (F i) u) :
    small H n (fun θ=>∃ i, Index d i ∧ F i θ) (choose d 1*u) := by
  induction d with
  | zero =>
    rw [choose,Nat.zero_mul]
    apply none; rintro _ ⟨_,⟨_,_⟩,_⟩;omega
  | succ d ih =>
    rw [choose,choose,Nat.add_mul,Nat.one_mul]
    apply union (b (d+1) ⟨by omega,by omega⟩) (ih (fun i h=>b i ⟨h.1,by have := h.2;omega⟩))
    rintro θ ⟨i,⟨a,e⟩,v⟩
    by_cases t : i=d+1
    · subst i;exact Or.inl v
    exact Or.inr ⟨i,⟨a,by omega⟩,v⟩

theorem any2 {F : Nat → Nat → Event} (b : ∀ i j, 1≤i → i<j → j≤d → small H n (F i j) u) :
    small H n (fun θ=>∃ i j, 1≤i ∧ i<j ∧ j≤d ∧ F i j θ) (choose d 2*u) := by
  induction d with
  | zero =>
    rw [choose,Nat.zero_mul]
    apply none;rintro _ ⟨_,_,_,_,_,_⟩;omega
  | succ d ih =>
    rw [choose,Nat.add_mul]
    have a := any1 (F:=fun i=>F i (d+1)) (d:=d) (fun i h=>b i _ h.1 (by have := h.2;omega) (by omega))
    apply union a (ih (fun _ _ h j k=>b _ _ h j (by omega)))
    rintro θ ⟨i,j,t,w,h,v⟩
    by_cases s : j=d+1
    · subst j;exact Or.inl ⟨i,⟨t,by omega⟩,v⟩
    exact Or.inr ⟨i,j,t,w,by omega,v⟩

theorem any3 {F : Nat → Nat → Nat → Event}
    (b : ∀ i j k, 1≤i → i<j → j<k → k≤d → small H n (F i j k) u) :
    small H n (fun θ=>∃ i j k, 1≤i ∧ i<j ∧ j<k ∧ k≤d ∧ F i j k θ) (choose d 3*u) := by
  induction d with
  | zero =>
    rw [choose,Nat.zero_mul]
    apply none;rintro _ ⟨_,_,_,_,_,_,_,_⟩;omega
  | succ d ih =>
    rw [choose,Nat.add_mul]
    have a := any2 (F:=fun i j=>F i j (d+1)) (d:=d)
      (fun i j h e l=>b i j _ h e (by omega) (by omega))
    apply union a (ih (fun _ _ _ h j k f=>b _ _ _ h j k (by omega)))
    rintro θ ⟨i,j,k,t,w,h,f,v⟩
    by_cases s : k=d+1
    · subst k;exact Or.inl ⟨i,j,t,w,by omega,v⟩
    exact Or.inr ⟨i,j,k,t,w,h,by omega,v⟩

theorem sorted_three {F : System} (h : three d F) :
    ∃ i j k, 1≤i ∧ i<j ∧ j<k ∧ k≤d ∧ live F i ∧ live F j ∧ live F k := by
  obtain ⟨i,j,k,⟨a,b⟩,⟨c,e⟩,⟨f,g⟩,u,v,w,x,y,z⟩ := h
  by_cases p : i<j
  · by_cases t : j<k
    · exact ⟨i,j,k,a,p,t,g,x,y,z⟩
    by_cases r : i<k
    · exact ⟨i,k,j,a,r,by omega,e,x,z,y⟩
    exact ⟨k,i,j,f,by omega,p,e,z,x,y⟩
  by_cases t : i<k
  · exact ⟨j,i,k,c,by omega,t,g,y,x,z⟩
  by_cases r : j<k
  · exact ⟨j,k,i,c,r,by omega,b,y,z,x⟩
  exact ⟨k,j,i,f,by omega,by omega,b,z,y,x⟩

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- A single choice of thresholds -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {θ : Row}

def risk (G : Grid m q r K) (P : Board z N m d) (H : Nat) (D : Row)
    (x : Nat) (θ : Row) :=
  Good d r D ∧ strict d D ∧ three d (equations G P H θ D x)

def fail (G : Grid m q r K) (P : Board z N m d) (H : Nat) (θ : Row) (x : Nat) :=
  ∃ a, risk G P H (options G (P.t x) a) x θ

theorem key_lt (v : Good d r D) (i : Nat) : key d D i<(d-1)*r+1 :=
  Nat.lt_succ_of_le (total_max (fun j hj=>((drop_good v i).1 j hj.1 hj.2).2))

theorem chance (G : Grid m q r K) (P : Board z N m d) (H x : Nat) (D : Row) :
    small H ((d-1)*r+1) (risk G P H D x) (choose d 3*totalWays H ((d-1)*r+1)) := by
  by_cases a : Good d r D ∧ strict d D
  · let F := fun i j k θ=>live (equations G P H θ D x) i ∧ live (equations G P H θ D x) j ∧
                            live (equations G P H θ D x) k
    have h : ∀ i j k, 1≤i → i<j → j<k → k≤d →
        small H ((d-1)*r+1) (F i j k) (totalWays H ((d-1)*r+1)) := by
      intro i j k t u v w
      have b : Index d i := ⟨t,by omega⟩
      have c : Index d j := ⟨by omega,by omega⟩
      have e : Index d k := ⟨by omega,w⟩
      exact sample_three (p:=critical G P H D x i) (q:=critical G P H D x j)
        (r:=critical G P H D x k) (key_lt a.1 i) (key_lt a.1 j) (key_lt a.1 k)
        (key_distinct a.2 b c (by omega)) (key_distinct a.2 b e (by omega))
        (key_distinct a.2 c e (by omega)) (fun _ _=>critical_unique)
        (fun _ _=>critical_unique) (fun _ _=>critical_unique)
    apply Nat.le_trans _ (any3 h)
    apply Nat.mul_le_mul_left
    apply fmono;intro θ w;exact sorted_three w.2.2
  unfold small
  rw [empty (by rintro _ ⟨b,c,_⟩;exact a ⟨b,c⟩),Nat.mul_zero]
  omega

theorem chance_both (G : Grid m q r K) (P : Board z N m d) (H x : Nat) :
    small H ((d-1)*r+1) (fun θ=>fail G P H θ x)
      ((2*choose d 3)*totalWays H ((d-1)*r+1)) := by
  rw [Nat.mul_assoc,Nat.two_mul]
  apply union (chance G P H x (options G (P.t x) true))
    (chance G P H x (options G (P.t x) false))
  rintro θ ⟨a,b⟩;cases a
  · exact Or.inr b
  exact Or.inl b

theorem sample_count {F : Row → Nat → Prop}
    (b : ∀ x, x<N → small H n (fun θ=>F θ x) u) :
    cube H*av H n (fun θ=>count N (F θ))≤N*u := by
  induction N with
  | zero =>
    change cube H*av H n (fun _=>0)≤0*u
    rw [av_const,Nat.zero_mul,Nat.zero_mul,Nat.mul_zero];omega
  | succ N ih =>
    have h := ih (fun _ l=>b _ (by omega))
    simp only [cnt_next,av_add,Nat.mul_add,Nat.succ_mul]
    exact Nat.add_le_add h (b N (by omega))

theorem select {F : Row → Nat → Prop}
    (b : ∀ x, x<N → small H n (fun θ=>F θ x) (u*totalWays H n)) :
    ∃ θ, thresholds H θ ∧ cube H*count N (F θ)≤N*u := by
  apply Classical.byContradiction;intro no
  have h := sample_count b
  rw [←Nat.mul_assoc] at h
  have w := av_le (n:=n) (H:=H) (f:=fun _=>N*u+1) (g:=fun θ=>cube H*count N (F θ))
    (by intro θ t;exact Nat.lt_of_not_ge (fun g=>no ⟨θ,t,g⟩))
  rw [av_scale,av_const,Nat.succ_mul] at w
  unfold totalWays at h
  have := av_pos H n;omega

theorem selection (G : Grid m q r K) (P : Board z N m d) (H : Nat) :
    ∃ θ, thresholds H θ ∧ cube H*count N (fail G P H θ)≤N*(2*choose d 3) :=
  select (n:=(d-1)*r+1) (fun x _=>chance_both G P H x)

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- Removing multiple wall entries -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {θ : Row}

variable {W : Nat → Prop}

theorem labels_edge (G : Grid m q r K) (L : Row)
    (p : ∀ x, x<N → W x → G.edge (L x))
    (b : ∀ k, count N (fun x=>W x ∧ L x=k)≤u) :
    count N W≤(r+1)*(q*u) := by
  apply cnt_family (fun j x=>W x ∧ G.wall (j-1) (L x))
  · intro x n h
    obtain ⟨a,e⟩ := p x n h
    exact ⟨a+1,⟨by omega,Nat.succ_le_succ e.1⟩,h,by rwa [Nat.add_sub_cancel]⟩
  intro a _
  apply cnt_family (fun j x=>W x ∧ L x=G.s (a-1)+j-1)
  · rintro x _ ⟨h,e⟩
    have := e.2;exact ⟨L x-G.s (a-1)+1,⟨by omega,by omega⟩,h,by omega⟩
  exact fun _ _=>b _

theorem two_edges (G : Grid m q r K) (P : Board z N m d)
    (hi : Index d i) (hj : Index d j) (ne : i≠j) :
    count N (fun x=>G.edge (P.t x i) ∧ G.edge (P.t x j))≤
    (r+1)*(q*((r+1)*(q*box (d-2) m))) := by
  apply labels_edge G (fun x=>P.t x i) (fun _ _ w=>w.1)
  intro a
  apply labels_edge G (fun x=>P.t x j) (fun _ _ w=>w.1.2)
  intro b
  apply size _ (fun x=>strip i j (P.t x))
  · intro x xn _;exact drop_good (drop_good (P.good x xn) i) _
  intro x y lt yn v w
  apply Classical.byContradiction;intro n
  have e : Equal (d-2) (strip i j (P.t x)) (strip i j (P.t y)) :=
    fun g t=>Classical.byContradiction (fun u=>n ⟨g,t.1,t.2,u⟩)
  have t := strip_same hi hj ne (Eq.trans v.1.2 w.1.2.symm) e
  have c := (except_diff P lt yn t).2
  have := v.2;have := w.2;omega

theorem pairs_count (F : Nat → Nat → Nat → Prop)
    (b : ∀ i j, 1≤i → i<j → j≤d → count N (F i j)≤u)
    (p : ∀ x, x<N → W x → ∃ i j, 1≤i ∧ i<j ∧ j≤d ∧ F i j x) :
    count N W≤choose d 2*u := by
  induction d generalizing W with
  | zero =>
    have e : count N W≤count N (fun _=>False) := by
      apply cnt_sub;intro x xn w;obtain ⟨_,_,_,_,_,_⟩ := p _ xn w;omega
    rw [cnt_nil] at e;omega
  | succ d ih =>
    let U := fun x=>∃ i, Index d i ∧ F i (d+1) x
    let V := fun x=>∃ i j, 1≤i ∧ i<j ∧ j≤d ∧ F i j x
    have u1 : count N U≤d*u :=
      cnt_family (fun i=>F i (d+1)) (fun _ _=>id)
        (fun i h=>b i _ h.1 (by have := h.2;omega) (by omega))
    have v := ih (W:=V) (fun i j a g n=>b i j a g (by omega)) (fun _ _=>id)
    have f : count N W≤count N U+count N V := by
      apply cnt_union;intro x xn w
      obtain ⟨i,j,a,g,n,t⟩ := p x xn w
      by_cases z : j=d+1
      · subst j;exact Or.inl ⟨i,⟨a,by omega⟩,t⟩
      exact Or.inr ⟨i,j,a,g,by omega,t⟩
    rw [choose,Slice.choose_one,Nat.add_mul];exact Nat.le_trans f (Nat.add_le_add u1 v)

def edgeCost (m d q r : Nat) := choose d 2*((r+1)*(q*((r+1)*(q*box (d-2) m))))

theorem edges_count (G : Grid m q r K) (P : Board z N m d) :
    count N (fun x=>twice G d (P.t x))≤edgeCost m d q r := by
  apply pairs_count (fun i j x=>G.edge (P.t x i) ∧ G.edge (P.t x j))
  · intro i j a h b
    exact two_edges G P ⟨a,by omega⟩ ⟨by omega,b⟩ (by omega)
  rintro x _ ⟨i,j,⟨a,b⟩,⟨c,e⟩,w,h,t⟩
  by_cases u : i<j
  · exact ⟨i,j,a,u,e,h,t⟩
  exact ⟨j,i,c,by omega,b,t,h⟩

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- The last wall with repeated passive blocks -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {θ : Row}

theorem plain_order (v : G.plain i x) (w : G.plain j y) (t : x≤y) : i≤j :=
  Nat.le_of_not_gt fun a=>Nat.not_lt_of_ge t (G.plain_sep w v a)

theorem upper_finish (v : Safe G P x) (t : m-q<P.t x d) : G.edge (P.t x d) := by
  have e := P.wide
  have w := v.val (i:=d) ⟨by omega,by omega⟩
  exact ⟨r,Nat.le_refl _,by rw [G.finish];omega,by rw [G.finish];unfold Index at w;omega⟩

def blind (G : Grid m q r K) (P : Board z N m d) (x : Nat) :=
  Safe G P x ∧ hidden G d (P.t x) ∧ m-q<P.t x d

theorem blind_pair (v : blind G P x) :
    ∃ j, Index (d-2) j ∧ P.t x (j+1) < P.t x j+K := by
  obtain ⟨v,h,t⟩ := v
  have e := P.wide
  have dh : Index d d := ⟨by omega,by omega⟩
  let D := fun i=>G.idx (P.t x i)
  have reg : ∀ i, 1≤i → i<d → G.plain (D i) (P.t x i) := by
    intro i a b
    exact v.ordinary dh ⟨a,by omega⟩ (by omega) (upper_finish v t)
  apply Classical.byContradiction;intro n
  apply h;refine ⟨d,drop d D,dh,?_,rest_of dh (by
    intro j u ne;unfold Index at u;exact reg j u.1 (by omega))⟩
  intro i j u l f
  have a := reg i u (by omega)
  have b := reg j (by omega) (by omega)
  rw [drop,if_pos (by omega),drop,if_pos (by omega)]
  have c := plain_order a b (mono P v.lt u (by omega) (by omega))
  apply Nat.lt_of_not_ge;intro g
  have w := G.lim (D i-1) (by have := a.1;unfold Index at this;omega)
  have eq : D i-1+1=D i := by have := a.1.1;omega
  rw [eq] at w
  have p := a.2.1
  unfold Grid.startOf at p
  have q := b.2.2
  rw [show D j=D i by omega] at q
  have := mono P v.lt (show 1≤i+1 by omega) l (show j≤d by omega)
  exact n ⟨i,⟨u,by omega⟩,by omega⟩

theorem blind_count (G : Grid m q r K) (P : Board z N m d) :
    count N (blind G P)≤(d-2)*(K*rate m d q) := by
  have t := P.wide
  apply cnt_family (fun i x=>m-q<P.t x d ∧ P.t x (i+1)<P.t x i+K)
  · intro x _ v;obtain ⟨i,u,h⟩ := blind_pair v
    exact ⟨i,u,v.2.2,h⟩
  intro i u;unfold Index at u
  apply strips P ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega : d≠i+1)
    (fun x=>P.t x (i+1)-P.t x i+1)
  · intro x xn w
    have := mono P xn u.1 (by omega : i≤i+1) (by omega)
    have := G.room
    rw [face,if_neg (by omega)]
    unfold Index;omega
  intro x y h yn _ _ l e
  have := (except_diff P h yn e).2
  have := e i ⟨by omega,by omega⟩ (by omega)
  have a := mono P (by omega : x<N) u.1 (by omega : i≤i+1) (by omega)
  omega

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- Recovering the repeated block -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {θ : Row}

def spare (i : Nat) (X : Row) := drop i (drop i X)
def extraSlot (i h : Nat) := skip i (skip i h)

theorem spare_val (i h : Nat) (X : Row) : spare i X h=X (extraSlot i h) := by
  rw [spare,dskip,dskip];rfl
theorem extra_lt (p : h<i) : extraSlot i h=h := by
  unfold extraSlot skip;rw [if_pos p,if_pos p]
theorem extra_ge (p : i≤h) : extraSlot i h=h+2 := by
  unfold extraSlot skip;rw [if_neg (by omega : ¬h<i),if_neg (by omega)]
theorem slot_extra (i h : Nat) : apart i (extraSlot i h) := by
  by_cases l : h<i
  · rw [extra_lt l];unfold apart;omega
  rw [extra_ge (by omega : i≤h)];unfold apart;omega

theorem spare_equal (s : 1≤i) (v : i<d)
    (e : Equal (d-2) (spare i X) (spare i Y)) : outside d i X Y := by
  intro j h w;unfold apart at w;unfold Index at h
  by_cases t : j<i
  · have p := e j ⟨h.1,by omega⟩
    rwa [spare_val,spare_val,extra_lt t] at p
  have p := e (j-2) ⟨by omega,by omega⟩
  rwa [spare_val,spare_val,extra_ge (by omega : i≤j-2),show j-2+2=j by omega] at p

namespace Double
variable (dou : Double G P H θ x i D)
include dou

theorem smallIndex : Index (d-1) i := ⟨dou.pair.1,by have := dou.pair.2.1;omega⟩
theorem outside_index (v : Index (d-2) j) : Index d (extraSlot i j) :=
  skip_ok dou.first (skip_ok dou.smallIndex v)
theorem reg_spare (v : Index (d-2) j) :
    G.plain (spare i D j) (spare i (P.t x) j) := by
  rw [spare_val,spare_val]
  exact dou.outside _ (dou.outside_index v) (slot_extra _ _)

theorem simple : strict (d-2) (spare i (P.t x)) := by
  have h := strict_drop dou.pair.2.2.2 dou.smallIndex
  intro a b p l u
  exact G.plain_sep (dou.reg_spare (j:=a) ⟨p,by omega⟩)
    (dou.reg_spare (j:=b) ⟨by omega,u⟩) (h _ _ p l u)
theorem inBox : Good (d-2) (m-q) (spare i (P.t x)) := by
  refine ⟨?_,?_⟩
  · intro j u z
    have := G.bounds (dou.reg_spare (j:=j) ⟨u,z⟩);omega
  intro j k p l u
  by_cases t : j=k
  · subst k;omega
  exact Nat.le_of_lt (dou.simple _ _ p (by omega) u)

theorem pivotL (c : Index (d-2) j) (u : j<i) : spare i D j<D i := by
  have t := dou.pair.2.2.2 j i c.1 u dou.smallIndex.2
  rw [spare,dskip,show skip i j=j from if_pos u]
  rwa [show drop i D i=D i by rw [drop,if_neg (by omega),←dou.pair.2.2.1]] at t
theorem pivotR (c : Index (d-2) i) : D i<spare i D i := by
  have t := dou.pair.2.2.2 i (i+1) c.1 (by omega) (by unfold Index at c;omega)
  have e : drop i D i=D i := by rw [drop,if_neg (by omega),dou.pair.2.2.1]
  rw [e] at t;rw [spare,drop,if_neg (by omega)];exact t

end Double

theorem pivot_sep (v : Double G P H θ x i D) (w : Double G P H θ y j J)
    (e : D i=J j) (h : Equal (d-2) (spare i (P.t x)) (spare j (P.t y))) : ¬i<j := by
  intro t
  have a : Index (d-2) i := ⟨v.pair.1,by have := w.pair.2.1;omega⟩
  have b := w.pivotL a t;have c := v.pivotR a
  have z := G.plain_sep (w.reg_spare a) (v.reg_spare a) (by omega)
  exact Nat.ne_of_lt z (h _ a).symm

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- Numbering points -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {θ : Row}

theorem cnt_mono {A : Nat → Prop} (e : x≤y) : count x A≤count y A := by
  induction y with
  | zero => rw [show x=0 by omega];omega
  | succ y ih =>
    by_cases h : x=y+1
    · subst x;omega
    rw [cnt_next];have := ih (by omega);omega

theorem cnt_strict {A : Nat → Prop} (e : x<y) (a : A x) : count x A<count y A := by
  have z := cnt_mono (A:=A) e
  rw [cnt_next,crit _ a] at z;omega

def number (G : Grid m q r K) (P : Board z N m d) (H : Nat)
    (θ : Row) (x i k : Nat) := count x (group G P H θ i k (P.t x))

theorem ranks (v : Double G P H θ x i D) (l : x<y) (a : outside d i (P.t x) (P.t y)) :
    number G P H θ x i (D i)<number G P H θ y i (D i) := by
  unfold number
  rw [←group_eq a]
  exact cnt_strict l ⟨D,v,rfl,fun _ _ _=>rfl⟩

theorem rank_lt (law : Law G P) (v : Double G P H θ x i D) :
    number G P H θ x i (D i)<tri (G.width (D i))+Nearby.Panel.cost (budget q r H) :=
  Nat.lt_of_lt_of_le (cnt_strict v.safe.lt ⟨D,v,rfl,fun _ _ _=>rfl⟩) (group_bound law v)

def stepDown (X : Row) : Row := fun i=>X i+1-i
theorem separated (a : strict d X) (p : 1≤i) (l : i≤j) (u : j≤d) :
    X i+j≤X j+i := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i=j+1
    · subst i;omega
    have := ih (by omega) (by omega)
    have := a j (j+1) (by omega) (by omega) u;omega

theorem stepDown_ok (a : strict d X) (v : Good d m X) :
    Good d (m+1-d) (stepDown X) := by
  constructor
  · intro i pi h
    have := separated a (i:=1) (by omega) pi h
    have := separated a pi h (Nat.le_refl _)
    have := v.1 1 (by omega) (by omega)
    have := v.1 d (by omega) (by omega)
    unfold stepDown;omega
  intro i j u l f
  have := separated a u l f;unfold stepDown;omega

theorem stepDown_inj (a : strict d X) (v : Good d m X)
    (b : strict d Y) (w : Good d m Y) (e : Equal d (stepDown X) (stepDown Y)) : Equal d X Y := by
  intro j h
  have := (stepDown_ok a v).1 j h.1 h.2
  have := (stepDown_ok b w).1 j h.1 h.2
  have f := e j h;unfold stepDown at *;omega

theorem sparse_bound {A : Nat → Prop} {X : Nat → Row} (u : d≤m+1)
    (v : ∀ x, x<N → A x → Good d m (X x) ∧ strict d (X x))
    (e : ∀ x y, x<y → y<N → A x → A y → Equal d (X x) (X y) → False) :
    count N A≤choose m d := by
  have c : box d (m+1-d)=choose m d := by
    rw [box_val _ _ (by omega),show d+(m+1-d)-1=m by omega]
  rw [←c]
  apply size _ (fun x=>stepDown (X x))
  · intro x xn p;exact stepDown_ok (v _ xn p).2 (v _ xn p).1
  intro x y l yn p q
  have a := v x (by omega) p
  have b := v y yn q
  apply Classical.byContradiction;intro n
  apply e x y l yn p q
  apply stepDown_inj a.2 a.1 b.2 b.1
  intro i h
  exact Classical.byContradiction fun z=>n ⟨i,h.1,h.2,z⟩

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- Total cost of repeated blocks -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {θ : Row}

def surplus (G : Grid m q r K) (P : Board z N m d) (H : Nat) (θ : Row) (k h x : Nat) :=
  ∃ i D, Double G P H θ x i D ∧ D i=k ∧ number G P H θ x i k+1=tri (G.width k)+h

theorem extra_bound (k h : Nat) (sz : d-2≤m-q+1) :
    count N (surplus G P H θ k h)≤choose (m-q) (d-2) := by
  let A := surplus G P H θ k h
  have get : ∀ x, ∃ i, A x → ∃ D, Double G P H θ x i D ∧ D i=k ∧
      number G P H θ x i k+1=tri (G.width k)+h := by
    intro x;by_cases a : A x
    · obtain ⟨i,w⟩ := a;exact ⟨i,fun _=>w⟩
    exact ⟨0,fun v=>False.elim (a v)⟩
  let I := fun x=>Classical.choose (get x)
  apply sparse_bound (X:=fun x=>spare (I x) (P.t x)) sz
  · intro x _ v
    obtain ⟨_,a,_⟩ := Classical.choose_spec (get x) v
    exact ⟨a.inBox,a.simple⟩
  intro x y l _ p u e
  obtain ⟨D,a,dk,nx⟩ := Classical.choose_spec (get x) p
  obtain ⟨J,b,jk,ny⟩ := Classical.choose_spec (get y) u
  have f := Eq.trans dk jk.symm
  have t : I x=I y := Nat.le_antisymm (Nat.le_of_not_gt (pivot_sep b a f.symm (sym_eq e)))
      (Nat.le_of_not_gt (pivot_sep a b f e))
  change Equal _ (spare (I x) _) (spare (I y) _) at e
  change number _ _ _ _ _ (I y) _+1=_ at ny
  rw [←t] at e ny
  have z := ranks a l (spare_equal a.pair.1 a.pair.2.1 e)
  rw [dk] at z
  change number _ _ _ _ _ (I x) _+1=_ at nx
  change number _ _ _ _ _ (I x) _<number _ _ _ _ _ (I x) _ at z
  omega

def excess (G : Grid m q r K) (P : Board z N m d) (H : Nat) (θ : Row) (x : Nat) :=
  ∃ i D, Double G P H θ x i D ∧ tri (G.width (D i))≤number G P H θ x i (D i)

theorem excess_count (law : Law G P) (H : Nat) (θ : Row) (sz : d-2≤m-q+1) :
    count N (excess G P H θ) ≤ r*(Nearby.Panel.cost (budget q r H)*choose (m-q) (d-2)) := by
  apply cnt_family (fun k x=>∃ i D, Double G P H θ x i D ∧ D i=k ∧
    tri (G.width k)≤number G P H θ x i k)
  · rintro x _ ⟨i,D,v,a⟩;exact ⟨_,v.block,i,D,v,rfl,a⟩
  intro k _
  apply cnt_family (surplus G P H θ k)
  · rintro x _ ⟨i,D,v,e,u⟩
    subst k
    have := rank_lt law v
    refine ⟨number G P H θ x i (D i)+1-tri (G.width (D i)),?_,i,D,v,rfl,?_⟩
    · unfold Index;omega
    omega
  exact fun h _=>extra_bound _ _ sz

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- Assignment to the reserved pairs -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {θ : Row}

theorem tri_step (n : Nat) : tri (n+1)=tri n+n+1 := by
  have e : (n+1+1)*(n+1)=(n+1)*n+2*(n+1) := by
    rw [Nat.add_mul (n+1) 1 (n+1),Nat.mul_add (n+1) n 1,Nat.mul_one,Nat.one_mul]
    omega
  unfold tri;rw [e];omega

theorem triangular (a : h<tri n) : ∃ x y, x≤y ∧ y<n ∧ h=tri y+x := by
  induction n with
  | zero => change h<0 at a;omega
  | succ n ih =>
    rw [tri_step] at a
    by_cases w : h<tri n
    · obtain ⟨x,y,b,c,e⟩ := ih w;exact ⟨x,y,b,by omega,e⟩
    exact ⟨h-tri n,n,by omega,by omega,by omega⟩

def pairedCell (G : Grid m q r K) (k : Nat) (X : Row) (i : Nat) :=
  tri (X (i+1)-G.startOf k)+(X i-G.startOf k)

def pairedImage (G : Grid m q r K) (P : Board z N m d) (H : Nat)
    (θ : Row) (x : Nat) (X : Row) :=
  ∃ i D, Double G P H θ x i D ∧ placed G d D X ∧ outside d i (P.t x) X ∧
    X i≤X (i+1) ∧ number G P H θ x i (D i)=pairedCell G (D i) X i

theorem plain_cell (h : G.plain j x) : G.cell j x :=
  ⟨h.1,by have := h.2;omega,h.2.2⟩

theorem pair_room (v : Double G P H θ x i D) (n : ¬excess G P H θ x) :
    ∃ X, pairedImage G P H θ x X := by
  have e : number G P H θ x i (D i)<tri (G.width (D i)) :=
    Nat.lt_of_not_ge (fun a=>n ⟨i,D,v,a⟩)
  obtain ⟨l,u,p,c,h⟩ := triangular e
  let a := G.startOf (D i)
  let X := fun j=>if j=i then a+l else if j=i+1 then a+u else P.t x j
  have f : X i=a+l := if_pos rfl
  have g : X (i+1)=a+u := by simp [X]
  have w : outside d i (P.t x) X := by
    intro j _ t;unfold X;rw [if_neg t.1,if_neg t.2]
  refine ⟨X,i,D,v,?_,w,by rw [f,g];omega,?_⟩
  · intro j hj
    have b : a+G.width (D i)=G.s (D i) := G.width_eq v.block
    by_cases t : j=i
    · subst j;rw [f];exact ⟨v.block,Nat.le_add_right _ _,by omega⟩
    by_cases q : j=i+1
    · subst j;rw [g,←v.pair.2.2.1];exact ⟨v.block,Nat.le_add_right _ _,by omega⟩
    rw [←w j hj ⟨t,q⟩];exact plain_cell (v.outside j hj ⟨t,q⟩)
  unfold pairedCell;rw [f,g];unfold a;rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,h]

theorem shape_only (w : Good d r D) (u : pairAt d i D)
    (l : 1≤j) (lt : j<k) (h : k≤d) (e : D j=D k) : j=i ∧ k=i+1 := by
  have f := w.2 j (j+1) l (by omega) (by omega)
  have g := w.2 (j+1) k (by omega) lt h
  have a := pair_unique u l (by omega) (by omega)
  have b := w.2 j (k-1) l (by omega) (by omega)
  have c := w.2 (k-1) k (by omega) (by omega) h
  have t := pair_unique u (j:=k-1) (by omega) (by omega) (by rw [show k-1+1=k by omega];omega)
  omega

theorem paired_good (v : pairedImage G P H θ x X) : Good d (m-q) X := by
  obtain ⟨_,_,a,b,_,c,_⟩ := v
  apply placed_good b a.ord
  intro j k u l w e
  obtain ⟨rfl,rfl⟩ := shape_only a.ord a.pair u l w e
  exact c

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- Disjoint images -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {θ : Row}

theorem paired_disjoint (a : pairedImage G P H θ x X) (b : pairedImage G P H θ y Y)
    (l : x<y) (e : Equal d X Y) : False := by
  obtain ⟨i,D,v,s,f,_,h⟩ := a
  obtain ⟨j,J,w,t,g,_,k⟩ := b
  have c := placed_equal s t e
  have r := pair_unique v.pair w.pair.1 w.pair.2.1
    (by rw [c j w.first,c (j+1) w.last];exact w.pair.2.2.1)
  subst j
  have better := ranks v l (fun j hj u=>Eq.trans (f j hj u) (Eq.trans (e _ hj) (g j hj u).symm))
  rw [h,c i v.first,k] at better
  unfold pairedCell at better
  rw [e i v.first,e (i+1) v.last] at better;omega

theorem no_mix (a : single G P H θ x X) (b : pairedImage G P H θ y Y)
    (e : Equal d X Y) : False := by
  obtain ⟨_,D,h,p⟩ := single_good a
  obtain ⟨i,J,v,s,_⟩ := b
  have c := placed_equal p s e
  have z := h i (i+1) v.first.1 (by omega) v.last.2
  rw [c i v.first,c (i+1) v.last,v.pair.2.2.1] at z;omega

theorem restore (u : G.cell j x) (n : ¬G.edge x) : G.plain j x := by
  have h := u.1
  have z : 1≤G.startOf j := G.lo (by have := h.2;omega)
  have := u.2
  have := G.hi h.2
  have p := G.plain_of (x:=x) (by omega) (by omega) n
  rwa [G.idx_eq u] at p

theorem raw_strict (a : Safe G P x) (b : hidden G d (P.t x))
    (s : strict d D) (t : placed G d D Y) (e : Equal d (P.t x) Y) : False := by
  have w := P.wide
  have someSlot : ∃ i, Index d i ∧ ∀ j, Index d j → j≠i → ¬ G.edge (P.t x j) := by
    by_cases h : ∃ i, Index d i ∧ G.edge (P.t x i)
    · obtain ⟨i,u,v⟩ := h
      exact ⟨i,u,fun j hj ne=>G.plain_ne (a.ordinary u hj ne v)⟩
    exact ⟨1,⟨by omega,by omega⟩,fun j hj _ k=>h ⟨j,hj,k⟩⟩
  obtain ⟨i,hi,w⟩ := someSlot
  apply b;refine ⟨i,drop i D,hi,strict_drop s hi,rest_of hi ?_⟩
  intro j hj n
  exact restore (by rw [e j hj];exact t j hj) (w _ hj n)

theorem raw_pair (a : Safe G P x) (b : hidden G d (P.t x))
    (y : pairedImage G P H θ w Y) (e : Equal d (P.t x) Y) : False := by
  obtain ⟨i,D,v,s,g,_⟩ := y
  have pl : ∀ j, Index d j → apart i j → G.plain (D j) (P.t x j) := by
    intro j h w;rw [e j h,←g j h w];exact v.outside _ h w
  apply b
  by_cases h : G.edge (P.t x (i+1))
  · refine ⟨i+1,drop (i+1) D,v.last,strict_eq v.pair.2.2.2
        (drop_neighbors v.pair.2.2.1),rest_of v.last ?_⟩
    intro j hj n
    exact restore (by rw [e j hj];exact s _ hj) (G.plain_ne (a.ordinary v.last hj n h))
  refine ⟨i,drop i D,v.first,v.pair.2.2.2,rest_of v.first ?_⟩
  intro j hj n
  by_cases u : j=i+1
  · subst j;exact restore (by rw [e (i+1) hj];exact s _ hj) h
  exact pl j hj ⟨n,u⟩

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- Injection for all remaining points -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {θ : Row}

def image (G : Grid m q r K) (P : Board z N m d) (H : Nat)
    (θ : Row) (x : Nat) (X : Row) :=
  (Safe G P x ∧ hidden G d (P.t x) ∧ P.t x d≤m-q ∧ X=P.t x) ∨
    single G P H θ x X ∨ pairedImage G P H θ x X

theorem image_good (a : image G P H θ x X) : Good d (m-q) X := by
  rcases a with ⟨v,_,e,rfl⟩|u|t
  · refine ⟨?_,(P.good _ v.lt).2⟩
    intro j h s
    have := v.val (i:=j) ⟨h,s⟩
    have := mono P v.lt h s (Nat.le_refl _);unfold Index at *;omega
  · exact (single_good u).1
  exact paired_good t

theorem image_diff (law : Law G P) (a : image G P H θ x X) (b : image G P H θ y Y)
    (l : x<y) : Diff d X Y := by
  apply Classical.byContradiction;intro n
  have e : Equal d X Y := fun i h=>Classical.byContradiction (fun g=>n ⟨i,h.1,h.2,g⟩)
  rcases a with ⟨v,f,_,rfl⟩|u|t <;> rcases b with ⟨w,g,_,rfl⟩|p|s
  · have := P.step l w.lt;have := e _ (P.gc l w.lt);omega
  · obtain ⟨_,_,h,t⟩ := single_good p;exact raw_strict v f h t e
  · exact raw_pair v f s e
  · obtain ⟨_,_,h,t⟩ := single_good u;exact raw_strict w g h t (sym_eq e)
  · exact single_disjoint law u p l e
  · exact no_mix u s e
  · exact raw_pair w g t (sym_eq e)
  · exact no_mix p t (sym_eq e)
  exact paired_disjoint t s l e

def fits (G : Grid m q r K) (P : Board z N m d) (H : Nat) (θ : Row) (x : Nat) :=
  ∃ X, image G P H θ x X

theorem fits_bound (law : Law G P) (θ : Row) (H : Nat) :
    count N (fits G P H θ)≤box d (m-q) := by
  have get : ∀ x, ∃ X, fits G P H θ x → image G P H θ x X := by
    intro x
    by_cases t : fits G P H θ x
    · obtain ⟨X,w⟩ := t;exact ⟨X,fun _=>w⟩
    exact ⟨fun _=>0,fun v=>False.elim (t v)⟩
  apply size _ (fun x=>Classical.choose (get x))
  · intro x _ h;exact image_good (Classical.choose_spec (get _) h)
  intro x y l _ a b
  exact image_diff law (Classical.choose_spec (get _) a) (Classical.choose_spec (get _) b) l

theorem fits_of (law : Law G P) (w : Safe G P x) (t : thresholds H θ)
    (u : ¬blind G P x) (v : ¬excess G P H θ x) (f : ¬fail G P H θ x) : fits G P H θ x := by
  by_cases h : hidden G d (P.t x)
  · exact ⟨_,Or.inl ⟨w,h,Nat.le_of_not_gt (fun a=>u ⟨w,h,a⟩),rfl⟩⟩
  obtain ⟨a,e⟩ := classify law w t h
  rcases e with ⟨p,y⟩|⟨i,d⟩
  · have n : ∃ A, solved d (equations G P H θ (options G (P.t x) a) x) A := by
      apply Classical.byContradiction;intro g
      exact f ⟨a,p.ord,y,stuck (rule G P H θ _ x) g⟩
    obtain ⟨A,z⟩ := n
    exact ⟨_,Or.inr (Or.inl ⟨_,A,p,y,z,rfl⟩)⟩
  obtain ⟨X,b⟩ := pair_room d v
  exact ⟨X,Or.inr (Or.inr b)⟩

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- Summing the errors -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {θ : Row}

theorem erase_one {A B C : Nat → Prop} (t : count N B≤u) (h : ∀ x, x<N → A x → ¬B x → C x)
    (a : count N C≤v) : count N A≤u+v := by
  apply Nat.le_trans _ (Nat.add_le_add t a)
  apply cnt_union;intro x xn w
  by_cases b : B x
  · exact Or.inl b
  exact Or.inr (h x xn w b)

theorem sizes (P : Board z N m d) : N≤box d m := by
  rw [←cnt_all N]
  apply size _ P.t
  · intro x h _;exact P.good _ h
  intro x y h yn _ _
  have t := P.gc h yn
  have := P.step h yn
  exact ⟨_,t.1,t.2,by omega⟩

def randomCost (d H W : Nat) := W*(2*choose d 3)/cube H

theorem selected (G : Grid m q r K) (P : Board z N m d) (H : Nat) :
    ∃ θ, thresholds H θ ∧ count N (fail G P H θ)≤randomCost d H (box d m) := by
  obtain ⟨θ,t,a⟩ := selection G P H
  refine ⟨θ,t,?_⟩
  apply (Nat.le_div_iff_mul_le (show 0<cube H by
    unfold cube;apply Nat.mul_pos (by omega);apply Nat.mul_pos <;> omega)).2
  rw [Nat.mul_comm]
  exact Nat.le_trans a (Nat.mul_le_mul_right _ (sizes P))

def limit (m d q r H K R W base : Nat) :=
  base+choose d 2*((r+1)*(q*((r+1)*(q*R))))+2*((d-1)*(r*(q*R)))+
    (d-2)*(K*(q*R))+r*(Nearby.Panel.cost (budget q r H)*choose (m-q) (d-2))+
    randomCost d H W

theorem bound (law : Law G P) (H : Nat) (sz : d-2≤m-q+1) :
    N≤limit m d q r H K (box (d-2) m) (box d m) (box d (m-q)) := by
  obtain ⟨θ,t,f⟩ := selected G P H
  let A := fun x=>excess G P H θ x ∨ fits G P H θ x
  let B := fun x=>blind G P x ∨ A x
  let C := fun x=>unarmed G P x ∨ B x
  let D := fun x=>twice G d (P.t x) ∨ C x
  have a : count N A≤_ := Nat.le_trans
    (cnt_union (N:=N) (A:=A) (B':=excess G P H θ) (C:=fits G P H θ) (fun _ _=>id))
    (Nat.add_le_add (excess_count law H θ sz) (fits_bound law θ H))
  have b := Nat.le_trans
    (cnt_union (N:=N) (A:=B) (B':=blind G P) (C:=A) (fun _ _=>id))
    (Nat.add_le_add (blind_count G P) a)
  have c := Nat.le_trans
    (cnt_union (N:=N) (A:=C) (B':=unarmed G P) (C:=B) (fun _ _=>id))
    (Nat.add_le_add (unarmed_count G P) b)
  have h := Nat.le_trans
    (cnt_union (N:=N) (A:=D) (B':=fun x=>twice G d (P.t x)) (C:=C) (fun _ _=>id))
    (Nat.add_le_add (edges_count G P) c)
  have good : ∀ x, x<N → True → ¬fail G P H θ x → D x := by
    intro x xn _ ok
    by_cases y : twice G d (P.t x)
    · exact Or.inl y
    right;by_cases z : unarmed G P x
    · exact Or.inl z
    right;by_cases u : blind G P x
    · exact Or.inl u
    right;by_cases v : excess G P H θ x
    · exact Or.inl v
    exact Or.inr (fits_of law ⟨xn,z,y⟩ t u v ok)
  have endbound := erase_one f good h
  rw [cnt_all] at endbound
  unfold limit
  unfold edgeCost rate at endbound
  omega

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks


/- The finite bound -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {θ : Row}

def widthBound (m q r : Nat) :=
  (m-q)/r + if (m-q)%r=0 then 0 else 1

def balanced (p : 1≤q) (qm : q<m) (pr : 0<r) (v : q*r≤m-q) :
    Grid m q r (widthBound m q r) where
  s := fun i=>1+(m-q)/r*i+min i ((m-q)%r)
  pos := p
  start := by simp
  finish := by
    have t := Nat.mod_lt (m-q) pr
    have e := Nat.div_add_mod (m-q) r
    rw [Nat.mul_comm r] at e
    rw [Nat.min_eq_right (by omega)];omega
  room := qm
  step := by
    intro i _
    have h : q≤(m-q)/r := (Nat.le_div_iff_mul_le pr).2 v
    rw [Nat.mul_succ];omega
  lim := by
    intro i _;rw [Nat.mul_succ]
    unfold widthBound;split <;> omega

theorem fixed_cap (four : Four z N) (sm : 3≤m) (sd : 3≤d)
    (p : 1≤q) (le : q≤d-1) (pr : d-1≤r) (v : q*r≤m-q)
    (cup : Short z 0 N (m-1)) (cap : Short (flip z) 0 N d)
    (wide : Separate z N (m-q+1) (d-1)) (tight : Separate z N (m-q) d) (H : Nat) :
    N≤limit m d q r H (widthBound m q r)
        (choose (m+d-3) (d-2)) (choose (m+d-1) d) (choose (m+d-q-1) d) := by
  have a : r≤m-q := Nat.le_trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right r p) v
  have G := balanced p (by omega : q<m) (by omega : 0<r) v
  let P := make four sm (by omega : 2≤d) cup cap
  have up : Rise P := by
    intro x y w xy yw wn u
    exact step_rev (range_rank (by omega : 1≤d)) (growth_rank (four_flip four) (by omega) cap)
      xy yw wn u
  have law : Law G P := ⟨sd,four,up,wide,tight⟩
  have b := bound law H (by omega)
  rw [box_val _ _ (by omega),box_val _ _ (by omega),box_val _ _ (by omega),
      show d-2+m-1=m+d-3 by omega,show d+m-1=m+d-1 by omega,
      show d+(m-q)-1=m+d-q-1 by omega] at b
  exact b

#print axioms fixed_cap

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks

