import Std
/- The mixed rank obstruction for two longest chains with a common start.
   Here t counts edges, t >= 4, the polygon size forbidden is t + 3.
   The additional four-point obstruction uses t = 4. No SAT computation. -/

namespace DoubleEnd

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


@[simp] theorem unflip : flip (flip z) = z := by
  funext i j k
  simp [flip]

theorem invert {i j k : Nat} (e : z i j k = false) : flip z i j k = true := by
  simp [flip,e]

theorem down {i j k : Nat} (e : flip z i j k = true) : z i j k = false := by
  simpa [flip] using e

structure Fan (z : Sign) (N t : Nat) (x : Nat → Nat) : Prop where
  mem : ∀ i, i ≤ t → x i < N
  inc : ∀ i j, i < j → j ≤ t → x i < x j
  turn : ∀ i j k, i < j → j < k → k ≤ t → z (x i) (x j) (x k) = true

variable {x : Nat → Nat} {t j k : Nat}

theorem Fan.slice (A : Fan z N t x) (i j : Nat) (lt : i < j) (le : j ≤ t) :
    Walk z (x i) (x (i+1)) (x (j-1)) (x j) (j-i) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i = j
    · subst j
      have h := A.inc i (i+1) (by omega) le
      simpa using Walk.one (z:=z) h
    have w := ih (by omega) (by omega)
    rw [show j+1-i = j-i+1 by omega,Nat.add_sub_cancel]
    exact .more w (A.inc _ _ (by omega) le) (A.turn _ _ _ (by omega) (by omega) le)

theorem Walk.fan (w : Walk z a b c e t) (H : Four z N) (en : e<N) :
    ∃ x, Fan z N t x ∧ x 0=a ∧ x 1=b ∧ x (t-1)=c ∧ x t=e := by
  induction w with
  | one lt =>
    refine ⟨fun r => if r = 0 then a else b,⟨?_,?_,?_⟩,rfl,rfl,rfl,rfl⟩
    · intro u _
      dsimp
      split <;> omega
    · intro u v uv vle
      rw [show u=0 by omega,show v=1 by omega]
      exact lt
    · intros; omega
  | @more c e t f w ef tr ih =>
    obtain ⟨x,A,x0,x1,xc,xe⟩ := ih (by omega)
    obtain ⟨_,_,_,ht,_⟩ := w.order
    let y := fun i => if i≤t then x i else f
    have back : ∀ i, i ≤ t → y i = x i := fun i h => if_pos h
    have last : y (t+1)=f := if_neg (by omega)
    have lt : ∀ i, i<t → x i<e := by
      intro i le
      rw [← xe]
      exact A.inc _ _ le (by omega)
    have tip : ∀ i, i<t → z (x i) e f=true := by
      intro i it
      by_cases h : i=t-1
      · rw [h,xc]; exact tr
      have bnd := A.inc i (t-1) (by omega) (by omega)
      have ord := A.inc (t-1) t (by omega) (by omega)
      have tri := A.turn i (t-1) t (by omega) (by omega) (by omega)
      rw [xc] at bnd tri ord
      rw [xe] at tri ord
      exact (both H bnd ord ef en tri tr).2
    refine ⟨y,⟨?_,?_,?_⟩,(back 0 (by omega)).trans x0,(back 1 ht).trans x1,?_,last⟩
    · intro i le
      by_cases h : i ≤ t
      · rw [back _ h]; exact A.mem i h
      · rw [show i=t+1 by omega,last]; exact en
    · intro i j ij le
      rw [back _ (by omega : i ≤ t)]
      by_cases h : j ≤ t
      · rw [back _ h]; exact A.inc i j ij h
      rw [show j=t+1 by omega,last]
      by_cases m : i=t
      · rw [m,xe]; exact ef
      · exact Nat.lt_trans (lt i (by omega)) ef
    · intro i j k ij jk le
      rw [back _ (by omega : i ≤ t),back _ (by omega : j ≤ t)]
      by_cases h : k ≤ t
      · rw [back _ h]; exact A.turn i j k ij jk h
      rw [show k=t+1 by omega,last]
      by_cases m : j=t
      · rw [m,xe]; exact tip i (by omega)
      have base := A.turn i j t ij (by omega) (by omega)
      rw [xe] at base
      exact (both H (A.inc _ _ ij (by omega)) (lt j (by omega)) ef en base (tip j (by omega))).1
    · simpa using (back t (by omega)).trans xe

end DoubleEnd

namespace DoubleEnd
variable {z : Sign} {N q r s a b c d e t i j k l : Nat} {x y : Nat → Nat}

structure Good (z : Sign) (N t : Nat) : Prop where
  large : 4 ≤ t
  four : Four z N
  pos : Short z 0 N t
  neg : Short (flip z) 0 N t
  split : Separate z N t 3
  swap : Separate z N 3 t

theorem Good.rev (G : Good z N t) : Good (flip z) N t := by
  refine ⟨G.large,four_flip G.four,G.neg,by simpa using G.pos,?_,?_⟩
  · intro _ _ _ _ _ _ h k u
    rw [unflip] at k
    exact G.swap k h u
  · intro _ _ _ _ _ _ h k u
    rw [unflip] at k
    exact G.split k h u

def Begin (z : Sign) (N t s : Nat) := ∃ b c e, Walk z s b c e t ∧ e<N
def End (z : Sign) (t e : Nat) := ∃ a b c, Walk z a b c e t
def Quiet (z : Sign) (N t r : Nat) := ¬Begin z N t r ∧ ¬Begin (flip z) N t r
def Rank (z : Sign) (k q r : Nat) := ∃ a b, Walk z a b q r k

theorem Quiet.rev (R : Quiet z N t r) : Quiet (flip z) N t r :=
  ⟨R.2,by simpa using R.1⟩

theorem End.block (H : Short z 0 N t) (E : End z t r)
    (rs : r<s) (sn : s<N) : Rank (flip z) 2 r s := by
  obtain ⟨a,b,c,w⟩ := E
  have cr := w.order.2.2.1
  have tr : z c r s=false := by
    cases h : z c r s with
    | false => rfl
    | true =>
      have := H (w.more rs h) (by omega) sn
      omega
  exact ⟨c,r,.more (.one cr) rs (invert tr)⟩

theorem End.still (G : Good z N t) (P : End z t r) (Q : End (flip z) t r) :
    Quiet z N t r := by
  suffices h : ∀ {h : Sign}, Good h N t → End (flip h) t r → ¬Begin h N t r from
    ⟨h G Q,h G.rev (by simpa using P)⟩
  intro h K A B
  obtain ⟨b,c,e,w,en⟩ := B
  obtain ⟨l,j,i,u⟩ := A
  have ir := u.order.2.2.1
  have rb := w.order.1
  have be := w.order.2.1
  cases p : h i r b with
  | true =>
    have := K.pos (w.front ir p) (by omega) en
    omega
  | false =>
    have := K.neg (u.more rb (invert p)) (by omega) (by omega)
    omega

theorem Rank.n2 (B : Short z 0 N t) (T : 4 ≤ t)
    (I : Rank z (t-1) q r) (rs : r<s) (sa : s<a) (an : a<N)
    (i : z q r s=true) (j : z r s a=true) : False := by
  obtain ⟨_,_,w⟩ := I
  have := B ((w.more rs i).more sa j) (by omega) an
  omega

theorem Rank.n3 (B : Short z 0 N t) (T : 4 ≤ t)
    (I : Rank z (t-2) q r) (rs : r<s) (sa : s<a) (ab : a<b) (bn : b<N)
    (i : z q r s=true) (j : z r s a=true) (k : z s a b=true) : False := by
  obtain ⟨_,_,w⟩ := I
  have := B (((w.more rs i).more sa j).more ab k) (by omega) bn
  omega

theorem skip (H : Four z N) (i : a<b) (j : b<c) (k : c<d) (n : d<N)
   (u : z a b c=true) (v : z a c d=true) : z a b d=true := by
  have h := H i j k n
  unfold Rising at h
  grind

theorem slide (H : Four z N) (i : a<b) (j : b<c) (k : c<d) (n : d<N)
   (u : z a b d=true) (v : z b c d=true) : z a c d=true := by
  have h := H i j k n
  unfold Rising at h
  grind

theorem Fan.nose (G : Good z N t) (A : Fan z N t x) (R : Quiet z N t r)
    (h : r<x 0) : z r (x 0) (x 1)=false ∧ z r (x 1) (x 2)=false ∧ z r (x 0) (x 2)=false := by
  have T := G.large
  have first : ∀ i, i≤1 → z r (x i) (x (i+1))=false := by
    intro i ii
    have ri : r<x i := by
      by_cases u : i=0
      · rwa [u]
      exact Nat.lt_trans h (A.inc _ i (by omega) (by omega))
    cases u : z r (x i) (x (i+1)) with
    | false => rfl
    | true =>
      have W := (A.slice i (t+i-1) (by omega) (by omega)).front ri u
      rw [show t+i-1-i+1=t by omega] at W
      exact False.elim (R.1 ⟨_,_,_,W,A.mem _ (by omega)⟩)
  have U := first 0 (by omega)
  have V := first 1 (by omega)
  refine ⟨U,V,down (skip G.rev.four h (A.inc 0 1 (by omega) (by omega))
     (A.inc 1 2 (by omega) (by omega)) (A.mem _ (by omega)) (invert U) (invert V))⟩

end DoubleEnd

namespace DoubleEnd
variable {z : Sign} {N q r s a b c d e t i j k l : Nat} {x y : Nat → Nat}

def Reach (z : Sign) (N k q r : Nat) := ∃ c e, Walk z q r c e k ∧ e<N

def Deny (z : Sign) (N k q r : Nat) := q<r ∧ ¬Reach z N k q r

theorem Deny.n2 (F : Deny z N 3 q r) (rs : r<s) (sa : s<a) (an : a<N)
    (i : z q r s=true) (j : z r s a=true) : False :=
  F.2 ⟨_,_,.more (.more (.one F.1) rs i) sa j,an⟩

theorem Deny.n3 (F : Deny z N 4 q r) (rs : r<s) (sa : s<a) (ab : a<b) (bn : b<N)
    (i : z q r s=true) (j : z r s a=true) (k : z s a b=true) : False :=
  F.2 ⟨_,_,.more (.more (.more (.one F.1) rs i) sa j) ab k,bn⟩

theorem Rank.block2 (P : Rank z (t-1) q r) (H : Short z 0 N t) (T : 4 ≤ t) :
    Deny z N 3 q r := by
  refine ⟨?_,?_⟩
  · obtain ⟨_,_,w⟩ := P; exact w.order.2.2.1
  · rintro ⟨_,_,w,en⟩
    cases w with
    | more w i b =>
      cases w with
      | more w j a =>
        cases w with
        | one => exact P.n2 H T j i en a b
        | more w => cases w

theorem Rank.block3 (P : Rank z (t-2) q r) (H : Short z 0 N t) (T : 4 ≤ t) :
    Deny z N 4 q r := by
  refine ⟨?_,?_⟩
  · obtain ⟨_,_,w⟩ := P; exact w.order.2.2.1
  · rintro ⟨_,_,w,en⟩
    cases w with
    | more w i c =>
      cases w with
      | more w j b =>
        cases w with
        | more w k a =>
          cases w with
          | one => exact P.n3 H T k j i en a b c
          | more w => cases w

structure Fork (z : Sign) (N t q r : Nat) (x y : Nat → Nat) : Prop where
  G : Good z N t
  R : Quiet z N t r
  qr : q < r
  rs : r < x 0
  st : y 0 = x 0
  I : Deny z N 3 q r
  D : Deny (flip z) N 4 q r
  A : Fan z N t x
  B : Fan (flip z) N t y

namespace Fork

variable (K : Fork z N t q r x y)

include K

theorem before_y : r < y 0 := K.st.symm ▸ K.rs

theorem below : z q r (x 0)=false := by
  have T := K.G.large
  have h := (K.B.nose K.G.rev K.R.rev K.before_y).1
  have e : z r (y 0) (y 1)=true := by simpa [flip] using h
  rw [← K.st]
  cases u : z q r (y 0) with
  | false => rfl
  | true =>
    exact False.elim (K.I.n2 K.before_y (K.B.inc 0 1 (by omega) (by omega))
      (K.B.mem _ (by omega)) u e)

theorem far (j : Nat) (hi : j≤t) :
    x 2 < y j → z (x 1) (x 2) (y j)=true := by
  intro w
  have T := K.G.large
  obtain ⟨u,v,_⟩ := K.A.nose K.G K.R K.rs
  have m := K.A.inc 0 1 (by omega) (by omega)
  have n := K.A.inc 1 2 (by omega) (by omega)
  have q1 := (both K.G.rev.four K.qr K.rs m (K.A.mem _ (by omega)) (invert K.below) (invert u)).1
  cases e : z (x 1) (x 2) (y j) with
  | true => rfl
  | false =>
    exact False.elim (K.D.n3 (Nat.lt_trans K.rs m) n w (K.B.mem _ hi)
      q1 (invert v) (invert e))

theorem side : y t ≤ x 2 := by
  have T := K.G.large
  by_cases w : x 2 < y t
  · have full := K.B.slice 0 t (by omega) (by omega)
    have cut := (K.A.slice 0 2 (by omega) (by omega)).more w (K.far t (by omega) w)
    rw [K.st,Nat.sub_zero] at full
    exact False.elim (K.G.swap cut full (K.B.mem _ (by omega)))
  · omega

theorem tip : z r (x 0) (y (t-1))=true := by
  have T := K.G.large
  have ht := K.B.turn 0 (t-1) t (by omega) (by omega) (by omega)
  have i := K.B.inc 0 (t-1) (by omega) (by omega)
  rw [K.st] at ht i
  cases h : z r (x 0) (y (t-1)) with
  | true => rfl
  | false =>
    exact False.elim (K.D.n3 K.rs i (K.B.inc _ _ (by omega) (by omega))
      (K.B.mem _ (by omega)) (invert K.below) (invert h) ht)

theorem inside : z (y (t-1)) (x 2) (x 3)=true := by
  have T := K.G.large
  have hs := K.side
  have iy := K.B.inc (t-1) t (by omega) (by omega)
  have i2 : y (t-1)<x 2 := by omega
  have i := K.B.inc 0 (t-1) (by omega) (by omega)
  rw [K.st] at i
  have h := K.tip
  have hn := (K.A.nose K.G K.R K.rs).2.2
  have mid := K.G.four K.rs i i2 (K.A.mem _ (by omega))
  have up := K.G.four i i2 (K.A.inc 2 3 (by omega) (by omega)) (K.A.mem _ (by omega))
  have go := K.A.turn 0 2 3 (by omega) (by omega) (by omega)
  unfold Rising at mid up
  grind

end Fork
end DoubleEnd

namespace DoubleEnd
variable {z : Sign} {N q r s a b c d e t i j k l : Nat} {x y : Nat → Nat}

namespace Fork
variable (K : Fork z N t q r x y)
include K

theorem short_cross (i j : Nat) (i1 : 1≤i) (ij : i<j) (jt : j≤t) :
    z (y i) (y j) (x t)=true := by
  have T := K.G.large
  have Y : y j ≤ x 2 := by
    by_cases h : j=t
    · rw [h]; exact K.side
    · exact Nat.le_trans (Nat.le_of_lt (K.B.inc j t (by omega) (by omega))) K.side
  have s := K.B.inc 0 i (by omega) (by omega)
  have t1 := K.B.turn 0 i j (by omega) ij jt
  have w := K.A.slice 0 t (by omega) (by omega)
  rw [K.st] at s t1
  rw [Nat.sub_zero] at w
  have h := K.A.inc 2 t (by omega) (by omega)
  cases e : z (y i) (y j) (x t) with
  | true => rfl
  | false =>
    exact False.elim (K.G.split w
      (.more (.more (.one s) (K.B.inc i j ij jt) t1) (by omega) (invert e)) (K.A.mem _ (by omega)))

theorem same (j : Nat) (j1 : 1 ≤ j) (jt : j+2 ≤ t) :
    z r (y j) (y (j+1))=true := by
  have T := K.G.large
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : j=0
    · subst j
      simpa [flip] using (K.B.nose K.G.rev K.R.rev K.before_y).2.1
    have u := ih (by omega) (by omega)
    have i := K.B.inc j (j+1) (by omega) (by omega)
    have xt := K.A.inc 2 t (by omega) (by omega)
    have ry := Nat.lt_trans K.before_y (K.B.inc 0 j (by omega) (by omega))
    have yt := K.B.inc (j+1) t (by omega) (by omega)
    have h := K.side
    have p := (both K.G.four ry i (by omega : y (j+1) < x t) (K.A.mem _ (by omega))
      u (K.short_cross j (j+1) (by omega) (by omega) (by omega))).2
    have a : z q r (y (j+1))=false := by
      cases m : z q r (y (j+1)) with
      | false => rfl
      | true =>
        exact False.elim (K.I.n2 (by omega) (by omega) (K.A.mem _ (by omega)) m p)
    cases f : z r (y (j+1)) (y (j+1+1)) with
    | true => rfl
    | false =>
      exact False.elim (K.D.n3 (by omega) (K.B.inc _ _ (by omega) (by omega))
        (K.B.inc _ (j+1+2) (by omega) (by omega)) (K.B.mem _ (by omega))
        (invert a) (invert f) (K.B.turn _ _ _ (by omega) (by omega) (by omega)))

theorem last_corner : z (y (t-2)) (y (t-1)) (x 3)=true := by
  have T := K.G.large
  have i := K.A.inc 2 3 (by omega) (by omega)
  have j := K.B.inc (t-1) t (by omega) (by omega)
  have h := K.side
  have u := K.B.slice 0 (t-1) (by omega) (by omega)
  rw [K.st,Nat.sub_zero,show t-1-1=t-2 by omega] at u
  cases p : z (y (t-2)) (y (t-1)) (x 3) with
  | true => rfl
  | false =>
    have cap := u.more (by omega : y (t-1)<x 3) (invert p)
    rw [show t-1+1=t by omega] at cap
    exact False.elim (K.G.swap (K.A.slice 0 3 (by omega) (by omega)) cap (K.A.mem _ (by omega)))

theorem impossible : False := by
  have T := K.G.large
  have h := K.side
  have yb := K.B.inc (t-1) t (by omega) (by omega)
  have l := K.A.inc 2 3 (by omega) (by omega)
  have u := K.A.inc 3 4 (by omega) (by omega)
  have w := (both K.G.four (by omega : y (t-1)<x 2) l u (K.A.mem _ (by omega))
    K.inside (K.A.turn _ _ _ (by omega) (by omega) (by omega))).2
  have key := K.same (t-2) (by omega) (by omega)
  rw [show t-2+1=t-1 by omega] at key
  have e := K.A.slice 3 t (by omega) (by omega)
  have o := K.B.inc (t-2) (t-1) (by omega) (by omega)
  have b := Nat.lt_trans K.before_y (K.B.inc 0 (t-2) (by omega) (by omega))
  have chain := ((e.front (by omega : y (t-1)<x 3) w).front o K.last_corner).front b key
  rw [show t-3+1+1+1=t by omega] at chain
  exact K.R.1 ⟨_,_,_,chain,K.A.mem _ (by omega)⟩

end Fork

theorem opposite (G : Good z N t) (R : Quiet z N t r) (rs : r<s)
    (P : Begin z N t s) (Q : Begin (flip z) N t s)
    (I : Deny z N 3 q r) (D : Deny (flip z) N 4 q r) : False := by
  obtain ⟨_,_,_,u,en⟩ := P
  obtain ⟨_,_,_,v,fn⟩ := Q
  obtain ⟨a,A,a0,_⟩ := u.fan G.four en
  obtain ⟨b,B,b0,_⟩ := v.fan G.rev.four fn
  have qr : q < r := I.1
  have K : Fork z N t q r a b := ⟨G,R,qr,by omega,by omega,I,D,A,B⟩
  exact K.impossible

theorem mixed (G : Good z N t) (R : Quiet z N t r) (rs : r<s)
    (P : Begin z N t s) (Q : Begin (flip z) N t s)
    (I : Rank z (t-1) q r) (D : Rank (flip z) (t-2) q r) : False := by
  exact opposite G R rs P Q (I.block2 G.pos G.large) (D.block3 G.neg G.large)

end DoubleEnd

namespace DoubleEnd
variable {z : Sign} {N q r s a b c d e t i j k l : Nat} {x y : Nat → Nat}

def Ends (z : Sign) (t r : Nat) := End z t r ∧ End (flip z) t r
def Begins (z : Sign) (N t s : Nat) := Begin z N t s ∧ Begin (flip z) N t s

theorem Ends.rev (h : Ends z t r) : Ends (flip z) t r := ⟨h.2,by simpa using h.1⟩
theorem Begins.rev (h : Begins z N t s) : Begins (flip z) N t s := ⟨h.2,by simpa using h.1⟩
theorem Begins.inside (h : Begins z N t s) : s<N := by
  obtain ⟨_,_,_,w,en⟩ := h.1
  have u := w.order
  omega

theorem forced (G : Good z N 4) (aq : a<q) (qr : q<r) (rs : r<s)
    (P : End (flip z) 4 a) (Q : End z 4 q) (R : Quiet z N 4 r) (S : Begins z N 4 s) :
    z a q r=false := by
  have sn := S.inside
  have i := P.block G.neg aq (by omega)
  rw [unflip] at i
  obtain ⟨u,v,w⟩ := i
  cases h : z a q r with
  | false => rfl
  | true =>
    exact False.elim (mixed G R rs S.1 S.2 ⟨u,v,w.more qr h⟩ (Q.block G.pos qr (by omega)))

theorem barrier (G : Good z N 4) (aq : a<q) (qr : q<r) (rs : r<s)
    (P : Ends z 4 a) (Q : Ends z 4 q) (R : Quiet z N 4 r) (S : Begins z N 4 s) :
    False := by
  have k := forced G aq qr rs P.2 Q.1 R S
  have l := forced G.rev aq qr rs P.rev.2 Q.rev.1 R.rev S.rev
  simp [flip,k] at l

theorem at_most_two (G : Good z N 4) (aq : a<q) (qr : q<r) (rs : r<s)
    (P : Ends z 4 a) (Q : Ends z 4 q) (R : Ends z 4 r) (S : Begins z N 4 s) :
    False := barrier G aq qr rs P Q (R.1.still G R.2) S

#print axioms mixed
#print axioms barrier
#print axioms at_most_two
end DoubleEnd

namespace DoubleEnd
variable {z : Sign} {N q r s a : Nat}

theorem quiet_turn (G : Good z N 4) (aq : a<q) (qr : q<r) (rs : r<s)
    (P : Quiet z N 4 a) (Q : Quiet z N 4 q) (R : Quiet z N 4 r) (S : Begins z N 4 s) :
    z a q r=false := by
  cases h : z a q r with
  | false => rfl
  | true =>
    exfalso
    apply opposite G R rs S.1 S.2 (q:=q)
    · refine ⟨qr,?_⟩
      rintro ⟨u,v,w,en⟩
      exact P.1 ⟨q,u,v,w.front aq h,en⟩
    · refine ⟨qr,?_⟩
      rintro ⟨u,v,w,en⟩
      exact Q.2 ⟨r,u,v,w,en⟩

theorem quiet_three (G : Good z N 4) (aq : a<q) (qr : q<r) (rs : r<s)
    (P : Quiet z N 4 a) (Q : Quiet z N 4 q) (R : Quiet z N 4 r) (S : Begins z N 4 s) :
    False := by
  have k := quiet_turn G aq qr rs P Q R S
  have l := quiet_turn G.rev aq qr rs P.rev Q.rev R.rev S.rev
  simp [flip,k] at l

#print axioms opposite
#print axioms quiet_three
end DoubleEnd

