import Std
/-
Splicing long cups and caps with different lengths. Lean 4.24, Std only.
All lengths count edges. The two thresholds are t+3 and s+3.
The finite sign table must satisfy Four and two exclusions, written as Data.
The conclusion of splice uses just one exclusion globally and one missing cap.
Theorems jump, reduce, transitive, acyclic, odd treat alternating paths.
-/

namespace Shortcut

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

end Shortcut
namespace Shortcut
def Chain (z : Sign) (u v k : Nat) := ∃ x y, Walk z u x y v k
variable {z : Sign} {u v k a b c d N : Nat}
theorem Chain.lt (e : Chain z u v k) : u<v := by
  obtain ⟨_,_,e⟩ := e
  have := e.order; omega

theorem link (i : a<b) (j : b<c) (k : c<d)
    (e : z a b c=true) (f : z b c d=true) : Chain z a d 3 :=
  ⟨b,c,.more (.more (.one i) j e) k f⟩

theorem forbid (H : Separate z N u v) (e : Chain z a c u) (f : Chain (flip z) a c v)
    (en : c<N) : False := by
  obtain ⟨_,_,e⟩ := e
  obtain ⟨_,_,f⟩ := f
  exact H e f en

theorem backward (H : Four z N) (i : a<b) (j : b<c) (k : c<d) (n : d<N)
    (p : z a c d=false) (q : z b c d=true) : z a b c=false ∧ z a b d=false := by
  have := H i j k n
  unfold Rising at this; grind
theorem advance (H : Four z N) (i : a<b) (j : b<c) (k : c<d) (n : d<N)
    (p : z a b d=true) (q : z b c d=false) : z a b c=true := by
  have := H i j k n
  unfold Rising at this; grind
end Shortcut

namespace Shortcut
variable {z : Sign} {a b c d N t s j p q u v w : Nat} {x y : Nat → Nat}

theorem endFan (X : Fan z N (t+3) x) (a0 : x 0 = a)  (vd : x (t+2)<d) (tr : z (x (t+1)) (x (t+2)) d = true) :
    Chain z a d (t+3) := by
  have r := X.slice 0 (t+2) (by omega) (by omega)
  rw [a0,Nat.sub_zero,show t+2-1=t+1 by omega] at r
  exact ⟨_,_,r.more vd tr⟩

theorem pivot (H : Four z N) (X : Fan z N (t+3) x) (a0 : x 0=a)
    (cd : x (t+3)<d) (dn : d<N)
    (up : x (t+1)<p) (pq : p<q) (qc : q<x (t+3))
    (pc : z (x (t+1)) p (x (t+3))=false)
    (turn : z (x t) p q=true) (atD : z p q d=true) : Chain z a d (t+3) := by
  have wu := X.inc t (t+1) (by omega) (by omega)
  have wuc := X.turn t (t+1) (t+3) (by omega) (by omega) (by omega)
  have wup := advance H wu up (by omega) (by omega) wuc pc
  have wp : x t < p := by omega
  cases t with
  | zero =>
    rw [a0] at wp turn
    exact link wp pq (by omega) turn atD
  | succ t =>
    have r := X.slice 0 (t+1) (by omega) (by omega)
    rw [a0,Nat.sub_zero,Nat.add_sub_cancel] at r
    have wwu := X.turn t (t+1) (t+1+1) (by omega) (by omega) (by omega)
    have tw := X.inc t (t+1) (by omega) (by omega)
    have twp := (both H tw wu up (by omega) wwu wup).1
    exact ⟨_,_,((r.more wp twp).more pq turn).more (by omega : q<d) atD⟩

theorem tail (X : Fan (flip z) N (s+3) y) (yc : y (s+3)=c)
    (wp : w<y 1) (k : z w (y 1) (y 2)=false) : Chain (flip z) w c (s+3) := by
  have r := X.slice 1 (s+3) (by omega) (by omega)
  rw [yc] at r
  have t := r.front wp (invert k)
  rw [Nat.sub_add_cancel (by omega : 1≤s+3)] at t
  exact ⟨_,_,t⟩

theorem fan_shortcut (H : Four z N) (G : Separate z N 3 (s+3))
    (X : Fan z N (t+3) x) (Y : Fan (flip z) N (s+3) y)
    (a0 : x 0=a) (b0 : y 0=b) (xc : x (t+3)=c) (yc : y (s+3)=c)
    (cd : c<d) (dn : d<N) (miss : ¬Chain (flip z) b d 3) :
    Chain z a d (t+3) := by
  have uv := X.inc (t+1) (t+2) (by omega) (by omega)
  have vc := X.inc (t+2) (t+3) (by omega) (by omega)
  have uvc := X.turn (t+1) (t+2) (t+3) (by omega) (by omega) (by omega)
  rw [xc] at vc uvc
  cases hd : z (x (t+1)) (x (t+2)) d with
  | true => exact endFan X a0 (by omega) hd
  | false =>
    have ub : x (t+1)≤b := by
      by_cases bu : b<x (t+1)
      · cases t' : z b (x (t+1)) (x (t+2)) with
        | true =>
          have neg : Chain (flip z) b c (s+3) := by
            have w := Y.slice 0 (s+3) (by omega) (by omega)
            rw [b0,yc,Nat.sub_zero] at w
            exact ⟨_,_,w⟩
          exact (forbid G (link bu uv vc t' uvc) neg (by omega)).elim
        | false => exact (miss (link bu uv (by omega) (invert t') (invert hd))).elim
      omega
    have ucd : z (x (t+1)) c d=false := by
      have P := H uv vc cd dn
      unfold Rising at P; grind
    have bp := Y.inc 0 1 (by omega) (by omega)
    have pq := Y.inc 1 2 (by omega) (by omega)
    have qc := Y.inc 2 (s+3) (by omega) (by omega)
    have bpq := Y.turn 0 1 2 (by omega) (by omega) (by omega)
    have bpc := Y.turn 0 1 (s+3) (by omega) (by omega) (by omega)
    rw [b0] at bp bpq bpc
    rw [yc] at qc bpc
    have pcd : z (y 1) c d=true := by
      cases e : z (y 1) c d with
      | true => rfl
      | false => exact (miss (link bp (by omega) cd bpc (invert e))).elim
    have pqd : z (y 1) (y 2) d=true := by
      cases e : z (y 1) (y 2) d with
      | true => rfl
      | false => exact (miss (link bp pq (by omega) bpq (invert e))).elim
    have wpq : z (x t) (y 1) (y 2)=true := by
      cases e : z (x t) (y 1) (y 2) with
      | true => rfl
      | false =>
        have wu := X.inc t (t+1) (by omega) (by omega)
        have r := X.slice t (t+3) (by omega) (by omega)
        rw [xc,show t+3-t=3 by omega] at r
        exact (forbid G ⟨_,_,r⟩ (tail Y yc (by omega) e) (by omega)).elim
    have pc := (backward H (show x (t+1)<y 1 by omega) (by omega) cd dn ucd pcd).1
    rw [← xc] at pc qc cd
    exact pivot H X a0 cd dn (by omega) pq qc pc wpq pqd

end Shortcut

namespace Shortcut
variable {z : Sign} {a b c d N t s u v : Nat}

theorem splice (H : Four z N) (G : Separate z N 3 (s+3))
    (X : Chain z a c (t+3)) (Y : Chain (flip z) b c (s+3))
    (cd : c<d) (dn : d<N) (miss : ¬Chain (flip z) b d 3) :
    Chain z a d (t+3) := by
  obtain ⟨_,_,X⟩ := X
  obtain ⟨_,_,Y⟩ := Y
  obtain ⟨x,A,x0,_,_,xc⟩ := X.fan H (by omega)
  obtain ⟨y,B,y0,_,_,yc⟩ := Y.fan (four_flip H) (by omega)
  exact fan_shortcut H G A B x0 y0 xc yc cd dn miss

def rev (N i : Nat) := N-1-i
def mirror (z : Sign) (N : Nat) : Sign := fun a b c => z (rev N c) (rev N b) (rev N a)
theorem rev_lt (h : a<b) (n : b<N) : rev N b < rev N a := by unfold rev; omega
theorem rev_in (n : a<N) : rev N a<N := by unfold rev; omega
theorem twice (n : a<N) : rev N (rev N a)=a := by unfold rev; omega

theorem invertFour (H : Four z N) : Four (mirror z N) N := by
  intro a b c d ab bc cd dn
  exact Or.symm (H (rev_lt cd dn) (rev_lt bc (by omega))
    (rev_lt ab (by omega)) (rev_in (by omega)))

theorem Chain.reverse (X : Chain z a b t) (H : Four z N) (en : b<N) :
    Chain (mirror z N) (rev N b) (rev N a) t := by
  obtain ⟨l,r,X⟩ := X
  obtain ⟨x,A,x0,_,_,xe⟩ := X.fan H en
  have pos := X.order.2.2.2.1
  let y i := rev N (x (t-i))
  have B : Fan (mirror z N) N t y := by
    refine ⟨?_,?_,?_⟩
    · intro i _
      exact rev_in (A.mem _ (by omega))
    · intro i j m n
      exact rev_lt (A.inc (t-j) (t-i) (by omega) (by omega)) (A.mem _ (by omega))
    · intro i j k h m n
      dsimp [mirror,y]
      rw [twice (A.mem _ (by omega)),twice (A.mem _ (by omega)),twice (A.mem _ (by omega))]
      exact A.turn _ _ _ (by omega) (by omega) (by omega)
  have r := B.slice 0 t pos (by omega)
  have b0 : y 0=rev N b := by simp [y,xe]
  have be : y t=rev N a := by simp [y,x0]
  rw [b0,be,Nat.sub_zero] at r
  exact ⟨_,_,r⟩

theorem Chain.unreverse (X : Chain (mirror z N) a b t) (H : Four z N) (en : b<N) :
    Chain z (rev N b) (rev N a) t := by
  obtain ⟨l,r,X⟩ := X
  obtain ⟨x,A,x0,_,_,xe⟩ := X.fan (invertFour H) en
  have pos := X.order.2.2.2.1
  let y i := rev N (x (t-i))
  have B : Fan z N t y := by
    refine ⟨?_,?_,?_⟩
    · intro i _
      exact rev_in (A.mem _ (by omega))
    · intro i j m n
      exact rev_lt (A.inc (t-j) (t-i) (by omega) (by omega)) (A.mem _ (by omega))
    · intro i j k h m n
      exact A.turn (t-k) (t-j) (t-i) (by omega) (by omega) (by omega)
  have r := B.slice 0 t pos (by omega)
  have b0 : y 0=rev N b := by simp [y,xe]
  have be : y t=rev N a := by simp [y,x0]
  rw [b0,be,Nat.sub_zero] at r
  exact ⟨_,_,r⟩

theorem mirrorSep (H : Four z N) (G : Separate z N u v) :
    Separate (mirror z N) N u v := by
  intro i j k l m n X Y en
  have i0 := X.order
  exact forbid G ((show Chain (mirror z N) i l u from ⟨_,_,X⟩).unreverse H en)
    ((show Chain (mirror (flip z) N) i l v from ⟨_,_,Y⟩).unreverse (four_flip H) en)
    (rev_in (by omega))

end Shortcut

namespace Shortcut
variable {z : Sign} {a b c d e N t s u v : Nat}
theorem flipSep (G : Separate z N u v) : Separate (flip z) N v u := by
  intro i j k l m n X Y en
  rw [unflip] at Y
  exact G Y X en

structure Data (z : Sign) (N t s : Nat) : Prop where
  four : Four z N
  neg : Separate z N 3 (s+3)
  pos : Separate z N (t+3) 3

theorem Data.flipSide (P : Data z N t s) : Data (flip z) N s t :=
  ⟨four_flip P.four,flipSep P.pos,flipSep P.neg⟩

theorem jumpR (P : Data z N t s) (X : Chain z a c (t+3))
    (Y : Chain (flip z) b c (s+3)) (Z : Chain z b d (t+3))
    (cd : c<d) (en : d<N) : Chain z a d (t+3) :=
  splice P.four P.neg X Y cd en (fun e => forbid P.pos Z e en)

theorem jumpL (P : Data z N t s) (X : Chain z a c (t+3))
    (Y : Chain (flip z) b c (s+3)) (Z : Chain z b d (t+3))
    (ab : a<b) (cn : c<N) (dn : d<N) : Chain z a d (t+3) := by
  have bc := Y.lt
  have bn : b<N := by omega
  have an : a<N := by omega
  have H := P.four
  have M : Data (mirror z N) N t s := ⟨invertFour H,mirrorSep H P.neg,mirrorSep H P.pos⟩
  have A := jumpR M (Z.reverse H dn) (Y.reverse (four_flip H) cn)
    (X.reverse H cn) (rev_lt ab bn) (rev_in an)
  have B := A.unreverse H (rev_in an)
  rwa [twice an,twice dn] at B

theorem jump (P : Data z N t s) (X : Chain z a c (t+3))
    (Y : Chain (flip z) b c (s+3)) (Z : Chain z b d (t+3))
    (ok : a≤b ∨ c≤d) (cn : c<N) (dn : d<N) : Chain z a d (t+3) := by
  rcases ok with h|h
  · by_cases eq : a=b
    · subst a; exact Z
    exact jumpL P X Y Z (by omega) cn dn
  · by_cases eq : c=d
    · subst c; exact X
    exact jumpR P X Y Z (by omega) dn

theorem reduce (P : Data z N t s) (X : Chain z a c (t+3))
    (Y : Chain (flip z) b c (s+3)) (Z : Chain z b d (t+3))
    (W : Chain (flip z) e d (s+3)) (cn : c<N) (dn : d<N) :
    Chain z a d (t+3) ∨ Chain (flip z) e c (s+3) := by
  by_cases cd : c≤d
  · exact Or.inl (jump P X Y Z (Or.inr cd) cn dn)
  · exact Or.inr (jumpR P.flipSide W (by simpa using Z) Y (by omega) cn)

theorem disjoint (P : Data z N t s) (X : Chain z a c (t+3))
    (Y : Chain (flip z) a c (s+3)) (cn : c<N) : False := by
  obtain ⟨_,_,X⟩ := X
  obtain ⟨x,A,a0,_,_,ac⟩ := X.fan P.four cn
  have p := A.inc 0 1 (by omega) (by omega)
  have q := A.inc 1 2 (by omega) (by omega)
  have r := A.inc 2 (t+3) (by omega) (by omega)
  have f := A.turn 0 1 2 (by omega) (by omega) (by omega)
  have g := A.turn 1 2 (t+3) (by omega) (by omega) (by omega)
  rw [a0] at p f
  rw [ac] at r g
  exact forbid P.neg (link p q r f g) Y cn

end Shortcut


namespace Shortcut
variable {z : Sign} {a b c d e N t s : Nat}

def Before (z : Sign) (N t s a b : Nat) :=
  ∃ c, c<N ∧ Chain z a c (t+3) ∧ Chain (flip z) b c (s+3)

theorem irreflexive (P : Data z N t s) (x : Before z N t s a a) : False := by
  obtain ⟨_,en,A,B⟩ := x
  exact disjoint P A B en

theorem transitive (P : Data z N t s) (x : Before z N t s a b)
    (y : Before z N t s b e) : Before z N t s a e := by
  obtain ⟨c,cn,X,Y⟩ := x
  obtain ⟨d,dn,Z,W⟩ := y
  rcases reduce P X Y Z W cn dn with h|h
  · exact ⟨d,dn,h,W⟩
  · exact ⟨c,cn,X,h⟩

theorem earlier (P : Data z N t s) (x : Before z N t s a b)
    (lt : a<b) (Z : Chain z b d (t+3)) (dn : d<N) : Chain z a d (t+3) := by
  obtain ⟨_,en,X,Y⟩ := x
  exact jumpL P X Y Z lt en dn

inductive Travels (z : Sign) (N t s a : Nat) : Nat → Prop where
 | next {b : Nat} (step : Before z N t s a b) : Travels z N t s a b
 | join {b e : Nat} (steps : Travels z N t s a b) (step : Before z N t s b e) :
    Travels z N t s a e

theorem collapse (P : Data z N t s) (p : Travels z N t s a b) :
    Before z N t s a b := by
  induction p with
  | next step => exact step
  | join _ step ih => exact transitive P ih step

theorem acyclic (P : Data z N t s) (p : Travels z N t s a a) : False :=
  irreflexive P (collapse P p)

theorem odd (P : Data z N t s) (p : Travels z N t s a b)
    (Z : Chain z b d (t+3)) (dn : d<N) :
    Chain z a d (t+3) ∨ ∃ c, b<a ∧ d<c ∧ c<N ∧
      Chain z a c (t+3) ∧ Chain (flip z) b c (s+3) := by
  obtain ⟨c,cn,X,Y⟩ := collapse P p
  by_cases ok : a≤b ∨ c≤d
  · exact Or.inl (jump P X Y Z ok cn dn)
  exact Or.inr ⟨c,by omega,by omega,cn,X,Y⟩

#print axioms splice
#print axioms transitive
#print axioms acyclic
#print axioms odd
end Shortcut

