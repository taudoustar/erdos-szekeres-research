import Std
/-!
Ordered triples with the four-point property.
If each five positions admit a positive four-point path, then some
positive path uses at least two thirds of all positions.
The parameter r of Walk counts edges. See ChainFive.two_thirds.
Only the ordered single-chain lemma is formalized here.
-/

namespace ChainFive
abbrev Sign := Nat → Nat → Nat → Bool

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

def Rising (a b c d : Bool) :=
  (a=true → b=true) ∧ (b=true → c=true) ∧ (c=true → d=true)

def Four (z : Sign) (N : Nat) :=
  ∀ ⦃a b c d⦄, a<b → b<c → c<d → d<N →
    Rising (z a b c) (z a b d) (z a c d) (z b c d) ∨
    Rising (z b c d) (z a c d) (z a b d) (z a b c)

theorem both (h : Four z N) (i : a<b) (j : b<c) (k : c<d) (l : d<N)
    (u : z a b c=true) (v : z b c d=true) : z a b d=true ∧ z a c d=true := by
  rcases h i j k l with A|A
  · exact ⟨A.1 u,A.2.1 (A.1 u)⟩
  · exact ⟨A.2.1 (A.1 v),A.1 v⟩


def FourOfFive (z : Sign) (a b c d e : Nat) :=
  (z a b c = true ∧ z b c d = true) ∨
  (z a b c = true ∧ z b c e = true) ∨
  (z a b d = true ∧ z b d e = true) ∨
  (z a c d = true ∧ z c d e = true) ∨
  (z b c d = true ∧ z c d e = true)

def Five (z : Sign) (N : Nat) :=
  ∀ ⦃a b c d e⦄, a<b → b<c → c<d → d<e → e<N → FourOfFive z a b c d e

variable {u v x y w m : Nat}

theorem change (h : Four z N) (k : Five z N)
    (da : d<a) (ab : a<b) (bx : b<x) (xy : x<y) (yw : y<w) (wn : w<N)
    (t : z d a b = true) :
    (z a b x = true ∧ z b x y = true) ∨
    (z a b x = true ∧ z b x w = true) ∨
    (z a b y = true ∧ z b y w = true) ∨
    (z d a x = true ∧ z a x y = true ∧ z x y w = true) ∨
    (z d b x = true ∧ z b x y = true ∧ z x y w = true) := by
  have p := k ab bx xy yw wn
  have q := k da ab bx xy (by omega)
  have u := h da ab bx (by omega)
  have v := h ab bx xy (by omega)
  have j := h bx xy yw wn
  unfold Rising at *
  unfold FourOfFive at *
  grind

def Found (z : Sign) (m r : Nat) :=
  ∃ a b c d, Walk z a b c d r ∧ d < m

theorem shorten (h : Four z N) (p : Walk z u v d a r) (ab : a<b)
    (bn : b<N) (t : z d a b=true) :
    ∃ s t, Walk z s t d b r := by
  cases p with
  | one q => exact ⟨_,_,.one (Nat.lt_trans q ab)⟩
  | more q i j =>
    exact ⟨_,_,.more q (Nat.lt_trans i ab) (both h q.order.2.2.1 i ab bn j t).1⟩

theorem three (h : Four z N) (k : Five z N) (p : Walk z u v a b r)
    (bx : b<x) (xy : x<y) (yw : y<w) (wn : w<N) : Found z (w+1) (r+2) := by
  cases p with
  | one ab =>
    rcases k ab bx xy yw wn with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
    · exact ⟨_,_,_,_,.more (.more (.one ab) bx i) xy j,by omega⟩
    · exact ⟨_,_,_,_,.more (.more (.one ab) bx i) (Nat.lt_trans xy yw) j,by omega⟩
    · exact ⟨_,_,_,_,.more (.more (.one ab) (Nat.lt_trans bx xy) i) yw j,by omega⟩
    · exact ⟨_,_,_,_,.more (.more (.one (Nat.lt_trans ab bx)) xy i) yw j,by omega⟩
    · exact ⟨_,_,_,_,.more (.more (.one bx) xy i) yw j,by omega⟩
  | more old ab t =>
    have full := old.more ab t
    rcases change h k old.order.2.2.1 ab bx xy yw wn t with
      ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j,l⟩|⟨i,j,l⟩
    · exact ⟨_,_,_,_,.more (.more full bx i) xy j,by omega⟩
    · exact ⟨_,_,_,_,.more (.more full bx i) (Nat.lt_trans xy yw) j,by omega⟩
    · exact ⟨_,_,_,_,.more (.more full (Nat.lt_trans bx xy) i) yw j,by omega⟩
    · exact ⟨_,_,_,_,.more (.more (.more old (Nat.lt_trans ab bx) i) xy j) yw l,by omega⟩
    · obtain ⟨_,_,q⟩ := shorten h old ab (by omega) t
      exact ⟨_,_,_,_,.more (.more (.more q bx i) xy j) yw l,by omega⟩

theorem two_thirds_aux (h : Four z N) (k : Five z N) (n5 : 5≤N) :
    ∀ m, 2≤m → m≤N → ∃ r, Found z m r ∧ 2*m ≤ 3*(r+1) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro lo hi
    by_cases sm : m ≤ 3
    · exact ⟨1,⟨0,1,0,1,.one (by decide),by omega⟩,by omega⟩
    by_cases eq : m = 4
    · refine ⟨2,?_,by omega⟩
      rcases k (a:=0) (b:=1) (c:=2) (d:=3) (e:=4)
        (by decide) (by decide) (by decide) (by decide) n5 with
        ⟨i,_⟩|⟨i,_⟩|⟨i,_⟩|⟨i,_⟩|⟨i,_⟩
      · exact ⟨0,1,1,2,.more (.one (by decide)) (by decide) i,by omega⟩
      · exact ⟨0,1,1,2,.more (.one (by decide)) (by decide) i,by omega⟩
      · exact ⟨0,1,1,3,.more (.one (by decide)) (by decide) i,by omega⟩
      · exact ⟨0,2,2,3,.more (.one (by decide)) (by decide) i,by omega⟩
      · exact ⟨1,2,2,3,.more (.one (by decide)) (by decide) i,by omega⟩
    obtain ⟨r,⟨a,b,c,d,p,dm⟩,le⟩ := ih (m-3) (by omega) (by omega) (by omega)
    have f := three h k p (x:=m-3) (y:=m-2) (w:=m-1)
      dm (by omega) (by omega) (by omega)
    rw [show m-1+1 = m by omega] at f
    exact ⟨r+2,f,by omega⟩

theorem two_thirds (h : Four z N) (k : Five z N) (n5 : 5≤N) :
    ∃ a b c d r, Walk z a b c d r ∧ d<N ∧ 2*N ≤ 3*(r+1) := by
  obtain ⟨r,⟨a,b,c,d,p,ne⟩,le⟩ := two_thirds_aux h k n5 N (by omega) (by omega)
  exact ⟨a,b,c,d,r,p,ne,le⟩

end ChainFive

