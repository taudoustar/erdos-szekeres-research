import Staircase
/-!
# A staircase using only consecutive pairs of rows

See 相邻两行的分界传递.md. Main results are adjacent_transfer,
adjacent_staircase and adjacent_tagged. The arrays of chains are
indexed in reverse order, with row i testing passive coordinate d-1-i.
-/

/- Cut orders and splicing at one index -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D D' R S A B : Row} {P : Board z N m d}
variable {G : Grid m q r K}

/-- A row consists of two chains with endpoints that cannot share a longer cap. -/
def Blocked (_P : Board z N m d) (k : Nat) (x y : Nat) : Prop :=
  ∀ u v, ¬ Walk (flip z) x u v y (k+1)

def Ahead (P : Board z N m d) (D R S : Row) (i : Nat) : Prop :=
  time P (D i) (R i) < time P (D i) (S i)

def Apart (k : Nat) (R S : Row) := ∀ i j, i≤k → j≤k → R i<S j

theorem lag_iff (l : R i<S i) (s : S i<N) :
    ¬ Ahead P D R S i ↔ time P (D i) (S i)<time P (D i) (R i) := by
  unfold Ahead
  rw [before_iff l s,after_iff l s]
  omega

theorem no_switch (four : Four z N) (p : Flight P k D R) (s : Flight P k D S)
    (a : Apart k R S) (no : Blocked P k (R 0) (S k)) (ik : i<k)
    (bound : P.u (S i) (S (i+1))≤P.u (R i) (R (i+1))) :
    Ahead P D R S (i+1) → Ahead P D R S i := by
  intro u
  apply Classical.byContradiction
  intro v
  have lo := (lag_iff (a i i (by omega) (by omega)) (s.valid i (by omega))).mp v
  obtain ⟨x,y,t⟩ := one_bridge four p s a ik lo u bound
  exact no x y t

theorem ahead_bottom (_p : Flight P k D R) (s : Flight P k D S) (a : Apart k R S)
    (zero : D k=0) : Ahead P D R S k := by
  have l := a k k (by omega) (by omega)
  have v := s.valid k (by omega)
  unfold Ahead
  rw [before_iff l v,zero]
  exact (ubd P l v).1

theorem lag_top (_p : Flight P k D R) (s : Flight P k D S) (a : Apart k R S)
    (top : D 0=m) : ¬Ahead P D R S 0 := by
  have l := a 0 0 (by omega) (by omega)
  have v := s.valid 0 (by omega)
  unfold Ahead
  rw [before_iff l v,top]
  exact Nat.not_lt_of_ge (Nat.le_of_lt (ubd P l v).2)

def blend (R A : Row) (i j : Nat) := if j≤i then R j else A j

theorem Flight.join (p : Flight P k D R) (q' : Flight P k D A)
    (eq : R i=A i) : Flight P k D (blend R A i) := by
  constructor
  · intro j h;unfold blend;split
    · exact p.valid j h
    exact q'.valid j h
  intro j h
  unfold blend
  by_cases c : j<i
  · rw [if_pos (by omega),if_pos (by omega)];exact p.trip j h
  by_cases l : j=i
  · subst j;rw [if_pos (by omega),if_neg (by omega),eq];exact q'.trip _ h
  rw [if_neg (by omega),if_neg (by omega)];exact q'.trip j h

theorem Flight.join_cuts (p : Flight P k D R) (q' : Flight P k D' R)
    (i : Nat) : Flight P k (blend D D' i) R := by
  refine ⟨p.valid,?_⟩
  intro j h
  have e := p.trip j h
  have f := q'.trip j h
  unfold blend;split <;> split <;> omega

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair

/- Changing one chain at a time -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D D' R S A B : Row} {P : Board z N m d}
variable {G : Grid m q r K}

/-- The later of two chains, pointwise in the cut orders. -/
theorem later (p : Flight P k D R) (r' : Flight P k D A) :
    ∃ V, Flight P k D V ∧
      (∀ j, V j=R j ∨ V j=A j) ∧
      ∀ j, time P (D j) (V j)=max (time P (D j) (R j)) (time P (D j) (A j)) := by
  let f := fun T : Row => T=R ∨ T=A
  obtain ⟨V,g⟩ := maxima P D (U:=f) ⟨R,.inl rfl⟩
  have t (j) : V j=R j ∨ V j=A j := by
    obtain ⟨B,u,w⟩ := g.atRow j
    rcases (show B=R ∨ B=A from u) with rfl|rfl <;> simp [w]
  have q (X) (b : f X) : Flight P k D X := by
    rcases (show X=R ∨ X=A from b) with rfl|rfl <;> assumption
  refine ⟨V,g.trace q,t,?_⟩
  intro j
  have a := rank_up P D (U:=f) (R:=R) (.inl rfl) j
  have b := rank_up P D (U:=f) (R:=A) (.inr rfl) j
  rw [←g.value] at a b
  apply Nat.le_antisymm
  · rcases t j with e|e
    · rw [e];exact Nat.le_max_left _ _
    · rw [e];exact Nat.le_max_right _ _
  exact Nat.max_le.mpr ⟨a,b⟩

theorem forward (four : Four z N) (p : Flight P k D R) (s : Flight P k D S)
    (r' : Flight P k D A)
    (own : Apart k R S) (alt : Apart k A S) (no : Blocked P k (R 0) (S k))
    (first : R 0≤A 0) (top : D 0=m) (zero : D k=0)
    (pay : ∀ j, j<k → P.u (S j) (S (j+1))≤P.u (A j) (A (j+1)))
    (ik : i≤k) (u : Ahead P D R S i) : Ahead P D A S i := by
  apply Classical.byContradiction
  intro v
  obtain ⟨V,g,t,val⟩ := later p r'
  have st : V 0=R 0 := by
    rcases t 0 with h|h
    · exact h
    rw [h]
    by_cases b : R 0=A 0
    · exact b.symm
    have l : R 0<A 0 := by omega
    have n := r'.valid 0 (by omega)
    have w := (after_iff (P:=P) (s:=D 0) l n).mpr (by have := ubd P l n;omega)
    have y := val 0;rw [h] at y;omega
  have atI : V i=A i := by
    have y := val i
    rcases t i with h|h
    · unfold Ahead at u v;rw [h] at y;omega
    exact h
  let W := blend V A i
  have w : Flight P k D W := g.join r' atI
  have eq (j) (b : i≤j) : W j=A j := by
    by_cases e : j=i
    · subst j;simpa [W,blend]
    simp [W,blend,show ¬j≤i by omega]
  have a : Apart k W S := by
    intro j l b c
    unfold W blend
    split
    · rcases t j with h|h
      · rw [h];exact own _ _ b c
      · rw [h];exact alt _ _ b c
    exact alt _ _ b c
  have n : Blocked P k (W 0) (S k) := by simpa [W,blend,st] using no
  have run (j) (lo : i≤j) (hi : j≤k) : Ahead P D W S j := by
    generalize hsub : k-j=b
    induction b generalizing j with
    | zero =>
      have h : j=k := by omega
      rw [h];exact ahead_bottom w s a zero
    | succ b ih =>
      have hj : j<k := by omega
      refine no_switch four w s a n hj ?_ (ih (j+1) (by omega) (by omega) (by omega))
      rw [eq j lo,eq (j+1) (by omega)];exact pay j hj
  have f := run i (by omega) ik
  unfold Ahead at f
  rw [eq i (by omega)] at f;exact v f

theorem onward (four : Four z N) (r' : Flight P k D A)
    (s : Flight P k D S) (b' : Flight P k D B)
    (alt : Apart k A S) (own : Apart k A B) (no : Blocked P k (A 0) (B k))
    (last : S k≤B k) (top : D 0=m) (zero : D k=0)
    (pay : ∀ j, j<k → P.u (S j) (S (j+1))≤P.u (A j) (A (j+1)))
    (ik : i≤k) (u : Ahead P D A S i) : Ahead P D A B i := by
  apply Classical.byContradiction
  intro v
  obtain ⟨V,g,t,val⟩ := later s b'
  have en : V k=B k := by
    rcases t k with h|h
    · rw [h]
      by_cases c : S k=B k
      · exact c
      have l : S k<B k := by omega
      have n := b'.valid k (by omega)
      have w := (before_iff (P:=P) (s:=D k) l n).mpr (by have := ubd P l n;omega)
      have y := val k;rw [h] at y;omega
    exact h
  have atI : S i=V i := by
    have y := val i
    rcases t i with h|h
    · exact h.symm
    unfold Ahead at u v;rw [h] at y;omega
  let W := blend S V i
  have w : Flight P k D W := s.join g atI
  have eq (j) (h : j≤i) : W j=S j := if_pos h
  have a : Apart k A W := by
    intro j l c b
    unfold W blend
    split
    · exact alt _ _ c b
    rcases t l with h|h
    · rw [h];exact alt _ _ c b
    · rw [h];exact own _ _ c b
  have n : Blocked P k (A 0) (W k) := by
    have h : W k=B k := by
      by_cases f : k=i
      · subst i;rw [eq k (by omega),atI,en]
      simp [W,blend,show ¬k≤i by omega,en]
    rwa [h]
  have run (j) (hj : j≤i) : ¬Ahead P D A W j := by
    induction j with
    | zero => exact lag_top r' w a top
    | succ j ih =>
      intro p
      apply ih (by omega)
      refine no_switch four r' w a n (by omega) ?_ p
      rw [eq j (by omega),eq (j+1) hj];exact pay j (by omega)
  have f := run i (by omega)
  unfold Ahead at f
  rw [eq i (by omega)] at f;exact f u

/-- Local transfer at a cut. No assumption on rows other than the two shown. -/
theorem adjacent_transfer (four : Four z N)
    (p : Flight P k D R) (s : Flight P k D S)
    (r' : Flight P k D A) (b' : Flight P k D B)
    (w : Apart k R S) (alt : Apart k A S) (e : Apart k A B)
    (u : Blocked P k (R 0) (S k)) (v : Blocked P k (A 0) (B k))
    (first : R 0≤A 0) (last : S k≤B k) (top : D 0=m) (zero : D k=0)
    (pay : ∀ j, j<k → P.u (S j) (S (j+1))≤P.u (A j) (A (j+1)))
    (ik : i≤k) (start : Ahead P D R S i) : Ahead P D A B i :=
  onward four r' s b' alt e v last top zero pay ik
    (forward four p s r' w alt u first top zero pay ik start)

#print axioms adjacent_transfer

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair

/- The abstract staircase -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D D' R S A B : Row} {P : Board z N m d}
variable {G : Grid m q r K}

/-- The k rows are listed in reverse order, so row i is tested on
    the edge with index i (coordinate k-i in the paper). -/
structure RowData (P : Board z N m d) (k : Nat) (R S : Row) : Prop where
  split : Apart k R S
  ends : Blocked P k (R 0) (S k)
  l : ∀ j, j<k → P.t (R 0) (k-j+1)≤P.u (R j) (R (j+1))
  r : ∀ j, j<k → P.u (S j) (S (j+1))<P.t (S k) (k-j)

/-- The two neighboring cut systems may differ. -/
theorem RowData.stay (four : Four z N) (data : RowData P k R S)
    (p : Flight P k D R) (s : Flight P k D S)
    (p' : Flight P k D' R) (s' : Flight P k D' S) (ik : i<k)
    (fail : P.t (S k) (k-i)≤P.t (R 0) (k-i+1)+1)
    (ok : Ahead P D' R S (i+1)) : Ahead P D R S i := by
  have pay : P.u (S i) (S (i+1))≤P.u (R i) (R (i+1)) := by
    have := data.l i ik
    have := data.r i ik
    omega
  have hyp := no_switch four (p.join_cuts p' i) (s.join_cuts s' i) data.split data.ends ik pay
  simp only [Ahead,blend,Nat.le_refl,if_true,Nat.not_succ_le_self,if_false] at hyp
  exact hyp ok

structure Neighbor (P : Board z N m d) (k : Nat) (R S A B : Row) : Prop where
  first : R 0≤A 0
  last : S k≤B k
  alt : Apart k A S
  gap : ∀ h, Index k h → P.t (S k) h≤P.t (A 0) (h+1)+1

theorem Neighbor.move (four : Four z N) (pair : Neighbor P k R S A B)
    (u : RowData P k R S) (v : RowData P k A B)
    (p : Flight P k D R) (s : Flight P k D S)
    (p' : Flight P k D A) (s' : Flight P k D B)
    (top : D 0=m) (zero : D k=0)
    (ik : i≤k) (ok : Ahead P D R S i) : Ahead P D A B i := by
  refine adjacent_transfer four p s p' s' u.split pair.alt v.split u.ends v.ends
    pair.first pair.last top zero ?_ ik ok
  intro j hj
  have := pair.gap (k-j) ⟨by omega,by omega⟩
  have := u.r j hj
  have := v.l j hj
  omega

/-- No common cut system for non-neighboring rows is required. -/
theorem adjacent_staircase {L F C : Nat → Row} (four : Four z N) (pos : 0<k)
    (u : ∀ i, i<k → RowData P k (L i) (F i))
    (v : ∀ i, i+1<k → Neighbor P k (L (i+1)) (F (i+1)) (L i) (F i))
    (l : ∀ i, i<k → Flight P k (C i) (L i) ∧ Flight P k (C i) (F i))
    (r : ∀ i, i<k → Flight P k (C (i+1)) (L i) ∧ Flight P k (C (i+1)) (F i))
    (a : ∀ i, i≤k → C i 0=m ∧ C i k=0) :
    ∃ i, i<k ∧ P.t (L i 0) (k-i+1)+2≤P.t (F i k) (k-i) := by
  apply Classical.byContradiction
  intro fail
  have run (i) (ik : i<k) : ¬Ahead P (C (i+1)) (L i) (F i) (i+1) := by
    induction i with
    | zero =>
      have p := l 0 pos
      have s := r 0 pos
      intro ok
      apply lag_top p.1 p.2 (u _ pos).split (a 0 (by omega)).1
      refine RowData.stay four (u _ pos) p.1 p.2 s.1 s.2 pos ?_ ok
      exact Nat.le_of_not_gt (fun e => fail ⟨0,pos,e⟩)
    | succ i ih =>
      have p := l (i+1) ik
      have s := r (i+1) ik
      have t := r i (by omega)
      have d := a (i+1) (by omega)
      intro ok
      apply ih (by omega)
      apply Neighbor.move four (v i ik) (u _ ik) (u i (by omega))
        p.1 p.2 t.1 t.2 d.1 d.2 (by omega)
      refine RowData.stay four (u _ ik) p.1 p.2 s.1 s.2 ik ?_ ok
      exact Nat.le_of_not_gt (fun e => fail ⟨i+1,ik,e⟩)
  have h := run (k-1) (by omega)
  have b := r (k-1) (by omega)
  rw [Nat.sub_add_cancel pos] at h b
  exact h (ahead_bottom b.1 b.2 (u (k-1) (by omega)).split (a k (by omega)).2)

#print axioms adjacent_staircase

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair

/- Two chains in separated bands -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D D' R S A B : Row} {P : Board z N m d}
variable {G : Grid m q r K}

/-- Each of the d-1 passive coordinates stays inside one open-closed
    interval. D is listed in descending order, with endpoints m-q and q. -/
structure InBands (P : Board z N m d) (q : Nat) (D R S : Row) : Prop where
  top : D 0=m-q
  bot : D (d-1)=q
  left : Rail P m d (d-1) R
  right : Rail P m (d-1) (d-1) S
  first : P.t (R 0) 1≤q
  last : m-q<P.t (S (d-1)) d
  rowL : ∀ j, j<d-1 → ∀ i, i≤d-1 →
    D (j+1)<P.t (R i) (d-j) ∧ P.t (R i) (d-j)≤D j
  rowR : ∀ j, j<d-1 → ∀ i, i≤d-1 →
    D (j+1)<P.t (S i) (d-1-j) ∧ P.t (S i) (d-1-j)≤D j

structure Setup (P : Board z N m d) (q : Nat) : Prop where
  sd : 3≤d
  four : Four z N
  up : Rise P
  many : Separate z N (m-q+1) (d-1)
  tight : Separate z N (m-q) d

def IsCup (z : Sign) (m d q : Nat) (R S : Row) :=
  ∃ u v, Walk z (R 0) u v (S (d-1)) (m-q)

namespace InBands
variable (row : InBands P q D R S)
include row
theorem aligned (b : InBands P q D A B) : InBands P q D R B :=
  ⟨row.top,row.bot,row.left,b.right,row.first,b.last,row.rowL,b.rowR⟩

theorem fly : Flight P (d-1) D R ∧ Flight P (d-1) D S := by
  constructor
  · refine ⟨row.left.valid,?_⟩
    intro j hj
    have f := row.left.ink hj ⟨by omega,by omega⟩
    have l := row.rowL j hj 0 (by omega)
    have r := row.rowL j hj (d-1) (by omega)
    exact ⟨(row.left.move j hj).1,by omega,by omega⟩
  refine ⟨row.right.valid,?_⟩
  intro j hj
  have f := row.right.ink hj ⟨by omega,by omega⟩
  have l := row.rowR j hj 0 (by omega)
  have r := row.rowR j hj (d-1) (by omega)
  exact ⟨(row.right.move j hj).1,by omega,by omega⟩

theorem ahead (sd : 3≤d) : Apart (d-1) R S := by
  intro i j p v
  apply order_rows P (row.left.valid _ p) (row.right.valid _ v)
  intro h hh
  unfold Index at hh
  by_cases u : h=1
  · subst h
    have a := row.left.start p ⟨by omega,by omega⟩ (show 1≤d-i by omega)
    have b := row.rowR (d-2) (by omega) j v
    rw [show d-2+1=d-1 by omega,show d-1-(d-2)=1 by omega,row.bot] at b
    have := row.first;omega
  by_cases u' : h=d
  · subst h
    have a := row.right.stop v ⟨by omega,by omega⟩ (show d-1-j<d by omega)
    have b := row.rowL 0 (by omega) i p
    rw [Nat.sub_zero,row.top] at b
    have := row.last;omega
  have a := row.rowL (d-h) (by omega) i p
  have b := row.rowR (d-1-h) (by omega) j v
  rw [show d-(d-h)=h by omega] at a
  rw [show d-1-h+1=d-h by omega,show d-1-(d-1-h)=h by omega] at b
  omega

theorem shorter (sd : 3≤d) : Paired P (d-2) R (fun i=>S (i+1)) := by
  obtain ⟨u,v⟩ := row.fly
  refine ⟨⟨fun i h=>u.valid i (by omega),fun i h=>u.cap.inc i (by omega),
    fun i h=>u.cap.down i (by omega)⟩,
    ⟨fun i h=>v.valid (i+1) (by omega),fun i h=>v.cap.inc (i+1) (by omega),
    fun i h=>v.cap.down (i+1) (by omega)⟩,
    fun i j a b=>row.ahead sd i (j+1) (by omega) (by omega),?_⟩
  intro i h
  exact Nat.le_trans (v.trip (i+1) (by omega)).2.2 (Nat.le_of_lt (u.trip i (by omega)).2.1)

theorem cannot_extend (f : Setup P q)
    (w : Walk z (R 0) x y (S (d-1)) (m-q+1)) : False := by
  obtain ⟨_,_,b⟩ := splice f.four (row.shorter f.sd)
  have := f.sd
  rw [show d-2+1=d-1 by omega] at b
  exact f.many w b (row.right.valid _ (by omega))

theorem data (f : Setup P q) (w : IsCup z m d q R S) : RowData P (d-1) R S := by
  refine ⟨row.ahead f.sd,?_,?_,?_⟩
  · obtain ⟨x,y,t⟩ := w
    intro u v cap
    have := f.sd
    rw [show d-1+1=d by omega] at cap
    exact f.tight t cap (row.right.valid _ (by omega))
  · intro j h
    rw [show d-1-j+1=d-j by omega]
    exact (row.left.ink h ⟨by omega,by omega⟩).1
  intro j h
  exact (row.right.ink h ⟨by omega,by omega⟩).2.1

end InBands

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair

/- Application to ordered signs -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D D' R S A B : Row} {P : Board z N m d}
variable {G : Grid m q r K}

def Ascend (P : Board z N m d) (R S A B : Row) :=
  dominates (d-1) (incoming P (R 0)) (incoming P (A 0)) ∧
  dominates (d-1) (outgoing P (S (d-1))) (outgoing P (B (d-1))) ∧
  ∀ j, Index (d-1) j → P.t (S (d-1)) j≤P.t (A 0) (j+1)+1

theorem neighbor_tags (f : Setup P q) (p : InBands P q D R S)
    (q' : InBands P q D A B) (x : IsCup z m d q R S) (y : IsCup z m d q A B)
    (a : Ascend P R S A B) : Neighbor P (d-1) R S A B := by
  have crossRows := q'.aligned p
  refine ⟨?_,?_,crossRows.ahead f.sd,a.2.2⟩
  · apply Nat.le_of_not_lt
    intro l
    have n := p.left.valid 0 (by omega)
    have ed := P.step l n
    have g := P.gc l n
    have c : P.c (A 0) (R 0)=1 := by
      by_cases u : 1<P.c (A 0) (R 0)
      · have b := a.1 (P.c (A 0) (R 0)-1) ⟨by omega,by omega⟩
        unfold incoming at b
        rw [Nat.sub_add_cancel g.1] at b
        omega
      omega
    obtain ⟨u,w,h⟩ := x
    have un := Nat.lt_of_le_of_lt h.order.2.1 (p.right.valid _ (by omega))
    have s := f.up l h.order.1 un (by have := P.gc h.order.1 un;omega)
    exact crossRows.cannot_extend f (h.front l s)
  apply Nat.le_of_not_lt
  intro l
  have n := p.right.valid (d-1) (by omega)
  have ed := P.step l n
  have g := P.gc l n
  have c : P.c (B (d-1)) (S (d-1))=d := by
    by_cases u : P.c (B (d-1)) (S (d-1))<d
    · have b := a.2.1 _ ⟨g.1,by omega⟩
      unfold outgoing at b
      omega
    omega
  obtain ⟨u,w,h⟩ := y
  have s := f.up h.order.2.2.1 l n
    (by have := P.gc h.order.2.2.1 (q'.right.valid _ (by omega));omega)
  exact crossRows.cannot_extend f (h.more l s)

/-- The tagged statement, including the two forbidden endpoint pairs.
    Only adjacent rows need to fit common bands. -/
theorem adjacent_tagged {L F C : Nat → Row} (f : Setup P q)
    (cups : ∀ i, i<d-1 → IsCup z m d q (L i) (F i))
    (a : ∀ i, i<d-1 → InBands P q (C i) (L i) (F i))
    (b : ∀ i, i<d-1 → InBands P q (C (i+1)) (L i) (F i))
    (ord : ∀ i, i+1<d-1 → Ascend P (L (i+1)) (F (i+1)) (L i) (F i)) :
    ∃ i, i<d-1 ∧ P.t (L i 0) (d-i)+2≤P.t (F i (d-1)) (d-1-i) := by
  have sd := f.sd
  let W (i) := broad (C i) m (d-1)
  have edge (i) (_ : i≤d-1) : W i 0=m ∧ W i (d-1)=0 := by
    simp [W,broad,show d-1≠0 by omega]
  have data (i) (h : i<d-1) := (a i h).data f (cups i h)
  have neigh (i) (h : i+1<d-1) := neighbor_tags f (a _ h) (b i (by omega))
    (cups _ h) (cups _ (by omega)) (ord i h)
  obtain ⟨i,u,v⟩ := adjacent_staircase (C:=W) f.four (by omega) data neigh
    (fun i h => ⟨(a i h).fly.1.weaken,(a i h).fly.2.weaken⟩)
    (fun i h => ⟨(b i h).fly.1.weaken,(b i h).fly.2.weaken⟩) edge
  rw [show d-1-i+1=d-i by omega] at v
  exact ⟨i,u,v⟩

#print axioms adjacent_tagged

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair
