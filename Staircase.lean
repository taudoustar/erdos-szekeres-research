import FixedCap
/-!
# Separate monotone scores and the staircase lemma

Lean 4.24.0. The statements crossing, choice_good, choice_mono and
ordered_staircase are for ordered signs. The assumptions and the
interpretation of an edge count in Walk are explained in 多条长杯的分界次序.md.
-/

/- Cut orders and chains -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {R S A B : Row}

def time (P : Board z N m d) (h v : Nat) := order P.u N h v

theorem before_iff (a : x<y) (n : y<N) :
    time P s x<time P s y ↔ s<P.u x y := by
  constructor
  · intro b
    by_cases h : P.u x y≤s
    · exact False.elim (Nat.lt_asymm b (less P.bu n (Nat.lt_trans a n) (.inr ⟨a,h⟩)))
    omega
  exact fun h=>less P.bu (Nat.lt_trans a n) n (.inl ⟨a,h⟩)

theorem after_iff (a : x<y) (n : y<N) :
    time P s y<time P s x ↔ P.u x y≤s := by
  constructor
  · intro b
    by_cases h : s<P.u x y
    · exact False.elim (Nat.lt_asymm b ((before_iff a n).mpr h))
    omega
  exact fun h=>less P.bu n (Nat.lt_trans a n) (.inr ⟨a,h⟩)

theorem changes (nx : x<N) (ny : y<N) (le : s≤t)
    (a : time P s x < time P s y) (b : time P t y < time P t x) :
    x<y ∧ s<P.u x y ∧ P.u x y≤t := by
  rcases Nat.lt_trichotomy x y with l|l|l
  · exact ⟨l,(before_iff l ny).mp a,(after_iff l ny).mp b⟩
  · subst y;omega
  have := (after_iff l nx).mp a
  have := (before_iff l nx).mp b
  omega

theorem ubd (P : Board z N m d) (a : x<y) (n : y<N) :
    0<P.u x y ∧ P.u x y<m := by
  have b:=P.gc a n
  have := (P.good x (by omega)).1 _ b.1 b.2
  have := (P.good y n).1 _ b.1 b.2
  have := P.step a n;omega

structure Flight (P : Board z N m d) (k : Nat) (D R : Row) : Prop where
  valid : ∀ i, i≤k → R i<N
  trip : ∀ i, i<k → R i<R (i+1) ∧ D (i+1)<P.u (R i) (R (i+1)) ∧
                                  P.u (R i) (R (i+1))≤D i

theorem Flight.cap (p : Flight P k D R) : Passage P k R := by
  refine ⟨p.valid,fun i h=>(p.trip i h).1,?_⟩
  intro i h
  exact Nat.le_trans (p.trip (i+1) h).2.2 (Nat.le_of_lt (p.trip i (by omega)).2.1)

theorem Flight.top (p : Flight P k D R) (v : i<k) :
    time P (D i) (R (i+1)) < time P (D i) (R i) :=
  (after_iff (p.trip i v).1 (p.valid _ v)).mpr (p.trip _ v).2.2

theorem Flight.bot (p : Flight P k D R) (v : i<k) :
    time P (D (i+1)) (R i) < time P (D (i+1)) (R (i+1)) :=
  (before_iff (p.trip i v).1 (p.valid _ v)).mpr (p.trip _ v).2.1

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair


/- Joining two chains at a specified step -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {R S A B : Row}

structure Parallel (P : Board z N m d) (l : Nat) (R S : Row) : Prop where
  left : Passage P l R
  right : Passage P l S
  before : ∀ i j, i≤l → j≤l → R i<S j

theorem pasted_step (b : Parallel P l R S) (il : i≤l) (j : Nat) (u : j<l+1) :
    paste R S i j<paste R S i (j+1) := by
  unfold paste;rw [Nat.add_sub_cancel]
  by_cases t : j<i
  · rw [if_pos (by omega),if_pos (by omega)];exact b.left.inc j (by omega)
  by_cases t' : j=i
  · rw [if_pos (by omega),if_neg (by omega)];exact b.before _ _ (by omega) (by omega)
  rw [if_neg (by omega),if_neg (by omega)]
  have := b.right.inc (j-1) (by omega)
  rwa [show j-1+1=j by omega] at this

theorem pasted_turn (b : Parallel P l R S) (il : i≤l) (a : LeftOK z R S i) (v : RightOK z R S l i)
    (j : Nat) (u : j+1<l+1) :
    flip z (paste R S i j) (paste R S i (j+1)) (paste R S i (j+2))=true := by
  unfold paste
  by_cases t : j+2≤i
  · rw [if_pos (by omega),if_pos (by omega),if_pos t]
    exact b.left.turn (i:=j) (by omega)
  rw [if_neg t,show j+2-1=j+1 by omega]
  by_cases s : j+1=i
  · subst i;rw [if_pos (by omega),if_pos (by omega)]
    have := a (by omega);rwa [Nat.add_sub_cancel] at this
  rw [if_neg (by omega : ¬j+1≤i),Nat.add_sub_cancel]
  by_cases e : j=i
  · subst i;rw [if_pos (by omega)];exact v (by omega)
  rw [if_neg (by omega)]
  have := b.right.turn (i:=j-1) (by omega)
  rwa [show j-1+2=j+1 by omega,show j-1+1=j by omega] at this


theorem linked (b : Parallel P l R S) (il : i≤l) (a : LeftOK z R S i) (v : RightOK z R S l i) :
    ∃ h t, Walk (flip z) (R 0) h t (S l) (l+1) := by
  obtain ⟨u,h⟩ := walk_seq (paste R S i) (by omega : 1≤l+1) (pasted_step b il) (pasted_turn b il a v)
  rw [show paste R S i 0=R 0 from if_pos (by omega),
      show paste R S i (l+1)=S l from if_neg (by omega)] at h
  exact ⟨_,_,h⟩

theorem cap_of_u (P : Board z N m d) (a : x<y) (b : y<w) (n : w<N)
    (v : P.u y w≤P.u x y) : flip z x y w=true := by
  cases e : z x y w
  · simp [flip,e]
  have := P.grow a b n e;omega

theorem one_bridge (four : Four z N) (p : Flight P k D R) (s : Flight P k D S)
    (a : ∀ i j, i≤k → j≤k → R i<S j) (ik : i<k)
    (lo : time P (D i) (S i) < time P (D i) (R i))
    (hi : time P (D (i+1)) (R (i+1)) < time P (D (i+1)) (S (i+1)))
    (bound : P.u (S i) (S (i+1))≤P.u (R i) (R (i+1))) :
    ∃ h t, Walk (flip z) (R 0) h t (S k) (k+1) := by
  have par : Parallel P k R S := ⟨p.cap,s.cap,a⟩
  have il := Nat.le_of_lt ik
  have f := (after_iff (a i i il il) (s.valid i il)).mp lo
  have g := (before_iff (a _ _ ik ik) (s.valid _ ik)).mp hi
  cases e : z (R i) (S i) (S (i+1))
  · apply linked par il _ (fun _=>by simp [flip,e])
    intro ip
    apply cap_of_u P _ (a _ _ il il) (s.valid _ il)
    · have tr := p.trip (i-1) (by omega)
      rw [show i-1+1=i by omega] at tr
      omega
    have := p.cap.inc (i-1) (by omega)
    rwa [show i-1+1=i by omega] at this
  apply linked (i:=i+1) par ik
  · intro _
    rw [Nat.add_sub_cancel]
    cases h : z (R i) (R (i+1)) (S (i+1))
    · simp [flip,h]
    have := cross four (p.cap.inc i ik) (a _ _ ik il) (s.cap.inc i ik) (s.valid _ ik) h e P
    omega
  intro l
  apply cap_of_u P (a _ _ ik ik) (s.cap.inc _ l) (s.valid _ l)
  exact Nat.le_trans (s.trip _ l).2.2 (Nat.le_of_lt g)

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair


/- Maxima in successive orders -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {R S A B : Row}

def rankBound (P : Board z N m d) (D : Row) (U : Row → Prop) (i : Nat) :=
  mx (fun t=>∃ R, U R ∧ time P (D i) (R i)=t) N

theorem time_le (P : Board z N m d) (s x : Nat) : time P s x ≤ N := by
  unfold time order
  suffices h : sumN N (fun _=>1)≤N from Nat.le_trans (by apply sumLe;intro i _;unfold bit;split <;> omega) h
  rw [sumConst];omega

variable {U V : Row → Prop}

theorem rank_up (P : Board z N m d) (D : Row) (a : U R) (i : Nat) :
    time P (D i) (R i)≤rankBound P D U i :=
  le_mx (time_le P _ _) ⟨R,a,rfl⟩

theorem rank_mono (P : Board z N m d) (D : Row) (f : ∀ R, U R → V R) (i : Nat) :
    rankBound P D U i≤rankBound P D V i := by
  by_cases a : 0<rankBound P D U i
  · unfold rankBound at a
    obtain ⟨R,e,u⟩ := mx_get a
    exact Nat.le_trans (Nat.le_of_eq u.symm) (rank_up P D (f _ e) i)
  omega

structure Maxima (P : Board z N m d) (D : Row) (U : Row → Prop) (R : Row) : Prop where
  atRow : ∀ i, ∃ A, U A ∧ R i=A i
  value : ∀ i, time P (D i) (R i)=rankBound P D U i

theorem maxima (P : Board z N m d) (D : Row) (ex : ∃ R, U R) :
    ∃ R, Maxima P D U R := by
  have pick (i : Nat) : ∃ A, U A ∧ time P (D i) (A i)=rankBound P D U i := by
    by_cases v : 0<rankBound P D U i
    · unfold rankBound at *
      exact mx_get v
    obtain ⟨A,u⟩:=ex
    exact ⟨A,u,by have := rank_up P D u i;omega⟩
  exact ⟨fun i=>Classical.choose (pick i) i,
     fun i=>⟨_,(Classical.choose_spec (pick i)).1,rfl⟩,fun i=>(Classical.choose_spec (pick i)).2⟩

theorem Maxima.trace (t : Maxima P D U R) (f : ∀ A, U A → Flight P k D A) :
    Flight P k D R := by
  have ok (i : Nat) (h : i≤k) : R i<N := by
    obtain ⟨A,u,e⟩ := t.atRow i
    rw [e];exact (f _ u).valid _ h
  refine ⟨ok,?_⟩
  intro i h
  obtain ⟨A,u,e⟩:=t.atRow i
  obtain ⟨B,v,g⟩:=t.atRow (i+1)
  have p := (f _ u).trip _ h
  apply changes (ok _ (by omega)) (ok _ h) (by omega)
  · rw [t.value (i+1),e]
    exact Nat.lt_of_lt_of_le ((f A u).bot h) (rank_up P D u (i+1))
  rw [t.value i,g]
  exact Nat.lt_of_lt_of_le ((f B v).top h) (rank_up P D v i)

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair


/- Sources and destinations in separated intervals -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {R S A B : Row}

def dominates (k : Nat) (X Y : Row) := ∀ h, Index k h → X h≤Y h
def incoming (P : Board z N m d) (x : Nat) : Row := fun h=>P.t x (h+1)
def outgoing (P : Board z N m d) (y : Nat) : Row := P.t y

structure West (G : Grid m q r K) (P : Board z N m d) (J X R : Row) : Prop where
  source : Source G P J (R 0)
  rail : Rail P m d (d-1) R
  face : ∀ i, i≤d-1 → ∀ j, Index (d-1) j → G.plain (J j) (P.t (R i) (j+1))
  high : dominates (d-1) X (incoming P (R 0))

structure East (G : Grid m q r K) (P : Board z N m d) (J Y S : Row) : Prop where
  sink : Sink G P J (S (d-1))
  rail : Rail P m (d-1) (d-1) S
  face : ∀ i, i≤d-1 → ∀ j, Index (d-1) j → G.plain (J j) (P.t (S i) j)
  low : dominates (d-1) (outgoing P (S (d-1))) Y

theorem west (src : Source G P J x) :
    ∃ R, West G P J (incoming P x) R ∧ R 0=x := by
  obtain ⟨R,e,v,f⟩:=src.full
  rw [show d-1+1=d by have := P.wide; omega] at v
  subst x
  refine ⟨R,⟨src,v,?_,fun h _=>Nat.le_refl _⟩,rfl⟩
  intro i p j b
  exact f _ p (j+1) ⟨by omega,by have := b.2;have := P.wide;omega⟩ _ (rest_after src.parts b)

theorem east (snk : Sink G P J y) :
    ∃ S, East G P J (outgoing P y) S ∧ S (d-1)=y := by
  obtain ⟨S,e,v,f⟩:=snk.full
  subst y
  refine ⟨S,⟨snk,v,?_,fun h _=>Nat.le_refl _⟩,rfl⟩
  intro i p j b
  exact f _ p j ⟨b.1,by have := b.2;omega⟩ _ (rest_before snk.parts b)

theorem common (law : Law G P) (inc : strict (d-1) J) (a : West G P J X R) (b : East G P J Y S) :
    Twins G P J R S :=
  ⟨law.sd,inc,a.rail,b.rail,a.source.front,b.sink.back,a.face,b.face⟩

def cuts (G : Grid m q r K) (d : Nat) (J : Row) : Row := fun i=>
  if i=0 then m-q else if i=d-1 then q else G.s (J (d-1-i))

theorem within (a : strict (d-1) J) (b : i<d-1) (u : G.plain (J (d-1-i)) x) :
    cuts G d J (i+1)<x ∧ x≤cuts G d J i := by
  have z' := G.bounds u
  have p := G.pos
  unfold cuts
  rw [if_neg (by omega : ¬i+1=0),if_neg (by omega : ¬i=d-1)]
  constructor
  · split
    · omega
    have l : J (d-1-(i+1))<J (d-1-i) := a _ _ (by omega) (by omega) (by omega)
    have := G.before l u.1.2
    have := u.2;omega
  split
  · omega
  exact Nat.le_of_lt u.2.2

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair


/- Edge ranks in the required bands -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {R S A B : Row}

theorem West.front (a : West G P J X R) (inc : strict (d-1) J) (e : i≤d-1) (l : h<d-1) :
    cuts G d J (h+1)<P.t (R i) (d-h) ∧ P.t (R i) (d-h)≤cuts G d J h := by
  have w := a.face i e (d-1-h) ⟨by omega,by omega⟩
  rw [show d-1-h+1=d-h by omega] at w
  exact within inc l w

theorem East.back (a : East G P J Y S) (inc : strict (d-1) J) (e : i≤d-1) (l : h<d-1) :
    cuts G d J (h+1)<P.t (S i) (d-1-h) ∧ P.t (S i) (d-1-h)≤cuts G d J h :=
  within inc l (a.face i e _ ⟨by omega,by omega⟩)

theorem West.fly (a : West G P J X R) (inc : strict (d-1) J) :
    Flight P (d-1) (cuts G d J) R := by
  refine ⟨a.rail.valid,?_⟩
  intro i l
  have t := a.rail.ink l ⟨by omega,by omega⟩
  have f := a.front inc (i:=0) (by omega) l
  have g := a.front inc (i:=d-1) (by omega) l
  exact ⟨(a.rail.move i l).1,by omega,by omega⟩

theorem East.fly (a : East G P J Y S) (inc : strict (d-1) J) :
    Flight P (d-1) (cuts G d J) S := by
  refine ⟨a.rail.valid,?_⟩
  intro i l
  have t := a.rail.ink l ⟨by omega,by omega⟩
  have f := a.back inc (i:=0) (by omega) l
  have g := a.back inc (i:=d-1) (by omega) l
  exact ⟨(a.rail.move i l).1,by omega,by omega⟩

theorem West.floor (a : West G P J X R) (inc : strict (d-1) J)
    (u : i≤d-1) (hj : j<d-1) : P.t (R i) (d-1-j)≤cuts G d J (j+1) := by
  by_cases l : j+1<d-1
  · have h := a.front inc u l
    rw [show d-(j+1)=d-1-j by omega] at h
    exact h.2
  have f := a.rail.start u (j:=1) ⟨by omega,by omega⟩ (by omega)
  have := a.source.front
  unfold cuts
  rw [if_neg (by omega : ¬j+1=0),if_pos (by omega),show d-1-j=1 by omega,f]
  exact this

theorem East.ceiling (a : East G P J X R) (inc : strict (d-1) J)
    (u : i≤d-1) (hj : j<d-1) : cuts G d J j<P.t (R i) (d-j) := by
  by_cases l : 0<j
  · have h := a.back inc u (h:=j-1) (by omega)
    rw [show j-1+1=j by omega,show d-1-(j-1)=d-j by omega] at h
    exact h.1
  have f := a.rail.stop u (j:=d) ⟨by omega,by omega⟩ (by omega)
  have := a.sink.back
  unfold cuts
  rw [if_pos (by omega),show d-j=d by omega,f]
  exact this

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair


/- Directional bounds at each step -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {R S A B : Row}

abbrev leftMax (G : Grid m q r K) (P : Board z N m d) (J X R : Row) :=
  Maxima P (cuts G d J) (West G P J X) R
abbrev rightMax (G : Grid m q r K) (P : Board z N m d) (J Y S : Row) :=
  Maxima P (cuts G d J) (East G P J Y) S

theorem leftMax.flight (v : leftMax G P J X R) (inc : strict (d-1) J) :
    Flight P (d-1) (cuts G d J) R := v.trace fun _ t=>t.fly inc

theorem rightMax.flight (v : rightMax G P J Y S) (inc : strict (d-1) J) :
    Flight P (d-1) (cuts G d J) S := v.trace fun _ t=>t.fly inc

theorem leftMax.bound (v : leftMax G P J X R) (inc : strict (d-1) J) (hj : j<d-1) :
    X (d-1-j) ≤ P.u (R j) (R (j+1)) := by
  have fl := v.flight inc
  have n := fl.valid (j+1) hj
  obtain ⟨u,g,_⟩:=fl.trip j hj
  have bd := P.gc u n
  have a := P.step u n
  obtain ⟨A,f,e⟩:=v.atRow j
  have b:=f.high (d-1-j) ⟨by omega,by omega⟩
  unfold incoming at b
  rw [show d-1-j+1=d-j by omega,←f.rail.start (i:=j) (by omega)
        (j:=d-j) ⟨by omega,by omega⟩ (by omega),←e] at b
  by_cases h : d-j≤P.c (R j) (R (j+1))
  · exact Nat.le_trans b (Nat.le_trans (mono P (fl.valid j (by omega)) (by omega) h bd.2) a.1)
  obtain ⟨B,t,w⟩:=v.atRow (j+1)
  have lo := t.floor inc (i:=j+1) hj hj
  rw [←w] at lo
  have := mono P (j:=d-1-j) n bd.1 (by omega) (by omega)
  omega

theorem rightMax.bound (v : rightMax G P J Y S) (inc : strict (d-1) J) (hj : j<d-1) :
    P.u (S j) (S (j+1)) < Y (d-1-j) := by
  have fl := v.flight inc
  have n := fl.valid (j+1) hj
  obtain ⟨u,_,g⟩:=fl.trip j hj
  have bd := P.gc u n
  have a := P.step u n
  obtain ⟨A,f,e⟩:=v.atRow (j+1)
  have b:=f.low (d-1-j) ⟨by omega,by omega⟩
  unfold outgoing at b
  rw [←f.rail.stop (i:=j+1) hj (j:=d-1-j) ⟨by omega,by omega⟩ (by omega),←e] at b
  by_cases h : P.c (S j) (S (j+1))≤d-1-j
  · exact Nat.lt_of_lt_of_le a.2 (Nat.le_trans (mono P n bd.1 h (by omega)) b)
  obtain ⟨B,t,w⟩:=v.atRow j
  have hi := t.ceiling inc (i:=j) (by omega) hj
  rw [←w] at hi
  have := mono P (i:=d-j) (fl.valid j (by omega)) (by omega) (by omega) bd.2
  omega

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair


/- Keeping the two given endpoints -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {R S A B : Row}

structure Match (G : Grid m q r K) (P : Board z N m d) (J : Row) (x y : Nat) : Prop where
  law : Law G P
  slots : strict (d-1) J
  fromL : Source G P J x
  toF : Sink G P J y
  chain : ∃ u v, Walk z x u v y (m-q)

namespace Match
variable (pair : Match G P J x y)
include pair

theorem start (v : West G P J (incoming P x) A) : x≤A 0 := by
  apply Nat.le_of_not_lt
  intro l
  have n:=pair.fromL.lt
  have ed:=P.step l n
  have g:=P.gc l n
  have f : P.c (A 0) x=1 := by
    by_cases e : 1<P.c (A 0) x
    · have b:=v.high (P.c (A 0) x-1) ⟨by omega,by omega⟩
      unfold incoming at b
      rw [Nat.sub_add_cancel g.1] at b
      omega
    omega
  obtain ⟨u,w,p⟩ := pair.chain
  have un := Nat.lt_of_le_of_lt p.order.2.1 pair.toF.lt
  have s := pair.law.up l p.order.1 un (by have := P.gc p.order.1 un;omega)
  exact pair.law.no_more v.source pair.toF pair.slots (p.front l s)

theorem finish (v : East G P J (outgoing P y) B) : B (d-1)≤y := by
  apply Nat.le_of_not_lt
  intro l
  have n:=v.sink.lt
  have ed:=P.step l n
  have g:=P.gc l n
  have f : P.c y (B (d-1))=d := by
    by_cases e : P.c y (B (d-1))<d
    · have b:=v.low _ ⟨g.1,by omega⟩
      unfold outgoing at b
      omega
    omega
  obtain ⟨u,w,p⟩ := pair.chain
  have s := pair.law.up p.order.2.2.1 l n (by have := P.gc p.order.2.2.1 pair.toF.lt;omega)
  exact pair.law.no_more pair.fromL v.sink pair.slots (p.more l s)

theorem first (v : leftMax G P J (incoming P x) R) : R 0=x := by
  obtain ⟨A,a,e⟩:=v.atRow 0
  have le:=pair.start a
  rw [e]
  rcases Nat.eq_or_lt_of_le le with w|w
  · exact w.symm
  obtain ⟨B,b,f⟩:=west pair.fromL
  have v':=rank_up P (cuts G d J) b 0
  rw [←v.value,f,e] at v'
  have n := a.source.lt
  have sd:=pair.law.sd
  have h := G.bounds (a.face 0 (by omega) (d-1) ⟨by omega,by omega⟩)
  rw [show d-1+1=d by omega] at h
  have u := P.step w n
  have q' := P.gc w n
  have u' := mono P n q'.1 q'.2 (Nat.le_refl _)
  apply False.elim (Nat.not_lt_of_ge v' ((after_iff w n).mpr ?_))
  unfold cuts;rw [if_pos rfl];omega

theorem last (v : rightMax G P J (outgoing P y) S) : S (d-1)=y := by
  obtain ⟨A,a,e⟩:=v.atRow (d-1)
  have le:=pair.finish a
  rw [e]
  rcases Nat.eq_or_lt_of_le le with w|w
  · exact w
  obtain ⟨B,b,f⟩:=east pair.toF
  have v':=rank_up P (cuts G d J) b (d-1)
  rw [←v.value,f,e] at v'
  have n := pair.toF.lt
  have sd:=pair.law.sd
  have h := G.bounds (a.face (d-1) (by omega) 1 ⟨by omega,by omega⟩)
  have u := P.step w n
  have q' := P.gc w n
  have u' := mono P a.sink.lt (i:=1) (by omega) q'.1 q'.2
  apply False.elim (Nat.not_lt_of_ge v' ((before_iff w n).mpr ?_))
  unfold cuts;rw [if_neg (by omega),if_pos rfl];omega

end Match

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair


/- Separate monotone scores -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {R S A B : Row}

def startScore (G : Grid m q r K) (P : Board z N m d) (J X : Row) (h : Nat) :=
  if h=0 then 0 else if h=d-1 then 1 else rankBound P (cuts G d J) (West G P J X) (d-1-h)

def finishScore (G : Grid m q r K) (P : Board z N m d) (J Y : Row) (h : Nat) :=
  if h=0 then 1 else if h=d-1 then 0 else rankBound P (cuts G d J) (East G P J Y) (d-1-h)

theorem start_decreases (G : Grid m q r K) (P : Board z N m d) (J : Row)
    (p : dominates (d-1) X T) (h : Nat) :
    startScore G P J T h≤startScore G P J X h := by
  unfold startScore
  split;· omega
  split;· omega
  apply rank_mono
  intro R a
  exact ⟨a.source,a.rail,a.face,fun i u=>Nat.le_trans (p i u) (a.high i u)⟩

theorem finish_increases (G : Grid m q r K) (P : Board z N m d) (J : Row)
    (p : dominates (d-1) Y T) (h : Nat) :
    finishScore G P J Y h≤finishScore G P J T h := by
  unfold finishScore
  split;· omega
  split;· omega
  apply rank_mono
  intro S a
  exact ⟨a.sink,a.rail,a.face,fun i u=>Nat.le_trans (a.low i u) (p i u)⟩

def active (G : Grid m q r K) (P : Board z N m d) (J : Row) (x y h : Nat) :=
  startScore G P J (incoming P x) h < finishScore G P J (outgoing P y) h

theorem active_mono (G : Grid m q r K) (J : Row)
    (p : dominates (d-1) (incoming P x) (incoming P u))
    (q' : dominates (d-1) (outgoing P y) (outgoing P v)) (a : active G P J x y h) :
    active G P J u v h :=
  Nat.lt_of_le_of_lt (start_decreases G P J p h) (Nat.lt_of_lt_of_le a (finish_increases G P J q' h))

theorem active_zero (G : Grid m q r K) (P : Board z N m d) (J : Row) (x y : Nat) :
    active G P J x y 0 := by simp [active,startScore,finishScore]

theorem active_end (G : Grid m q r K) (P : Board z N m d) (J : Row) (x y : Nat) :
    ¬active G P J x y (d-1) := by
  have := P.wide
  simp [active,startScore,finishScore,show d-1≠0 by omega]

def broad (D : Row) (m k : Nat) : Row := fun i=>if i=0 then m else if i=k then 0 else D i

theorem Flight.weaken (a : Flight P k D R) : Flight P k (broad D m k) R := by
  refine ⟨a.valid,?_⟩
  intro i e
  have b := a.trip _ e
  have t := ubd P b.1 (a.valid _ e)
  unfold broad
  rw [if_neg (show ¬i+1=0 by omega),if_neg (show ¬i=k by omega)]
  refine ⟨b.1,?_,?_⟩ <;> split <;> omega

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair


/- A single change of sign -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {R S A B : Row}

namespace Match
variable (pair : Match G P J x y)
include pair

theorem separated (a : leftMax G P J (incoming P x) R) (b : rightMax G P J (outgoing P y) S) :
    ∀ i h, i≤d-1 → h≤d-1 → R i<S h := by
  intro i h u v
  obtain ⟨A,w,e⟩ := a.atRow i
  obtain ⟨B,f,g⟩ := b.atRow h
  rw [e,g]
  exact (common pair.law pair.slots w f).ahead u v

theorem eval (a : leftMax G P J (incoming P x) R) (b : rightMax G P J (outgoing P y) S)
    (ih : i≤d-1) :
    active G P J x y (d-1-i) ↔
        time P (broad (cuts G d J) m (d-1) i) (R i)<time P (broad (cuts G d J) m (d-1) i) (S i) := by
  have sz:=pair.law.sd
  have e:=pair.separated a b i i ih ih
  have n:=(b.flight pair.slots).valid i ih
  rw [before_iff e n]
  have v:=ubd P e n
  by_cases o : i=0
  · subst i
    rw [Nat.sub_zero]
    have t := active_end G P J x y
    unfold broad
    rw [if_pos rfl];exact iff_of_false t (by omega)
  by_cases p : i=d-1
  · rw [show d-1-i=0 by omega]
    have t := active_zero G P J x y
    unfold broad
    rw [if_neg o,if_pos p];exact iff_of_true t v.1
  unfold active startScore finishScore broad
  have k : d-1-i≠0 := by omega
  have l : d-1-i≠d-1 := by omega
  rw [if_neg k,if_neg k,if_neg l,if_neg l,show d-1-(d-1-i)=i by omega,
    ←a.value i,←b.value i,if_neg o,if_neg p]
  exact before_iff e n

theorem change (hj : j<d-1) (lo : active G P J x y (d-1-(j+1)))
    (hi : ¬active G P J x y (d-1-j)) :
    P.t x (d-j)+2≤P.t y (d-1-j) := by
  obtain ⟨A,f,_⟩:=west pair.fromL
  obtain ⟨B,g,_⟩:=east pair.toF
  obtain ⟨R,a⟩:=maxima P (cuts G d J) ⟨_,f⟩
  obtain ⟨S,b⟩:=maxima P (cuts G d J) ⟨_,g⟩
  have head := pair.eval a b (i:=j) (by omega)
  have tail := pair.eval a b (i:=j+1) hj
  have v := pair.separated a b
  have l := leftMax.flight a pair.slots
  have w := rightMax.flight b pair.slots
  have e := v j j (by omega) (by omega)
  have n := w.valid j (by omega)
  rw [before_iff e n] at head
  apply Nat.le_of_not_lt
  intro small
  have first := (after_iff e n).mpr (Nat.le_of_not_lt (fun h=>hi (head.mpr h)))
  have limit : P.u (S j) (S (j+1))≤P.u (R j) (R (j+1)) := by
    have h := leftMax.bound a pair.slots hj
    have t := rightMax.bound b pair.slots hj
    unfold incoming at h
    unfold outgoing at t
    rw [show d-1-j+1=d-j by omega] at h
    omega
  obtain ⟨u,t,p⟩:=one_bridge pair.law.four l.weaken w.weaken v hj first (tail.mp lo) limit
  rw [pair.first a,pair.last b,show d-1+1=d by omega] at p
  obtain ⟨c,l',z'⟩:=pair.chain
  exact pair.law.tight z' p pair.toF.lt

end Match

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair


/- A monotone choice of coordinate -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {R S A B : Row}

theorem crossing (pair : Match G P J x y) (a : Index (d-1) h)
    (prev : active G P J x y (h-1)) (next : ¬active G P J x y h) :
    P.t x (h+1)+2≤P.t y h := by
  unfold Index at a
  have := pair.law.sd
  have z' := pair.change (j:=d-1-h) (by omega)
  rw [show d-1-(d-1-h+1)=h-1 by omega,show d-1-(d-1-h)=h by omega,
    show d-(d-1-h)=h+1 by omega] at z'
  exact z' prev next

def choice (G : Grid m q r K) (P : Board z N m d) (J : Row) (x y : Nat) :=
  mx (active G P J x y) (d-1)+1

theorem choice_data (G : Grid m q r K) (P : Board z N m d) (J : Row) (x y : Nat) :
    Index (d-1) (choice G P J x y) ∧ active G P J x y (choice G P J x y-1) ∧
                                    ¬active G P J x y (choice G P J x y) := by
  let n := mx (active G P J x y) (d-1)
  have good : active G P J x y n := by
    by_cases pos : 0<n
    · exact mx_get pos
    rw [show n=0 by omega];exact active_zero _ _ _ _ _
  have b : n≤d-1 := mx_le _ _
  have l : n<d-1 := by
    rcases Nat.eq_or_lt_of_le b with e|e
    · rw [e] at good;exact False.elim (active_end _ _ _ _ _ good)
    exact e
  change Index (d-1) (n+1) ∧ active G P J x y (n+1-1) ∧ ¬active G P J x y (n+1)
  refine ⟨⟨by omega,l⟩,good,?_⟩
  exact fun e=>Nat.lt_irrefl n (show n+1≤n from le_mx l e)

theorem choice_mono (G : Grid m q r K) (J : Row)
    (p : dominates (d-1) (incoming P x) (incoming P u))
    (q' : dominates (d-1) (outgoing P y) (outgoing P v)) :
    choice G P J x y≤choice G P J u v := by
  have h := (choice_data G P J x y).2.1
  unfold choice at h
  rw [Nat.add_sub_cancel] at h
  exact Nat.succ_le_succ (le_mx (mx_le _ _) (active_mono G J p q' h))

theorem choice_good (pair : Match G P J x y) :
    P.t x (choice G P J x y+1)+2≤P.t y (choice G P J x y) := by
  obtain ⟨a,b,c⟩:=choice_data G P J x y
  exact crossing pair a b c

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair


/- The staircase lemma -/
namespace PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair
noncomputable section
open Classical
variable {z : Sign} {N m d q r K H i j h k a b c x y w u v s t l n p e : Nat}
variable {X Y Z T J D : Row} {P : Board z N m d}
variable {G : Grid m q r K}
variable {R S A B : Row}

theorem staircase (G : Grid m q r K) (P : Board z N m d) (J X Y : Row)
    (cups : ∀ h, Index (d-1) h → Match G P J (X h) (Y h))
    (pass : ∀ h, 1≤h → h<d-1 →
      startScore G P J (incoming P (X (h+1))) h ≤ startScore G P J (incoming P (X h)) h ∧
      finishScore G P J (outgoing P (Y h)) h ≤ finishScore G P J (outgoing P (Y (h+1))) h) :
    ∃ h, Index (d-1) h ∧ P.t (X h) (h+1)+2≤P.t (Y h) h := by
  apply Classical.byContradiction
  intro no
  have run (h : Nat) (ph : 1≤h) (b : h≤d-1) : active G P J (X h) (Y h) h := by
    have prev : active G P J (X h) (Y h) (h-1) := by
      induction h with
      | zero => omega
      | succ h ih =>
        rw [Nat.add_sub_cancel]
        by_cases z' : h=0
        · subst h;exact active_zero _ _ _ _ _
        have v : 1≤h := by omega
        have p := ih v (by omega)
        have mid : active G P J (X h) (Y h) h := by
          apply Classical.byContradiction
          intro f
          have e : Index (d-1) h := ⟨v,by omega⟩
          exact no ⟨h,e,crossing (cups _ e) e p f⟩
        obtain ⟨a,c⟩:=pass h v b
        exact Nat.lt_of_le_of_lt a (Nat.lt_of_lt_of_le mid c)
    apply Classical.byContradiction
    intro f
    exact no ⟨h,⟨ph,b⟩,crossing (cups h ⟨ph,b⟩) ⟨ph,b⟩ prev f⟩
  exact active_end G P J _ _ (run (d-1) (by have := P.wide;omega) (by omega))

theorem ordered_staircase (G : Grid m q r K) (P : Board z N m d) (J X Y : Row)
    (cups : ∀ h, Index (d-1) h → Match G P J (X h) (Y h))
    (lo : ∀ h, 1≤h → h<d-1 → dominates (d-1) (incoming P (X h)) (incoming P (X (h+1))))
    (hi : ∀ h, 1≤h → h<d-1 → dominates (d-1) (outgoing P (Y h)) (outgoing P (Y (h+1)))) :
    ∃ h, Index (d-1) h ∧ P.t (X h) (h+1)+2≤P.t (Y h) h :=
  staircase G P J X Y cups fun h a b=>
    ⟨start_decreases G P J (lo h a b) h,finish_increases G P J (hi h a b) h⟩

end
end PrefixETV.Terminal.Turn.Chord.Many.Blocks.Stair

