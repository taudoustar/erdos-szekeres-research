import LongLacing
/-!
# Sharpness by actual integer point sets

Lean 4.24.0, Std only. See 加长配链的精确条数.md.
Weave.Long.Sharp.exact_count proves both directions for all parameters.
The predicates General and detTest use the strict determinant of (i, h i).
-/

/- Ordering the chosen grid points -/
namespace Weave.Long.Sharp
noncomputable section
open Classical
open Nearby (Tag Valid Panel)
open Nearby.Panel.Sharp (base level marked rank body)
variable {n m a d r u v x y i j s t k p q w : Nat} {b : Bool} {z : Triples}

def T (m : Nat) := m*(m-1)/2
def bias (n m a : Nat) := if n=T m+m then 0 else Panel.cost a
theorem init (n m a : Nat) :
    base (bias n m a) a = if n=T m+m then 0 else 1 := by
  have := Panel.cost_eq a
  unfold bias base
  split <;> split <;> omega

def prior (d a : Nat) (p q : Tag) :=
  p.1+p.2<q.1+q.2 ∨
    (p.1+p.2=q.1+q.2 ∧ (rank d a p.1<rank d a q.1 ∨
      (rank d a p.1=rank d a q.1 ∧ q.1≤p.1)))

structure Table (n m a : Nat) where
  tag : Nat → Tag
  bound : n≤T m+m
  valid : ∀ i, i<n → Valid m (tag i)
  short : ∀ i, i<n → (tag i).1=0 → (tag i).2<n-T m
  ne : ∀ i j, i<j → j<n → tag i ≠ tag j
  rows : ∀ i j, i<j → j<n → prior (bias n m a) a (tag i) (tag j)

theorem table (a : Nat) (size : n≤T m+m) : Nonempty (Table n m a) := by
  let C := (List.range (n-T m)).map (fun s => (0,s))
  have cmem : ∀ p∈C, p.1=0 ∧ p.2<n-T m := by
    intro p hp
    obtain ⟨s,h,rfl⟩ := List.mem_map.mp hp
    exact ⟨rfl,List.mem_range.mp h⟩
  have nd : C.Nodup := nodupImage List.nodup_range (fun _ _ _ _ e => congrArg Prod.snd e)
  let L := (body m ++ C).take n
  have h : L.Nodup := by
    apply List.Nodup.sublist (List.take_sublist _ _)
    refine List.nodup_append.mpr ⟨Nearby.Panel.Sharp.body_nd _,nd,?_⟩
    intro p hp q hq e
    have := (Nearby.Panel.Sharp.body_cells hp).2
    exact this ((congrArg Prod.fst e).trans (cmem _ hq).1)
  let ord := fun x y => decide (prior (bias n m a) a x y)
  let G := L.mergeSort ord
  have perm : G.Perm L := List.mergeSort_perm _ _
  have len : G.length=n := by
    rw [perm.length_eq]
    unfold L C
    rw [List.length_take,List.length_append,List.length_map,List.length_range,
      Nearby.Panel.Sharp.body_length]
    unfold T;omega
  have good : G.Pairwise (fun p q => ord p q=true) := by
    apply List.sorted_mergeSort
    · intro p q u;unfold ord;simp only [decide_eq_true_eq,prior];omega
    · intro p q;unfold ord;simp only [Bool.or_eq_true,decide_eq_true_eq,prior];omega
  let tag := fun i => if l : i<G.length then G[i] else (0,0)
  have per : ∀ i (hi : i<G.length), tag i=G[i] := by
    intro i hi;unfold tag;rw [dif_pos hi]
  have elem : ∀ i, i<n → Valid m (tag i) ∧ ((tag i).1=0 → (tag i).2<n-T m) := by
    intro i hi
    rw [per i (by omega)]
    have e := perm.mem_iff.mp (List.getElem_mem (l:=G) (n:=i) (by omega))
    rcases List.mem_append.mp ((List.take_sublist _ _).subset e) with h|h
    · have r := Nearby.Panel.Sharp.body_cells h
      exact ⟨r.1,fun x => False.elim (r.2 x)⟩
    · have := cmem _ h
      unfold Valid;omega
  refine ⟨⟨tag,size,fun i hi => (elem i hi).1, fun i hi => (elem i hi).2,?_,?_⟩⟩
  · intro i j h' jn
    rw [per i (by omega),per j (by omega)]
    have q : G.Pairwise (·≠·) := perm.nodup_iff.mpr h
    exact List.pairwise_iff_getElem.mp q i j (by omega) (by omega) h'
  · intro i j h' jn
    rw [per i (by omega),per j (by omega)]
    exact of_decide_eq_true (List.pairwise_iff_getElem.mp good i j (by omega) (by omega) h')

end
end Weave.Long.Sharp

/- The determinant for integer heights -/
namespace Weave.Long.Sharp
noncomputable section
open Classical
open Nearby (Tag Valid Panel)
open Nearby.Panel.Sharp (base level marked rank body)
variable {n m a d r u v x y i j s t k p q w : Nat} {b : Bool} {z : Triples}

/-- Vertices are the actual integer points (i, h i). -/
def ordinate (h : Nat → Nat) (i j k : Nat) := h i*(k-j)+h k*(j-i)
def detTest (h : Nat → Nat) : Triples :=
  fun i j k => decide (h j*(k-i)<ordinate h i j k)
def General (n : Nat) (h : Nat → Nat) : Prop :=
  ∀ i j k, i<j → j<k → k<n → h j*(k-i)≠ordinate h i j k

def tower (n : Nat) (r : Nat → Nat) (i : Nat) := (n+1)^(r i)

theorem dominates {r : Nat → Nat} (e : r i<r j) (n : Nat) :
    tower n r i*n<tower n r j := by
  have h := Nat.pow_le_pow_right (show 0<n+1 by omega) e
  change (n+1)^(r i+1) ≤ (n+1)^r j at h
  rw [Nat.pow_succ] at h
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self n)
    (Nat.pow_pos (by omega))) h

theorem valley {r : Nat → Nat} (l : i<j) (g : j<k) (e : k<n)
    (p : r j<r i ∨ r j<r k) :
    tower n r j*(k-i)<ordinate (tower n r) i j k := by
  have := Nat.mul_le_mul_left (tower n r j) (show k-i≤n by omega)
  unfold ordinate
  rcases p with q|q
  · have := dominates q n
    have := Nat.le_mul_of_pos_right (tower n r i) (show 0<k-j by omega)
    omega
  · have := dominates q n
    have := Nat.le_mul_of_pos_right (tower n r k) (show 0<j-i by omega)
    omega

theorem summit {r : Nat → Nat} (l : i<j) (g : j<k) (e : k<n)
    (p : r i<r j) (q : r k<r j) :
    ordinate (tower n r) i j k<tower n r j*(k-i) := by
  have v : tower n r i < tower n r j := Nat.pow_lt_pow_right (by omega) p
  have u : tower n r k < tower n r j := Nat.pow_lt_pow_right (by omega) q
  have h := Nat.mul_lt_mul_of_pos_right v (show 0<k-j by omega)
  have a := Nat.mul_lt_mul_of_pos_right u (show 0<j-i by omega)
  unfold ordinate
  rw [show k-i=(k-j)+(j-i) by omega,Nat.mul_add]
  omega

end
end Weave.Long.Sharp

/- The triple signs -/
namespace Weave.Long.Sharp
noncomputable section
open Classical
open Nearby (Tag Valid Panel)
open Nearby.Panel.Sharp (base level marked rank body)
variable {n m a d r u v x y i j s t k p q w : Nat} {b : Bool} {z : Triples}

namespace Table
variable (P : Table n m a)

def X (i : Nat) := (P.tag i).1
def Y (i : Nat) := (P.tag i).2
def W (i : Nat) := P.Y i-P.X i
def R (i : Nat) := P.W i*(n+1)+(n-i)
def H := tower n P.R
def kind (i j : Nat) := decide (P.W i<P.W j)
def branch := detTest P.H

theorem xy (e : i<n) : P.X i≤P.Y i ∧ P.Y i<m := P.valid _ e

theorem r_inc (l : i<j) (e : j<n) (c : P.kind i j=true) : P.R i<P.R j := by
  have x : P.W i<P.W j := of_decide_eq_true c
  have t := Nat.mul_le_mul_right (n+1) (show P.W i+1≤P.W j from x)
  rw [Nat.add_mul,Nat.one_mul] at t
  unfold R;omega

theorem r_dec (l : i<j) (e : j<n) (c : P.kind i j=false) : P.R j<P.R i := by
  have x : P.W j≤P.W i := by simp [kind] at c;omega
  have t := Nat.mul_le_mul_right (n+1) x
  unfold R;omega

theorem peak (l : i<j) (g : j<k) (e : k<n) (x : P.kind i j=true) (y : P.kind j k=false) :
    ordinate P.H i j k<P.H j*(k-i) :=
  summit l g e (P.r_inc l (by omega) x) (P.r_dec g e y)

theorem pit (l : i<j) (g : j<k) (e : k<n) (x : P.kind i j=false ∨ P.kind j k=true) :
    P.H j*(k-i)<ordinate P.H i j k := by
  apply valley l g e
  exact Or.imp (P.r_dec l (by omega)) (P.r_inc g e) x

theorem general : General n P.H := by
  intro i j k l g e
  cases x : P.kind i j
  · exact Nat.ne_of_lt (P.pit l g e (Or.inl x))
  cases y : P.kind j k
  · exact Nat.ne_of_gt (P.peak l g e x y)
  · exact Nat.ne_of_lt (P.pit l g e (Or.inr y))

theorem continuous (l : i<j) (g : j<k) (e : k<n) (h : P.branch i j k=true)
    (c : P.kind i j=true) : P.kind j k=true := by
  cases d : P.kind j k
  · have b := P.peak l g e c d
    exact False.elim ((Nat.not_lt.mpr (Nat.le_of_lt b)) (of_decide_eq_true h))
  · rfl

theorem nocap : NoCap4 n P.branch := by
  intro i j k t l g b e
  cases d : P.kind j k
  · exact Or.inr (decide_eq_true (P.pit g b e (Or.inl d)))
  · exact Or.inl (decide_eq_true (P.pit l g (by omega) (Or.inr d)))

end Table

end
end Weave.Long.Sharp

/- Effect on the marker count -/
namespace Weave.Long.Sharp
noncomputable section
open Classical
open Nearby (Tag Valid Panel)
open Nearby.Panel.Sharp (base level marked rank body)
variable {n m a d r u v x y i j s t k p q w : Nat} {b : Bool} {z : Triples}

namespace Table
variable (P : Table n m a)

def J (i : Nat) := rank (bias n m a) a (P.X i)

theorem increasing (l : i<j) (e : j<n) :
    P.X i+P.Y i<P.X j+P.Y j ∨
    (P.X i+P.Y i=P.X j+P.Y j ∧ (P.J i<P.J j ∨
      (P.J i=P.J j ∧ P.X j≤P.X i))) :=
  P.rows _ _ l e

theorem distinct (l : i<j) (e : j<n) : P.X i≠P.X j ∨ P.Y i≠P.Y j := by
  by_cases h : P.X i=P.X j
  · exact Or.inr (fun w => P.ne i j l e (Prod.ext h w))
  exact Or.inl h

theorem red (l : i<j) (e : j<n) (c : P.kind i j=false) :
    P.X i<P.X j ∧ (P.X j=P.X i+1 → P.Y i+P.J i ≤ P.Y j+P.J j) := by
  have := P.increasing l e
  have := P.distinct l e
  have := P.xy (show i<n by omega)
  have := P.xy e
  have w : P.W j≤P.W i := by simp [kind] at c;omega
  unfold W at w
  constructor
  · omega
  intro k
  have r : P.J i≤P.J j := by
    unfold J;rw [k];exact Nearby.Panel.Sharp.rank_mono _ _ _
  omega

theorem blue (l : i<j) (e : j<n) (c : P.kind i j=true) :
    P.Y i<P.Y j ∧ (P.Y j=P.Y i+1 → P.J i≤P.J j) := by
  have := P.increasing l e
  have := P.xy (show i<n by omega)
  have := P.xy e
  have w : P.W i<P.W j := of_decide_eq_true c
  unfold W at w
  constructor
  · omega
  intro k
  by_cases x : P.X i=P.X j
  · unfold J;rw [x];exact Nat.le_refl _
  omega

end Table

end
end Weave.Long.Sharp

/- Bounds on cup length -/
namespace Weave.Long.Sharp
noncomputable section
open Classical
open Nearby (Tag Valid Panel)
open Nearby.Panel.Sharp (base level marked rank body)
variable {n m a d r u v x y i j s t k p q w : Nat} {b : Bool} {z : Triples}

namespace Table
variable (P : Table n m a)

theorem finish_lt {l : List Nat} (h : Cup n P.branch u l) : finish u l<n := by
  induction l generalizing u with
  | nil => exact h
  | cons v t ih =>
    rw [Cup] at h;exact ih h.2.1

theorem blue_tail {l : List Nat} (h : Cup n P.branch u l)
    (b : ∀ i t, l=i::t → P.kind u i=true) :
    P.Y u+l.length≤P.Y (finish u l) ∧
      (P.Y u+l.length=P.Y (finish u l) → P.J u≤P.J (finish u l)) := by
  induction l generalizing u with
  | nil => simp [finish]
  | cons v t ih =>
    rw [Cup] at h
    have cv := b v t rfl
    have e := cupBound h.2.1
    have d := P.blue h.1 (by omega) cv
    have p : ∀ i l, t=i::l → P.kind v i=true := by
      intro i l eq
      subst t
      have z := h.2.1
      rw [Cup] at z
      have := cupBound z.2.1
      exact P.continuous h.1 z.1 (by omega) h.2.2 cv
    have w := ih h.2.1 p
    rw [List.length_cons,finish]
    refine ⟨by omega,fun s => ?_⟩
    exact Nat.le_trans (d.2 (by omega)) (w.2 (by omega))

theorem size {l : List Nat} (h : Cup n P.branch u l) :
    P.X u+l.length≤P.Y (finish u l) ∧
      (P.X u+l.length=P.Y (finish u l) →
        ∃ k, k<n ∧ P.Y u+P.J u≤P.X k+P.J k ∧ P.J k≤P.J (finish u l)) := by
  induction l generalizing u with
  | nil =>
    have un : u<n := h
    have := P.xy un
    simp only [List.length_nil,finish]
    exact ⟨by omega,fun t => ⟨u,un,by omega,Nat.le_refl _⟩⟩
  | cons v t ih =>
    have orig := h
    rw [Cup] at h
    have e := cupBound h.2.1
    have un : u<n := by have := h.1;omega
    cases d : P.kind u v
    · have r := P.red h.1 (by omega) d
      have w := ih h.2.1
      rw [List.length_cons,finish]
      refine ⟨by omega,fun eq => ?_⟩
      obtain ⟨k,hk,x,y⟩ := w.2 (by omega)
      exact ⟨k,hk,Nat.le_trans (r.2 (by omega)) x,y⟩
    · have w := P.blue_tail orig (by
        intro i l g;have := (List.cons.inj g).1;subst i;exact d)
      have := P.xy un
      refine ⟨by omega,fun eq => ⟨u,un,by omega,w.2 (by omega)⟩⟩

theorem avoid : NoLong n P.branch m := by
  intro u l h
  have := P.xy (P.finish_lt h)
  have := (P.size h).1;omega

theorem length {w : Nat} (h : HasCup n P.branch u v w) :
    u<n ∧ v<n ∧ P.X u+w≤P.Y v+1 ∧
      (P.X u+w=P.Y v+1 →
        ∃ k, k<n ∧ P.Y u+P.J u≤P.X k+P.J k ∧ P.J k≤P.J v) := by
  obtain ⟨l,h,rfl,rfl⟩ := h
  have e := cupBound h
  have p := P.size h
  exact ⟨by omega,P.finish_lt h,by omega,fun t => p.2 (by omega)⟩

end Table

end
end Weave.Long.Sharp

/- Restricting the first point -/
namespace Weave.Long.Sharp
noncomputable section
open Classical
open Nearby (Tag Valid Panel)
open Nearby.Panel.Sharp (base level marked rank body)
variable {n m a d r u v x y i j s t k p q w : Nat} {b : Bool} {z : Triples}

namespace Table
variable (P : Table n m a)

theorem threshold (s : Supported n P.branch m a u v) :
    u<n ∧ P.X u=0 ∧ P.Y u<n-T m ∧
      Panel.cost a+base (bias n m a) a ≤ P.Y u+1 := by
  obtain ⟨cm,i,j,x,y,cl,cr,l⟩ := s
  obtain ⟨un,vn,f,w⟩ := P.length cm
  have e := P.xy vn
  have b := P.xy (P.length cr).2.1
  have := (P.length cl).2.2.1
  have := (P.length cr).2.2.1
  have x0 : P.X u=0 := by omega
  have ys : P.Y u<n-T m := P.short _ un x0
  have eq : P.Y v=m-1 := by omega
  have support : P.X v+a≤P.Y u := by omega
  obtain ⟨k,hk,r,g⟩ := w (by omega)
  refine ⟨un,x0,ys,?_⟩
  have upper : P.J k≤a := Nearby.Panel.Sharp.bounded _ _ _
  let d := bias n m a
  have low : level d a (P.J k)≤P.X v := by
    by_cases t : P.J k=0
    · rw [t]
      change base (bias n m a) a≤P.X v
      rw [init];split
      · omega
      · by_cases z : P.X v=0
        · have a := P.short v vn z
          have := P.bound
          change P.Y v<n-T m at a
          omega
        · omega
    have ne : P.J v≠0 := by omega
    have h : level d a (P.J v)≤P.X v := Nearby.Panel.Sharp.valid_rank ne
    rcases Nat.eq_or_lt_of_le g with e|e
    · rw [e];exact h
    · exact Nat.le_trans (Nat.le_of_lt (Nearby.Panel.Sharp.level_strict e
        (show P.J v≤a from Nearby.Panel.Sharp.bounded _ _ _))) h
  have key : P.J k=a := by
    apply Nat.le_antisymm upper
    apply Nat.le_of_not_gt
    intro p
    have h : P.X k<level d a (P.J k+1) := by
      apply Nat.lt_of_not_ge;intro q
      have o : P.J k+1≤P.J k := Nearby.Panel.Sharp.maximal p q
      omega
    rw [Nearby.Panel.Sharp.step] at h;omega
  rw [key] at low
  have z := Nearby.Panel.Sharp.tail d a
  unfold d at low z;omega

theorem force {L : List Nat} {S : Nat → Nat} (f : Family n P.branch m a L S) :
    L.length ≤ guard n m a := by
  let h := fun t => P.Y (S t)+1-(Panel.cost a+base (bias n m a) a)
  have g : InjOn h L := by
    intro s hs t ht eq
    obtain ⟨sn,sx,_,sy⟩ := P.threshold (f.2.1 s hs)
    obtain ⟨tn,tx,_,ty⟩ := P.threshold (f.2.1 t ht)
    dsimp only [h] at eq
    rcases Nat.lt_trichotomy s t with e|e|e
    · have := P.distinct (f.2.2 s hs t ht e).1 tn;omega
    · exact e
    · have := P.distinct (f.2.2 t ht s hs e).1 sn;omega
  have fit : L.map h ⊆ List.range (guard n m a) := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    have w := P.threshold (f.2.1 t ht)
    rw [List.mem_range]
    dsimp only [h];rw [init] at w ⊢
    unfold guard Shadow T at *
    by_cases q : n=m*(m-1)/2+m <;> simp only [q, if_true, if_false] at w ⊢ <;> omega
  have q := sublen (nodupImage f.1 g) fit
  simpa using q

end Table

end
end Weave.Long.Sharp

/- Sharpness and the two equivalences -/
namespace Weave.Long.Sharp
noncomputable section
open Classical
open Nearby (Tag Valid Panel)
open Nearby.Panel.Sharp (base level marked rank body)
variable {n m a d r u v x y i j s t k p q w : Nat} {b : Bool} {z : Triples}

/-- A genuine planar sharpness witness, abscissas 0 through n-1,
    positive integer ordinates. -/
theorem witness (a : Nat) (size : n≤m*(m-1)/2+m) :
    ∃ h : Nat → Nat, General n h ∧ (∀ i, 0<h i) ∧ NoCap4 n (detTest h) ∧
      NoLong n (detTest h) m ∧
      ∀ L S, Family n (detTest h) m a L S → L.length ≤ guard n m a := by
  obtain ⟨P⟩ := table a size
  exact ⟨P.H,P.general,fun _ => Nat.pow_pos (Nat.succ_pos n),
    P.nocap,P.avoid,fun _ _ f => P.force f⟩

/-- Equality for arbitrary ordered triples and already for integer points
    on consecutive vertical lines. -/
theorem exact_count (n m a k : Nat) (hm : 2≤m) (size : n≤m*(m-1)/2+m) :
    (k ≤ guard n m a ↔ ∀ z, NoCap4 n z → NoLong n z m →
      ∃ L S, Family n z m a L S ∧ k≤L.length) ∧
    (k ≤ guard n m a ↔ ∀ h, General n h → NoCap4 n (detTest h) → NoLong n (detTest h) m →
      ∃ L S, Family n (detTest h) m a L S ∧ k≤L.length) := by
  have g : k ≤ guard n m a → ∀ z, NoCap4 n z → NoLong n z m →
      ∃ L S, Family n z m a L S ∧ k≤L.length := by
    intro q z cap cup
    obtain ⟨L,S,f,t⟩ := guaranteed n m a z hm cap cup
    exact ⟨L,S,f,Nat.le_trans q t⟩
  obtain ⟨h,gp,_,c,u,b⟩ := witness a size
  constructor
  · refine ⟨g,?_⟩
    intro p
    obtain ⟨L,S,f,t⟩ := p _ c u
    exact Nat.le_trans t (b L S f)
  · refine ⟨fun q _ _ => g q _,?_⟩
    intro p
    obtain ⟨L,S,f,t⟩ := p h gp c u
    exact Nat.le_trans t (b L S f)

#print axioms Weave.Long.Sharp.witness
#print axioms Weave.Long.Sharp.exact_count

end
end Weave.Long.Sharp

