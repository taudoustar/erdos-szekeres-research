import Std

/-!
# Interlacing vacancies in all dimensions

Words are nondecreasing lists over an interval of natural numbers.
A compatible unit compression is completed to a bijection, with an
interlacing bound on the formerly unused words. No Mathlib import.
-/

namespace Slots
open Classical
noncomputable section
abbrev Word := List Nat
abbrev Rule := Word → Word → Prop

def Box (l h d : Nat) (x : Word) :=
  x.length = d ∧ x.Pairwise (· ≤ ·) ∧ ∀ a ∈ x, l ≤ a ∧ a ≤ h

def Small (l h d : Nat) (z : Word) :=
  z.length = d ∧ z.Pairwise (· ≤ ·) ∧ ∀ a ∈ z, l ≤ a ∧ a < h

def High (l h d : Nat) (r : Word) :=
  r.length+1 = d ∧ r.Pairwise (· ≤ ·) ∧ ∀ a ∈ r, l ≤ a ∧ a ≤ h

def Input (l h d : Nat) (w : Word) := Small l h d w ∨ High l h d w

def Zig (c : Nat) : Word → Word → Prop
 | [], _ => True
 | _::_, [] => False
 | a::w, b::x => b ≤ a+c ∧ (∀ t ∈ x,a ≤ t) ∧ Zig c w x

def Lift : Word → Word → Prop
 | [],[] => True
 | i::x,j::z => j ≤ i ∧ i ≤ j+1 ∧ Lift x z
 | _,_ => False

def Cross : Word → Word → Word → Word → Prop
 | i::x, a::z, j::y, b::w =>
   (i<j ∧ a<b) ∨ (j<i ∧ b<a) ∨ Cross x z y w
 | _,_,_,_ => False

structure Plan (l h d : Nat) (R : Rule) : Prop where
  boxes : ∀ {x z}, R x z → Box l h d x ∧ Small l h d z ∧ Lift x z
  clean : ∀ {x z y w}, R x z → R y w → (x=y ∧ z=w) ∨ Cross x z y w

def tilt (d : Nat) (w : Word) : Nat := if w.length=d then 1 else 0

structure Result (l h d : Nat) (R : Rule) (f : Word → Word) : Prop where
  target : ∀ {w}, Input l h d w → Box l h d (f w)
  zig : ∀ {w}, Input l h d w → Zig (tilt d w) w (f w)
  inj : ∀ {w u}, Input l h d w → Input l h d u → f w=f u → w=u
  keep : ∀ {x z}, R x z → f z=x

variable {l h d i j : Nat} {x y z w : Word} {R : Rule}

theorem box_tail (b : Box l h (d+1) (i::x)) : Box l h d x :=
  ⟨Nat.succ.inj b.1,(List.pairwise_cons.mp b.2.1).2,fun a u => b.2.2 a (List.mem_cons_of_mem _ u)⟩
theorem small_tail (b : Small l h (d+1) (i::x)) : Small l h d x :=
  ⟨Nat.succ.inj b.1,(List.pairwise_cons.mp b.2.1).2,fun a u => b.2.2 a (List.mem_cons_of_mem _ u)⟩

def lower (R : Rule) (l : Nat) : Rule := fun x z => ∃ i, R (i::x) (l::z)
def upper (R : Rule) (l : Nat) : Rule :=
  fun x z => R x z ∧ ∀ j ∈ z, l<j

theorem Plan.below (p : Plan l h (d+1) R) : Plan l h d (lower R l) where
  boxes := by
    rintro x z ⟨i,u⟩
    obtain ⟨a,b,c⟩ := p.boxes u
    exact ⟨box_tail a,small_tail b, (show l≤i ∧ i≤l+1 ∧ Lift x z from c).2.2⟩
  clean := by
    rintro x z y w ⟨i,u⟩ ⟨j,v⟩
    rcases p.clean u v with a|a
    · simp only [List.cons.injEq] at a
      exact .inl ⟨a.1.2,a.2.2⟩
    · simp [Cross] at a;exact .inr a

theorem lift_head {a b : Nat} (t : Lift (a::x) (b::z)) :
    b≤a ∧ a≤b+1 ∧ Lift x z := t

theorem Plan.above (p : Plan l h (d+1) R) : Plan (l+1) h (d+1) (upper R l) where
  boxes := by
    rintro x z ⟨u,v⟩
    obtain ⟨a,b,c⟩ := p.boxes u
    refine ⟨⟨a.1,a.2.1,?_⟩,⟨b.1,b.2.1,?_⟩,c⟩
    · intro k hk
      refine ⟨?_,(a.2.2 k hk).2⟩
      cases x with
      | nil => simp at hk
      | cons i x =>
        cases z with
        | nil => simp [Lift] at c
        | cons j z =>
          have t := (lift_head c).1
          have q := v _ List.mem_cons_self
          rcases List.mem_cons.mp hk with rfl|e
          · omega
          · have := (List.pairwise_cons.mp a.2.1).1 k e;omega
    · exact fun k hk => ⟨v k hk,(b.2.2 k hk).2⟩
  clean := fun u v => p.clean u.1 v.1

def raiseHere (R : Rule) (l : Nat) (x : Word) := ∃ z, R ((l+1)::x) (l::z)

def flip (l : Nat) (i : Nat) := if i=l then l+1 else if i=l+1 then l else i

theorem twice (l i : Nat) : flip l (flip l i)=i := by
  by_cases e : i=l
  · simp [e,flip]
  by_cases q : i=l+1 <;> simp [q,flip,e]

def exchange (R : Rule) (l : Nat) : Word → Word
 | [] => []
 | i::x => (if raiseHere R l x then flip l i else i)::x

theorem twice_ex (R : Rule) (l : Nat) (w : Word) : exchange R l (exchange R l w)=w := by
  cases w with
  | nil => rfl
  | cons i x =>
    by_cases q : raiseHere R l x <;> simp [exchange,q,twice]

theorem exchange_inj (e : exchange R l x = exchange R l y) : x=y := by
  rw [← twice_ex R l x,← twice_ex R l y,e]

theorem noCross (x z y : Word) : ¬ Cross x z x y := by
  induction x generalizing z y with
  | nil => simp [Cross]
  | cons a x ih =>
    cases z <;> cases y <;> simp [Cross,ih]

theorem Plan.same (p : Plan l h d R) (a : R x z) (b : R x w) : z=w :=
  ((p.clean a b).resolve_right (noCross _ _ _)).2

theorem Plan.raised (p : Plan l h (d+1) R) (r : raiseHere R l x) :
    ∀ i ∈ x,l+1 ≤ i := by
  obtain ⟨_,q⟩ := r
  exact (List.pairwise_cons.mp (p.boxes q).1.2.1).1

theorem Plan.origin (p : Plan l h (d+1) R) (q : R (i::x) (l::z)) :
    exchange R l (l::x)=i::x := by
  have limits := lift_head (p.boxes q).2.2
  by_cases e : i=l+1
  · subst i
    simp [exchange,show raiseHere R l x from ⟨z,q⟩,flip]
  have a : ¬ raiseHere R l x := by
    rintro ⟨w,r⟩
    rcases p.clean q r with u|u
    · exact e (List.cons.inj u.1).1
    simp [Cross,noCross] at u
  have t : i=l := by omega
  simp [exchange,a,t]

theorem Plan.frozen (p : Plan l h (d+1) R) (q : upper R l x z) :
    exchange R l x=x := by
  cases x with
  | nil => rfl
  | cons i x =>
    have a := (p.above.boxes q).1.2.2 i List.mem_cons_self
    have e : ¬ (raiseHere R l x ∧ i=l+1) := by
      rintro ⟨⟨w,r⟩,rfl⟩
      have g := p.same q.1 r
      have := q.2 l (by rw [g];simp)
      omega
    by_cases t : raiseHere R l x
    · simp [exchange,t,flip,show i≠l by omega,show i≠l+1 from fun w => e ⟨t,w⟩]
    · simp [exchange,t]

theorem input_tail (a : Input l h (d+1) (l::w)) : Input l h d w := by
  rcases a with g|g
  · exact .inl (small_tail g)
  · exact .inr ⟨Nat.succ.inj g.1,(List.pairwise_cons.mp g.2.1).2,
      fun k e => g.2.2 _ (List.mem_cons_of_mem _ e)⟩

theorem small_in (p : Plan l h (d+1) R) (g : R (i::x) (j::z)) (e : j≠l) :
    upper R l (i::x) (j::z) := by
  have a := (p.boxes g).2.1
  have k := a.2.2 _ List.mem_cons_self
  refine ⟨g,?_⟩
  intro u b
  rcases List.mem_cons.mp b with rfl|q
  · omega
  have := (List.pairwise_cons.mp a.2.1).1 u q
  omega

def here (l : Nat) (w : Word) := ∃ u,w=l::u

theorem input_up (a : Input l h (d+1) w) (q : ¬ here l w) :
    Input (l+1) h (d+1) w := by
  have b : ∀ j ∈ w, l<j := by
    cases w with
    | nil => simp
    | cons i v =>
      have t : i≠l := fun e => q ⟨v,by rw [e]⟩
      have low : l≤i := a.elim (fun p => (p.2.2 i List.mem_cons_self).1)
        (fun p => (p.2.2 i List.mem_cons_self).1)
      have inc : (i::v).Pairwise (· ≤ ·) := a.elim (fun p => p.2.1) (fun p => p.2.1)
      intro j e
      rcases List.mem_cons.mp e with rfl|z
      · omega
      have := (List.pairwise_cons.mp inc).1 j z
      omega
  rcases a with g|g
  · exact .inl ⟨g.1,g.2.1,fun i y => ⟨b i y,(g.2.2 i y).2⟩⟩
  · exact .inr ⟨g.1,g.2.1,fun i y => ⟨b i y,(g.2.2 i y).2⟩⟩

def join (l : Nat) (F G : Word → Word) (w : Word) : Word :=
  if here l w then l::F w.tail else G w

theorem join_low {F G : Word → Word} : join l F G (l::w)=l::F w := by
  simp [join,here]

theorem join_up {F G : Word → Word} (p : ¬ here l w) : join l F G w=G w := by
  simp [join,p]

variable {F G : Word → Word}

theorem disjoint (t : Result (l+1) h (d+1) (upper R l) G)
    (u : Input l h (d+1) w) (a : ¬ here l w) : l::x ≠ G w := by
  have k := (t.target (input_up u a)).2.2
  intro bad
  have := k l (by rw [←bad];simp)
  omega

theorem combine_inj (b : Result l h d (lower R l) F)
    (t : Result (l+1) h (d+1) (upper R l) G)
    (a : Input l h (d+1) x) (c : Input l h (d+1) y)
    (e : join l F G x=join l F G y) : x=y := by
  by_cases p : here l x <;> by_cases q : here l y
  · obtain ⟨u,rfl⟩ := p
    obtain ⟨v,rfl⟩ := q
    rw [join_low,join_low] at e
    rw [b.inj (input_tail a) (input_tail c) (List.cons.inj e).2]
  · obtain ⟨u,rfl⟩ := p
    rw [join_low,join_up q] at e
    exact False.elim (disjoint t c q e)
  · obtain ⟨u,rfl⟩ := q
    rw [join_low,join_up p] at e
    exact False.elim (disjoint t a p e.symm)
  · rw [join_up p,join_up q] at e
    exact t.inj (input_up a p) (input_up c q) e

theorem tilt_cons : tilt (d+1) (i::w) = tilt d w := by simp [tilt]
theorem left_target (p : Plan l h (d+1) R) (lt : l<h)
    (b : Result l h d (lower R l) F) (a : Input l h (d+1) (l::w)) :
    Box l h (d+1) (exchange R l (l::F w)) ∧
    Zig (tilt (d+1) (l::w)) (l::w) (exchange R l (l::F w)) := by
  have k := b.target (input_tail a)
  have y := b.zig (input_tail a)
  have q : ∀ i ∈ F w, l≤i := fun _ e => (k.2.2 _ e).1
  rw [tilt_cons]
  by_cases e : raiseHere R l (F w)
  · have s : tilt d w=1 := by
      obtain ⟨z,t⟩ := e
      have w0 := p.below.boxes (show lower R l (F w) z from ⟨_,t⟩)
      have eq : w=z := b.inj (input_tail a) (.inl w0.2.1) (b.keep ⟨_,t⟩).symm
      rw [tilt,eq,w0.2.1.1,if_pos rfl]
    simp only [exchange,if_pos e,flip,↓reduceIte,s]
    refine ⟨⟨by simp [k.1],List.pairwise_cons.mpr ⟨p.raised e,k.2.1⟩,?_⟩,
      (show Zig 1 (l::w) ((l+1)::F w) from ⟨Nat.le_refl _,q,by rwa [s] at y⟩)⟩
    intro i u
    rcases List.mem_cons.mp u with rfl|f
    · omega
    exact k.2.2 i f
  · simp only [exchange,if_neg e]
    refine ⟨⟨by simp [k.1],List.pairwise_cons.mpr ⟨q,k.2.1⟩,?_⟩,
      (show Zig (tilt d w) (l::w) (l::F w) from ⟨Nat.le_add_right ..,q,y⟩)⟩
    intro i u
    rcases List.mem_cons.mp u with rfl|f
    · omega
    exact k.2.2 i f

theorem right_box (a : Box (l+1) h (d+1) (i::x)) {j : Nat}
    (e : l≤j) (q : j≤i) : Box l h (d+1) (j::x) := by
  obtain ⟨k,t,f⟩ := a
  have g := f _ List.mem_cons_self
  obtain ⟨u,v⟩ := List.pairwise_cons.mp t
  refine ⟨k,List.pairwise_cons.mpr ⟨fun r m => Nat.le_trans q (u r m),v⟩,?_⟩
  intro r y
  rcases List.mem_cons.mp y with rfl|z
  · omega
  have := f _ (List.mem_cons_of_mem _ z)
  omega

theorem zig_down {c : Nat} (a : Zig c w (i::x)) (q : j≤i) : Zig c w (j::x) := by
  cases w with
  | nil => exact trivial
  | cons r t =>
    simp only [Zig] at *
    exact ⟨Nat.le_trans q a.1,a.2⟩

theorem right_target (t : Result (l+1) h (d+1) (upper R l) G)
    (a : Input l h (d+1) w) (e : ¬ here l w) :
    Box l h (d+1) (exchange R l (G w)) ∧
    Zig (tilt (d+1) w) w (exchange R l (G w)) := by
  have q := t.target (input_up a e)
  have y := t.zig (input_up a e)
  cases hx : G w with
  | nil => rw [hx] at q;have := q.1;simp at this
  | cons i x =>
    rw [hx] at q y
    have hi := q.2.2 i List.mem_cons_self
    have aux : ∀ j, l≤j → j≤i → Box l h (d+1) (j::x) ∧
        Zig (tilt (d+1) w) w (j::x) :=
      fun _ m n => ⟨right_box q m n,zig_down y n⟩
    rw [exchange]
    apply aux <;> split
    · unfold flip;split <;> first |omega |split <;> omega
    · omega
    · unfold flip;split <;> first |omega |split <;> omega
    · omega

theorem both_target (p : Plan l h (d+1) R) (lt : l<h)
    (b : Result l h d (lower R l) F)
    (t : Result (l+1) h (d+1) (upper R l) G)
    (a : Input l h (d+1) w) :
    Box l h (d+1) (exchange R l (join l F G w)) ∧
    Zig (tilt (d+1) w) w (exchange R l (join l F G w)) := by
  by_cases e : here l w
  · obtain ⟨u,rfl⟩ := e
    rw [join_low];exact left_target p lt b a
  · rw [join_up e];exact right_target t a e

theorem combine (p : Plan l h (d+1) R) (lt : l<h)
    (b : Result l h d (lower R l) F)
    (t : Result (l+1) h (d+1) (upper R l) G) :
    Result l h (d+1) R (fun w => exchange R l (join l F G w)) where
  target := fun a => (both_target p lt b t a).1
  zig := fun a => (both_target p lt b t a).2
  inj := fun a c eq => combine_inj b t a c (exchange_inj eq)
  keep := by
    intro x z e
    obtain ⟨u,v,_⟩ := p.boxes e
    cases x with
    | nil => have := u.1;simp at this
    | cons i x =>
      cases z with
      | nil => have := v.1;simp at this
      | cons j z =>
        by_cases h : j=l
        · subst j
          rw [join_low,b.keep (show lower R l x z from ⟨i,e⟩)]
          exact p.origin e
        · have a : ¬here l (j::z) := by simp [here,h]
          have f := small_in p e h
          rw [join_up a,t.keep f];exact p.frozen f

theorem empty_input (a : Input l h 0 w) : w=[] := by
  rcases a with a|a
  · exact List.length_eq_zero_iff.mp a.1
  · have := a.1;omega

theorem empty_result (p : Plan l h 0 R) : Result l h 0 R id where
  target := by
    intro w a
    rw [empty_input a]
    simp [Box]
  zig := by
    intro w a
    rw [empty_input a];exact trivial
  inj := fun _ _ e => e
  keep := by
    intro x z e
    obtain ⟨u,v,_⟩ := p.boxes e
    rw [List.length_eq_zero_iff.mp u.1,List.length_eq_zero_iff.mp v.1];rfl

theorem no_small (a : Small l l (d+1) w) : False := by
  cases w with
  | nil => have := a.1;simp at this
  | cons i w => have := a.2.2 _ List.mem_cons_self;omega

theorem flat_zig (k : ∀ i ∈ w,l ≤ i ∧ i ≤ l) (c : Nat) :
    Zig c w (l::w) := by
  induction w with
  | nil => exact trivial
  | cons i w ih =>
    have := k i List.mem_cons_self
    have eq : i=l := Nat.le_antisymm this.2 this.1
    subst i
    rw [Zig]
    exact ⟨Nat.le_add_right _ _,fun _ m => (k _ m).1,
      ih (fun _ h => k _ (List.mem_cons_of_mem _ h))⟩

theorem flat_result (p : Plan l l (d+1) R) : Result l l (d+1) R (fun w => l::w) where
  target := by
    intro w a
    obtain ⟨k,g,e⟩ := a.resolve_left no_small
    refine ⟨k,List.pairwise_cons.mpr ⟨fun _ t => (e _ t).1,g⟩,?_⟩
    intro i h
    rcases List.mem_cons.mp h with rfl|q
    · omega
    exact e i q
  zig := fun a => flat_zig (a.resolve_left no_small).2.2 _
  inj := fun _ _ e => (List.cons.inj e).2
  keep := fun e => False.elim (no_small (p.boxes e).2.1)

theorem extend (lh : l≤h) (p : Plan l h d R) : ∃ f, Result l h d R f := by
  suffices ∀ n, d+(h-l) ≤ n → ∃ f, Result l h d R f from this _ (Nat.le_refl _)
  intro n
  induction n generalizing d h l R with
  | zero =>
    intro e
    have : d=0 := by omega
    subst d;exact ⟨_,empty_result p⟩
  | succ n ih =>
    intro e
    cases d with
    | zero => exact ⟨_,empty_result p⟩
    | succ d =>
      by_cases q : l=h
      · subst h;exact ⟨_,flat_result p⟩
      obtain ⟨F,f⟩ := ih lh p.below (by omega)
      obtain ⟨G,g⟩ := ih (by omega) p.above (by omega)
      exact ⟨_,combine p (by omega) f g⟩

def Missing (l h d : Nat) (R : Rule) (x : Word) :=
  Box l h d x ∧ ¬∃ z,R x z

/-- The extra words index pairwise distinct missing labels. -/
theorem vacancies (lh : l≤h) (p : Plan l h d R) :
    ∃ f : Word → Word,
      (∀ w, High l h d w → Missing l h d R (f w) ∧ Zig 0 w (f w)) ∧
      ∀ x y, High l h d x → High l h d y → f x=f y → x=y := by
  obtain ⟨f,t⟩ := extend lh p
  refine ⟨f,?_,fun _ _ a b e => t.inj (.inr a) (.inr b) e⟩
  intro w a
  have k := a.1
  have zi := t.zig (w:=w) (.inr a)
  rw [tilt,if_neg (by omega)] at zi
  refine ⟨⟨t.target (.inr a),?_⟩,zi⟩
  rintro ⟨z,e⟩
  have u := (p.boxes e).2.1
  have eq : w=z := t.inj (.inr a) (.inl u) (t.keep e).symm
  rw [eq,u.1] at k;omega

end
end Slots

namespace Slots
noncomputable section
open Classical
variable {d m : Nat}

def word (d : Nat) (v : Nat → Nat) := (List.range d).map v

theorem map_sorted {I : List Nat} {v : Nat → Nat}
    (a : I.Pairwise (· < ·)) (h : ∀ i∈I, ∀ j∈I, i<j → v i≤v j) :
    (I.map v).Pairwise (· ≤ ·) := by
  induction I with
  | nil => simp
  | cons i I ih =>
    obtain ⟨q,w⟩ := List.pairwise_cons.mp a
    rw [List.map_cons,List.pairwise_cons]
    refine ⟨?_,ih w (fun u x r y => h u (by simp [x]) r (by simp [y]))⟩
    intro j e
    obtain ⟨k,t,rfl⟩ := List.mem_map.mp e
    exact h i (by simp) k (by simp [t]) (q _ t)

theorem word_sorted {v : Nat → Nat} (h : ∀ i j, i<j → j<d → v i ≤ v j) :
    (word d v).Pairwise (· ≤ ·) := by
  apply map_sorted List.pairwise_lt_range
  exact fun i _ j k t => h i j t (List.mem_range.mp k)

theorem map_lift {I : List Nat} {x z : Nat → Nat}
    (h : ∀ i ∈ I, z i ≤ x i ∧ x i ≤ z i + 1) : Lift (I.map x) (I.map z) := by
  induction I with
  | nil => exact trivial
  | cons i I ih =>
    have a := h i List.mem_cons_self
    exact ⟨a.1,a.2,ih (fun j e => h _ (List.mem_cons_of_mem _ e))⟩

theorem map_cross {I : List Nat} {x z y w : Nat → Nat}
    {i : Nat} (k : i∈I)
    (h : (x i<y i ∧ z i<w i) ∨ (y i<x i ∧ w i<z i)) :
    Cross (I.map x) (I.map z) (I.map y) (I.map w) := by
  induction I with
  | nil => simp at k
  | cons j I ih =>
    simp only [List.map_cons,Cross]
    rcases List.mem_cons.mp k with rfl|e
    · exact h.elim .inl (fun g => .inr (.inl g))
    exact .inr (.inr (ih e))

structure Board (V : Type) (m d : Nat) where
  t : V → Nat → Nat
  edge : V → V → Nat → Prop
  bounded : ∀ v i, i<d → 1≤t v i ∧ t v i≤m
  sorted : ∀ v i j, i<j → j<d → t v i≤t v j
  existsColor : ∀ v w, v≠w → ∃ i, i<d ∧
    ((edge v w i ∧ t v i<t w i) ∨ (edge w v i ∧ t w i<t v i))

namespace Board
variable {V : Type} (b : Board V m d)

def label (v : V) := word d (b.t v)

def Close (u v : V) := ∀ i, i<d → b.t u i≤b.t v i+1 ∧ b.t v i≤b.t u i+1

/-- An activated state records a path from layer 1. The jump at a tie
lets the next edge use any larger color still at the current layer. -/
inductive On (P : V → Prop) : V → Nat → Prop
 | start {v i} : P v → i<d → b.t v i=1 → On P v i
 | jump {v i j} : On P v i → i<j → j<d → b.t v i=b.t v j → On P v j
 | move {u v i} : On P u i → P v → i<d → b.edge u v i → b.Close u v →
      b.t v i=b.t u i+1 → On P v i

def Full (P : V → Prop) := ∃ v i, P v ∧ i<d ∧ b.On P v i ∧ b.t v i=m

def short (P : V → Prop) (v : V) (i : Nat) :=
  if b.On P v i then b.t v i else b.t v i-1

variable {P : V → Prop} {v u : V} {i : Nat}

theorem short_range (_e : i<d) :
    b.short P v i ≤ b.t v i ∧ b.t v i ≤ b.short P v i+1 := by
  unfold short;split <;> omega

theorem short_bound (no : ¬b.Full P) (x : P v) (e : i<d) :
    1 ≤ b.short P v i ∧ b.short P v i < m := by
  have a := b.bounded v i e
  unfold short;split
  next k =>
    have f : b.t v i ≠ m := fun w => no ⟨v,i,x,e,k,w⟩
    omega
  next k =>
    have f : b.t v i ≠ 1 := fun w => k (.start x e w)
    omega

theorem short_sorted (v : V) (i j : Nat) (e : i<j) (f : j<d) :
    b.short P v i ≤ b.short P v j := by
  have a := b.sorted v i j e f
  unfold short
  split
  next p =>
    split
    next => exact a
    next q =>
      have r : b.t v i ≠ b.t v j := fun s => q (.jump p e f s)
      omega
  next => split <;> omega

theorem mirror (p : b.Close u v) : b.Close v u := fun j e => (p j e).symm

theorem short_step (x : P v) (e : i<d) (h : b.edge u v i)
    (z : b.Close u v) (y : b.t u i<b.t v i) : b.short P u i < b.short P v i := by
  have s := z i e
  have r := b.bounded u i e
  unfold short
  split
  next w => rw [if_pos (show b.On P v i from .move w x e h z (by omega))];omega
  next => split <;> omega

def packed (P : V → Prop) : Rule :=
  fun x z => ∃ v, P v ∧ x=b.label v ∧ z=word d (b.short P v)

theorem code (no : ¬b.Full P) : Plan 1 m d (b.packed P) where
  boxes := by
    rintro _ _ ⟨u,x,rfl,rfl⟩
    refine ⟨⟨List.length_map _ |>.trans List.length_range,word_sorted (b.sorted u),?_⟩,
      ⟨List.length_map _ |>.trans List.length_range,word_sorted (b.short_sorted u),?_⟩,?_⟩
    · intro a k
      obtain ⟨i,y,rfl⟩ := List.mem_map.mp k
      exact b.bounded u i (List.mem_range.mp y)
    · intro a k
      obtain ⟨i,y,rfl⟩ := List.mem_map.mp k
      exact b.short_bound no x (List.mem_range.mp y)
    · exact map_lift (fun _ h => b.short_range (List.mem_range.mp h))
  clean := by
    rintro _ _ _ _ ⟨u,x,rfl,rfl⟩ ⟨v,y,rfl,rfl⟩
    by_cases same : u=v
    · subst v;exact .inl ⟨rfl,rfl⟩
    apply Or.inr
    by_cases z : b.Close u v
    · obtain ⟨i,e,k⟩ := b.existsColor u v same
      apply map_cross (i:=i) (List.mem_range.mpr e)
      rcases k with k|k
      · exact .inl ⟨k.2,b.short_step y e k.1 z k.2⟩
      · exact .inr ⟨k.2,b.short_step x e k.1 (b.mirror z) k.2⟩
    · unfold Close at z
      simp only [not_forall] at z
      obtain ⟨i,e,k⟩ := z
      have h := b.short_range (v:=u) (P:=P) e
      have g := b.short_range (v:=v) (P:=P) e
      apply map_cross (i:=i) (List.mem_range.mpr e)
      omega

def Inside (D : Word → Prop) (v : V) := ∃ w, D w ∧ Zig 0 w (b.label v)

theorem local_holes (m1 : 1≤m) (D : Word → Prop) (valid : ∀ w, D w → High 1 m d w)
    (no : ¬ b.Full (b.Inside D)) :
    ∃ f : Word → Word, (∀ w, D w → Box 1 m d (f w) ∧ Zig 0 w (f w) ∧
      ∀ v, b.label v≠f w) ∧
      ∀ w u,D w → D u → f w=f u → w=u := by
  obtain ⟨f,cond,inj⟩ := vacancies m1 (b.code no)
  refine ⟨f,?_,fun w u x y => inj w u (valid w x) (valid u y)⟩
  intro w x
  obtain ⟨⟨box,absent⟩,alt⟩ := cond w (valid w x)
  refine ⟨box,alt,?_⟩
  intro v h
  exact absent ⟨_,v,⟨w,x,by rw [h];exact alt⟩,h.symm,rfl⟩

end Board
end
end Slots

#print axioms Slots.extend
#print axioms Slots.vacancies
#print axioms Slots.Board.local_holes
