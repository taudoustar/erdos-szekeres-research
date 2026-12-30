import Std
/-!
# Choosing a coordinate on each face

See 删去一块后的双向选择.md. All row and coordinate indices start at zero.
The bound on removed rows is given as a bounded injective certificate.
The geometric application is separate.
-/
namespace OrderedChoice
noncomputable section
open Classical
abbrev Row := Nat → Nat
abbrev Marks := Row → Nat → Prop
abbrev Family := Row → Prop
variable {k i j l h r p q s b a : Nat} {t u v x : Row} {B : Marks} {D : Family}

def Le (k : Nat) (t u : Row) := ∀ i, i<k → t i ≤ u i
def Asc (k : Nat) (t : Row) := ∀ i j, i<j → j<k → t i<t j
def face (t : Row) (i j : Nat) := if j<i then t j else t (j+1)

theorem face_asc (a : Asc (k+1) t) (_p : i≤k) : Asc k (face t i) := by
  intro j l u v
  unfold face
  split <;> split <;> apply a <;> omega

theorem face_le (a : Asc (k+1) t) (u : i<j) (_v : j≤k) :
    Le k (face t j) (face t i) := by
  intro l z
  unfold face
  split <;> split
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (a _ _ (by omega) (by omega))
  · omega
  exact Nat.le_refl _

/-- Reaching cut h means there are h successive marked rows, the last
    of which can pass its mark to the specified row at that cut. -/
def reach (D : Family) (B : Marks) (k : Nat) : Nat → Row → Prop
  | 0, _ => True
  | h+1, u => ∃ t, D t ∧ Le k t u ∧ u h<t (h+1) ∧ B t h ∧ reach D B k h t

/-- Exactly k marked rows would give a forbidden chain. -/
def Clear (D : Family) (B : Marks) (k : Nat) :=
  ∀ t, D t → reach D B k (k-1) t → ¬ B t (k-1)

theorem extend (d : D t) (a : Asc k t) (l : h+1<k)
    (e : reach D B k h t) (m : B t h) : reach D B k (h+1) t :=
  ⟨t,d,fun _ _=>Nat.le_refl _,a _ _ (by omega) l,m,e⟩

theorem best (D : Family) (B : Marks) (k : Nat) (t : Row) (n : Nat) :
    ∃ i, i≤n ∧ reach D B k i t ∧ ∀ j, j≤n → reach D B k j t → j≤i := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,trivial,fun _ h _=>h⟩
  | succ n ih =>
    by_cases e : reach D B k (n+1) t
    · exact ⟨_,Nat.le_refl _,e,fun _ h _=>h⟩
    obtain ⟨i,l,r,m⟩ := ih
    refine ⟨i,by omega,r,?_⟩
    intro j b q
    have u : j≠n+1 := by intro u;subst j;exact e q
    exact m j (by omega) q

def pick (D : Family) (B : Marks) (k : Nat) (t : Row) :=
  Classical.choose (best D B k t (k-1))

theorem picks (D : Family) (B : Marks) (k : Nat) (t : Row) :
    pick D B k t ≤ k-1 ∧ reach D B k (pick D B k t) t ∧
    ∀ j, j≤k-1 → reach D B k j t → j≤pick D B k t :=
  Classical.choose_spec (best D B k t (k-1))

theorem safe (cl : Clear D B k) (pk : 0<k) (d : D t) (a : Asc k t) :
    pick D B k t<k ∧ ¬ B t (pick D B k t) := by
  obtain ⟨l,r,m⟩ := picks D B k t
  refine ⟨by omega,?_⟩
  intro marked
  by_cases e : pick D B k t=k-1
  · rw [e] at r marked
    exact cl t d r marked
  have := m _ (by show pick D B k t+1≤k-1;omega)
    (extend d a (by omega) r marked)
  omega

def digit (D : Family) (B : Marks) (k : Nat) (t : Row) (i : Nat) :=
  pick D B k (face t i)

theorem digit_lt (pk : 0<k) (D : Family) (B : Marks) (t : Row) (i : Nat) :
    digit D B k t i<k := Nat.lt_of_le_of_lt (picks D B k (face t i)).1 (by omega)
/-- A rise between two faces can land only between their deletion indices. -/
theorem rise (a : Asc (k+1) t) (ij : i<j) (jk : j≤k)
    (hi : digit D B k t i<digit D B k t j) :
    i<digit D B k t j ∧ digit D B k t j≤j := by
  obtain ⟨z,good,_⟩ := picks D B k (face t j)
  have top := (picks D B k (face t i)).2.2
  unfold digit at *
  cases e : pick D B k (face t j) with
  | zero => omega
  | succ h =>
    rw [e] at good
    obtain ⟨s,d,w,c,b,r⟩ := good
    have eq : face t i h ≠ face t j h := by
      intro f
      have w' : Le k s (face t i) :=
        fun l u=>Nat.le_trans (w l u) (face_le a ij jk l u)
      have pr : reach D B k (h+1) (face t i) := ⟨s,d,w',by rwa [f],b,r⟩
      have := top _ (by show h+1≤k-1;omega) pr
      omega
    unfold face at eq
    split at eq <;> split at eq <;> omega

/-- A rise to the step itself must persist for one more deletion. -/
theorem persist (a : Asc (k+1) t) (ij : i<j) (jk : j<k)
    (hi : digit D B k t i<j) (hj : digit D B k t j=j) :
    j ≤ digit D B k t (j+1) := by
  cases j with
  | zero => omega
  | succ h =>
    unfold digit at *
    have good := (picks D B k (face t (h+1))).2.1
    rw [hj] at good
    obtain ⟨s,d,w,c,b,r⟩ := good
    have q : s (h+1) ≤ t (h+1) := by
      apply Nat.le_of_not_lt
      intro l
      have w' : Le k s (face t i) :=
        fun p u=>Nat.le_trans (w p u) (face_le a ij (by omega) p u)
      have hold : face t i h < s (h+1) := by
        unfold face;rw [if_neg (by omega)];exact l
      have pr : reach D B k (h+1) (face t i) := ⟨s,d,w',hold,b,r⟩
      exact Nat.not_le_of_gt hi ((picks _ _ _ _).2.2 _ (by omega) pr)
    have w' : Le k s (face t (h+1+1)) := by
      intro p u
      have z := w p u
      unfold face at *
      by_cases g : p=h+1
      · subst p;rw [if_pos (by omega)];exact q
      split at z <;> split <;> first | exact z | omega
    apply (picks _ _ _ _).2.2 _ (by omega)
    refine ⟨s,d,w',?_,b,r⟩
    unfold face at *
    rw [if_pos (by omega)] at c ⊢
    exact c

end
end OrderedChoice

namespace OrderedChoice
noncomputable section
open Classical
variable {k i j l h r p q s b a : Nat} {t u v x : Row} {B : Marks} {D : Family}

def jump (h : Row) (i : Nat) := if h i<i then h i else h i+1

theorem jump_face (k : Nat) (D : Family) (B : Marks) (t : Row) (i : Nat) :
    t (jump (digit D B k t) i)=face t i (pick D B k (face t i)) := by
  unfold jump digit face
  split <;> rfl

structure Rule (k : Nat) (h : Row) : Prop where
  bound : ∀ i, i≤k → h i<k
  rise : ∀ i j, i<j → j≤k → h i<h j → i<h j ∧ h j≤j
  next : ∀ i j, i<j → j<k → h i<j → h j=j → j≤h (j+1)

theorem rule (D : Family) (B : Marks) (pk : 0<k) (a : Asc (k+1) t) :
    Rule k (digit D B k t) :=
  ⟨fun i _=>digit_lt pk D B t i,fun _ _ =>rise a,fun _ _ =>persist a⟩

variable {H : Row}

theorem Rule.step (g : Rule k H) (i : Nat) (b : i≤k) :
    jump H i≤k ∧ jump H i≠i := by
  have := g.bound i b
  unfold jump;split <;> omega

theorem Rule.floor (g : Rule k H) (ab : a<b) (bk : b≤k)
    (l : H b≤a) : H b≤jump H a := by
  have s : H b≤H a := by
    apply Nat.le_of_not_lt;intro f
    have := (g.rise _ _ ab bk f).1;omega
  unfold jump;split <;> omega

theorem Rule.roof (g : Rule k H) (ab : a<b) (bk : b≤k) (l : H b≤a)
    (u : jump H (H b)<b) : jump H a≠b := by
  intro e
  unfold jump at e u
  have w : H a+1=b := by split at e <;> omega
  have h : H (H b)+1<b := by
    split at u <;> omega
  have p : H b<a := by
    by_cases c : H b=a
    · rw [c] at h;omega
    omega
  have d := g.rise (H b) a p (by omega) (by omega)
  have s := g.next (H b) a p (by omega) (by omega) (by omega)
  rw [show a+1=b by omega] at s;omega

theorem Rule.pair (g : Rule k H) (V : Nat → Prop)
    (s : ∃ i,V i) (b : ∀ i,V i → i≤k) (f : ∀ i,V i → V (jump H i)) :
    ∃ i, V i ∧ jump H (jump H i)=i := by
  suffices ∀ n, n≤k → ∀ W : Nat → Prop, (∃ i,W i) → (∀ i,W i → i≤n) →
      (∀ i,W i → W (jump H i)) → ∃ i,W i ∧ jump H (jump H i)=i from
    this k (Nat.le_refl _) V s b f
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro nk W non top next
    by_cases last : W n
    · have l := next n last
      have q := top _ l
      have v := (g.step n nk).2
      have qn : H n<n := by unfold jump at q;split at q <;> omega
      have eql : jump H n=H n := if_pos qn
      rw [eql] at l
      by_cases e : jump H (H n)=n
      · exact ⟨n,last,by rw [eql,e]⟩
      have u := top _ (next _ l)
      let A := fun i => W i ∧ H n≤i ∧ i<n
      have go : ∀ i, A i → A (jump H i) := by
        intro i h
        have y := next _ h.1
        have m := g.roof h.2.2 nk h.2.1 (by omega)
        have := top _ y
        exact ⟨y,g.floor h.2.2 nk h.2.1,by omega⟩
      obtain ⟨i,w,z⟩ := ih (n-1) (by omega) (by omega) A
        ⟨H n,l,Nat.le_refl _,qn⟩ (fun _ h => by have := h.2.2;omega) go
      exact ⟨i,w.1,z⟩
    obtain ⟨i,w⟩ := non
    have sl (j) (p : W j) : j<n := by
      have := top j p
      have h : j≠n := by intro e;rw [e] at p;exact last p
      omega
    have := sl i w
    exact ih (n-1) (by omega) (by omega) W ⟨i,w⟩
      (fun j p => by have := sl j p;omega) next

#print axioms Rule.pair
end
end OrderedChoice

namespace OrderedChoice
noncomputable section
open Classical
variable {k i j l h r p q s b a : Nat} {t u v x : Row} {B : Marks} {D : Family}

abbrev Gates := Nat → Bool → Bool

def Reverses (k : Nat) (G : Gates) := ∀ i,i≤k → ∀ x y, x≤y → G i y≤G i x

theorem two (G : Gates) (a : Reverses k G) (p : i≤k) (q : j≤k) :
    G i (G j (G i (G j false)))=G i (G j false) := by
  have mono (x y : Bool) (c : x≤y) : G i (G j x) ≤ G i (G j y) :=
    a i p _ _ (a j q _ _ c)
  have h := mono _ _ (Bool.false_le (G i (G j false)))
  cases eq : G i (G j false) with
  | false => exact eq
  | true =>
    rw [eq] at h
    exact Bool.le_antisymm (Bool.le_true _) h

def seed (f : Row) (G : Gates) (i : Nat) : Bool :=
  if i<f i then G i (G (f i) false) else G i (G (f i) (G i false))

def iter (f : Row) (G : Gates) : Nat → Nat → Bool
  | 0, i => seed f G i
  | n+1,i => G i (iter f G n (f i))

variable {G : Gates} {H : Row}

theorem Rule.initial (g : Rule k H) (a : Reverses k G)
    (b : i≤k) (p : jump H (jump H i)=i) :
    G i (seed (jump H) G (jump H i))=seed (jump H) G i := by
  have s := g.step i b
  unfold seed
  rw [p]
  by_cases h : i<jump H i
  · rw [if_neg (by omega),if_pos h]
    exact two G a b s.1
  rw [if_pos (by omega),if_neg h]

theorem Rule.rest (g : Rule k H) (a : Reverses k G) (n : Nat)
    (b : i≤k) (p : jump H (jump H i)=i) :
    iter (jump H) G n i=seed (jump H) G i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [iter, ih (g.step i b).1 (by rw [p])]
    exact g.initial a b p

def Holds (f : Row) (G : Gates) (i : Nat) (v : Bool) :=
  ∃ m,∀ n, m≤n → iter f G n i=v

theorem Rule.stable (g : Rule k H) (a : Reverses k G) (b : i≤k) :
    ∃ v, Holds (jump H) G i v := by
  apply Classical.byContradiction
  intro bad
  let V := fun j => j≤k ∧ ¬∃ v,Holds (jump H) G j v
  have next (j) (c : V j) : V (jump H j) := by
    refine ⟨(g.step j c.1).1,?_⟩
    rintro ⟨w,m,z⟩
    apply c.2
    refine ⟨G j w,m+1,?_⟩
    rintro (_|n) l
    · omega
    rw [iter,z n (by omega)]
  obtain ⟨j,c,l⟩ := g.pair V ⟨i,b,bad⟩ (fun _ t=>t.1) next
  exact c.2 ⟨seed (jump H) G j,0,fun n _=>g.rest a n c.1 l⟩

theorem Rule.solve (g : Rule k H) (a : Reverses k G) :
    ∃ x : Nat → Bool, ∀ i,i≤k → x i=G i (x (jump H i)) := by
  let x := fun i => if p : i≤k then Classical.choose (g.stable a p) else false
  have ok (i) (p : i≤k) : Holds (jump H) G i (x i) := by
    unfold x; rw [dif_pos p]
    exact Classical.choose_spec (g.stable a p)
  refine ⟨x,?_⟩
  intro i p
  obtain ⟨b,u⟩ := ok i p
  obtain ⟨c,v⟩ := ok (jump H i) (g.step i p).1
  have h := u (b+c+1) (by omega)
  rw [iter,v (b+c) (by omega)] at h
  exact h.symm

#print axioms Rule.solve
end
end OrderedChoice

namespace OrderedChoice
noncomputable section
open Classical
variable {k i j l h r p q s b a : Nat} {t u v x : Row} {B : Marks} {D : Family}

/-- A possible indicator at cut j, using the block number s.
    Warm means it holds for at least one s, Hot that it holds for all s. -/
abbrev Light := Row → Nat → Nat → Prop
def Warm (L : Light) (t : Row) (j : Nat) :=
  j=0 ∨ ∃ s,t (j-1)≤s ∧ s<t j ∧ L t j s

def Hot (L : Light) (t : Row) (j : Nat) :=
  ∀ s,t (j-1)≤s → s<t j → L t j s

structure Lamp (D : Family) (B : Marks) (k : Nat) (L : Light) : Prop where
  keep : ∀ t,D t → ∀ j,j+1<k → B t j → Warm L t j → Hot L t (j+1)
  stop : ∀ t,D t → B t (k-1) → ¬ Warm L t (k-1)
  pass : ∀ t u,D t → D u → Le k t u → ∀ j,0<j → j<k →
         u (j-1)<t j → Hot L t j → Warm L u j

variable {L : Light}

theorem Lamp.toWarm (g : Lamp D B k L) (d : D t)
    (u : j<k) (p : reach D B k j t) : Warm L t j := by
  induction j generalizing t with
  | zero => exact .inl rfl
  | succ j ih =>
    obtain ⟨v,e,f,w,b,r⟩ := p
    exact g.pass v t e d f _ (by omega) u w (g.keep v e _ u b (ih e (by omega) r))

theorem Lamp.clear (g : Lamp D B k L) (pos : 0<k) : Clear D B k :=
  fun t d r b => g.stop t d b (g.toWarm d (by omega) r)

theorem Lamp.safe (g : Lamp D B k L) (pos : 0<k) (a : Asc k t) (d : D t) :
    pick D B k t<k ∧ ¬ B t (pick D B k t) :=
  OrderedChoice.safe (g.clear pos) pos d a

theorem solution (D : Family) (B : Marks) (pos : 0<k)
    (a : Asc (k+1) t) (G : Gates) (f : Reverses k G) :
    ∃ x : Nat → Bool,∀ i, i≤k → x i=G i (x (jump (digit D B k t) i)) :=
  (rule D B pos a).solve f

theorem selection (pos : 0<k) (c : Clear D B k) :
    ∃ sel : Row → Nat,
      (∀ t,D t → Asc k t → sel t<k ∧ ¬B t (sel t)) ∧
      ∀ t, Asc (k+1) t → ∃ f : Row,
         (∀ i,i≤k → f i≤k ∧ f i≠i ∧ t (f i)=face t i (sel (face t i))) ∧
         (∀ V : Nat → Prop, (∃ i,V i) → (∀ i,V i → i≤k) →
             (∀ i,V i → V (f i)) → ∃ i,V i ∧ f (f i)=i) ∧
         (∀ G,Reverses k G → ∃ x : Nat → Bool,∀ i,i≤k → x i=G i (x (f i))) := by
  refine ⟨pick D B k,fun _ d a=>safe c pos d a,?_⟩
  intro t a
  have g := rule D B pos a
  refine ⟨jump (digit D B k t),?_,g.pair,fun _ =>g.solve⟩
  intro i b
  exact ⟨(g.step i b).1,(g.step i b).2,jump_face _ _ _ _ _⟩

#print axioms selection
#print axioms Lamp.clear
end
end OrderedChoice

namespace OrderedChoice
noncomputable section
open Classical
variable {k i j l h r p q s b a : Nat} {t u v x : Row} {B : Marks} {D : Family}

variable {g : Nat}
def Far (k g : Nat) (t u : Row) := ∀ i,i<k → t i+g≤u i

def skip (D : Family) (B : Marks) (k g : Nat) : Nat → Row → Prop
  | 0, _ => True
  | h+1,u => ∃ t,D t ∧ Far k g t u ∧ u h<t (h+1) ∧ B t h ∧ skip D B k g h t

def SpacedClear (D : Family) (B : Marks) (k g : Nat) :=
  ∀ t,D t → skip D B k g (k-1) t → ¬B t (k-1)

def live (D : Family) (B : Marks) (k g h : Nat) (t : Row) :=
  D t ∧ B t h ∧ skip D B k g h t

def Diag (k g h : Nat) (t u : Row) :=
  t (h+1)=u (h+1) ∧ ∀ i,i<k → i≠h+1 → t i+g≤u i

def Near (k g h : Nat) (t u : Row) :=
  t (h+1)+g≤u (h+1) ∧ ∀ i,i<k → i≠h+1 → t i=u i

def ready (D : Family) (B : Marks) (k g h : Nat) (u : Row) :=
  live D B k g h u ∧ ∃ t, live D B k g h t ∧ Diag k g h t u

def possible (D : Family) (B : Marks) (k g h : Nat) (v : Row) :=
  D v ∧ ∃ u,ready D B k g h u ∧ Le k u v ∧ v h<u (h+1)

def first (D : Family) (B : Marks) (k g h : Nat) (u : Row) :=
  live D B k g h u ∧ ¬∃ t,live D B k g h t ∧ Diag k g h t u

def second (D : Family) (B : Marks) (k g h : Nat) (v : Row) :=
  possible D B k g h v ∧ ¬∃ t,possible D B k g h t ∧ Near k g h t v

def kept (D : Family) (B : Marks) (k g : Nat) (t : Row) :=
  D t ∧ ∀ h,h+1<k → ¬first D B k g h t ∧ ¬second D B k g h t

theorem restore (a : h+1<k) (p : kept D B k g v) (m : possible D B k g h v) :
    skip D B k g (h+1) v := by
  have t : ∃ t,possible D B k g h t ∧ Near k g h t v :=
    Classical.byContradiction (fun w=>(p.2 h a).2 ⟨m,w⟩)
  obtain ⟨t,⟨_,u,⟨_,s,⟨d,b,f⟩,e,gap⟩,le,z⟩,l,eq⟩ := t
  refine ⟨s,d,?_,?_,b,f⟩
  · intro i c
    have := le i c
    by_cases y : i=h+1
    · subst i;omega
    have := gap i c y
    rw [←eq i c y]
    exact Nat.le_trans (gap i c y) (le i c)
  rw [←eq h (by omega) (by omega),e];exact z

theorem upgrade (p : kept D B k g t) (e : h<k)
    (a : reach (kept D B k g) B k h t) : skip D B k g h t := by
  induction h generalizing t with
  | zero => trivial
  | succ h ih =>
    obtain ⟨u,v,l,z,b,r⟩ := a
    have w : live D B k g h u := ⟨v.1,b,ih v (by omega) r⟩
    have f : ready D B k g h u :=
      ⟨w,Classical.byContradiction (fun n=>(v.2 h e).1 ⟨w,n⟩)⟩
    exact restore e p ⟨p.1,u,f,l,z⟩

theorem thin (a : SpacedClear D B k g) (b : 0<k) :
    Clear (kept D B k g) B k :=
  fun t h p => a t h.1 (upgrade h (by omega) p)

#print axioms thin

end
end OrderedChoice

namespace OrderedChoice
noncomputable section
open Classical
variable {k i j l h r p q s b a : Nat} {t u v x : Row} {B : Marks} {D : Family}

variable {g n a b : Nat}

def Bounded (k r : Nat) (t : Row) := ∀ i,i<k → t i<r

def encode (r : Nat) (t : Row) : Nat → Nat
  | 0 => 0
  | n+1 => t n+r*encode r t n

theorem encode_bound (m : Bounded n r t) : encode r t n < r^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    have w := ih (fun i p =>m i (by omega))
    have v := Nat.mul_le_mul_left r w
    rw [Nat.mul_succ] at v
    rw [encode,Nat.pow_succ,Nat.mul_comm (r^n)]
    have := m n (by omega);omega

theorem two_eq {x y u v : Nat} (a : x<r) (b : y<r) (e : x+r*u=y+r*v) :
    x=y ∧ u=v := by
  have z : u=v := by
    rcases Nat.lt_trichotomy u v with h|h|h
    · have l := Nat.mul_le_mul_left r h
      rw [Nat.mul_succ] at l;omega
    · exact h
    have l := Nat.mul_le_mul_left r h
    rw [Nat.mul_succ] at l;omega
  rw [z] at e;omega

theorem encode_one (m : Bounded n r t) (l : Bounded n r u)
    (c : encode r t n=encode r u n) : ∀ i,i<n → t i=u i := by
  induction n with
  | zero => intro i h;omega
  | succ n ih =>
    rw [encode,encode] at c
    obtain ⟨a,b⟩ := two_eq (m n (by omega)) (l n (by omega)) c
    intro i h
    rcases Nat.eq_or_lt_of_le (show i≤n by omega) with e|e
    · exact e ▸ a
    exact ih (fun j p=>m j (by omega)) (fun j p=>l j (by omega)) b i e

def base (h : Nat) (t : Row) (i : Nat) :=
  if i=h then t (h+1) else t (i+1)-t 0

theorem base_bd (m : Bounded k r t) (a : h+1<k) :
    Bounded (k-1) r (base h t) := by
  intro i b
  have := m (i+1) (by omega)
  have := m _ a
  unfold base;split <;> omega

theorem face_bd (m : Bounded k r t) (a : h+1<k) :
    Bounded (k-1) r (face t (h+1)) := by
  intro i b
  unfold face;split <;> apply m <;> omega

theorem away (low : a<b) (v : a%g=b%g) : a+g≤b := by
  have x := Nat.mod_add_div a g
  have y := Nat.mod_add_div b g
  have z : a/g<b/g := by
    apply Nat.lt_of_not_ge
    intro p
    have := Nat.mul_le_mul_left g p;omega
  have w := Nat.mul_le_mul_left g z
  rw [Nat.mul_succ] at w
  omega

theorem diag_code (m : Bounded k r t) (l : Bounded k r u)
    (a : h+1<k) (s : Asc k t) (v : Asc k u)
    (eq : encode r (base h t) (k-1) = encode r (base h u) (k-1)) :
    t (h+1)=u (h+1) ∧
    ∀ i, i<k → i≠h+1 → t i+u 0=u i+t 0 := by
  have z := encode_one (base_bd m a) (base_bd l a) eq
  have y := z h (by omega)
  simp [base] at y
  refine ⟨y,?_⟩
  rintro (_|i) b ne
  · omega
  have w := z i (by omega)
  simp [base,show i≠h by omega] at w
  have := s 0 (i+1) (by omega) b
  have := v 0 (i+1) (by omega) b
  omega

theorem near_code (m : Bounded k r t) (l : Bounded k r u)
    (a : h+1<k)
    (eq : encode r (face t (h+1)) (k-1) = encode r (face u (h+1)) (k-1))
    (i : Nat) (b : i<k) (ne : i≠h+1) : t i=u i := by
  have z := encode_one (face_bd m a) (face_bd l a) eq
  by_cases p : i<h+1
  · simpa [face,p] using z i (by omega)
  have w := z (i-1) (by omega)
  rwa [face,face,if_neg (by omega),if_neg (by omega),Nat.sub_add_cancel (by omega)] at w

theorem unique_first (m : Bounded k r t) (l : Bounded k r u)
    (a : h+1<k) (s : Asc k t) (v : Asc k u)
    (x : first D B k g h t) (y : first D B k g h u)
    (e : t 0%g=u 0%g)
    (eq : encode r (base h t) (k-1)=encode r (base h u) (k-1)) :
    ∀ i, i<k → t i=u i := by
  obtain ⟨z,w⟩ := diag_code m l a s v eq
  rcases Nat.lt_trichotomy (t 0) (u 0) with low|same|high
  · have gap := away low e
    exact False.elim (y.2 ⟨t,x.1,z,fun i b ne=>by have := w i b ne;omega⟩)
  · intro i b
    by_cases c : i=h+1
    · subst i;exact z
    have := w i b c;omega
  have gap := away high e.symm
  exact False.elim (x.2 ⟨u,y.1,z.symm,fun i b ne=>by have := w i b ne;omega⟩)

theorem unique_second (m : Bounded k r t) (l : Bounded k r u)
    (a : h+1<k) (x : second D B k g h t) (y : second D B k g h u)
    (e : t (h+1)%g=u (h+1)%g)
    (eq : encode r (face t (h+1)) (k-1)=encode r (face u (h+1)) (k-1)) :
    ∀ i, i<k → t i=u i := by
  have w := near_code m l a eq
  rcases Nat.lt_trichotomy (t (h+1)) (u (h+1)) with low|same|high
  · exact False.elim (y.2 ⟨t,x.1,away low e,w⟩)
  · intro i b
    by_cases c : i=h+1
    · subst i;exact same
    exact w i b c
  exact False.elim (x.2 ⟨u,y.1,away high e.symm,fun i b h=>(w i b h).symm⟩)

def Cert (D : Family) (B : Marks) (k r g : Nat) (t : Row) (a : Nat) :=
  ∃ h,h+1<k ∧
     (first D B k g h t ∧
        a=h+(k-1)*(0+2*(t 0%g+g*encode r (base h t) (k-1))) ∨
      second D B k g h t ∧
        a=h+(k-1)*(1+2*(t (h+1)%g+g*encode r (face t (h+1)) (k-1))))

theorem ticket (d : D t) (lost : ¬kept D B k g t) (r : Nat) :
    ∃ a, Cert D B k r g t a := by
  apply Classical.byContradiction
  intro no
  apply lost
  refine ⟨d,?_⟩
  intro h v
  exact ⟨fun x=>no ⟨_,h,v,.inl ⟨x,rfl⟩⟩,fun x=>no ⟨_,h,v,.inr ⟨x,rfl⟩⟩⟩

theorem small_code {a b v w : Nat} (p : a<k) (q : b<2) (z : v<g)
    (y : w<r) : a+k*(b+2*(v+g*w))<k*(2*(g*r)) := by
  have x := Nat.mul_le_mul_left g y
  rw [Nat.mul_succ] at x
  have e := Nat.mul_le_mul_left k (show b+2*(v+g*w)<2*(g*r) by omega)
  rw [Nat.mul_succ] at e;omega

theorem cert_bound (m : Bounded k r t) (p : 0<g) (c : Cert D B k r g t a) :
    a < (k-1)*(2*(g*r^(k-1))) := by
  obtain ⟨h,l,⟨_,rfl⟩|⟨_,rfl⟩⟩ := c
  · exact small_code (by omega) (by omega) (Nat.mod_lt _ p) (encode_bound (base_bd m l))
  exact small_code (by omega) (by omega) (Nat.mod_lt _ p) (encode_bound (face_bd m l))

theorem cert_one (m : Bounded k r t) (l : Bounded k r u)
    (s : Asc k t) (v : Asc k u) (p : 0<g)
    (x : Cert D B k r g t a) (y : Cert D B k r g u a) :
    ∀ i,i<k → t i=u i := by
  obtain ⟨h,b,⟨f,c⟩|⟨f,c⟩⟩ := x <;> obtain ⟨j,z,⟨y,e⟩|⟨y,e⟩⟩ := y <;>
    obtain ⟨rfl,d⟩ := two_eq (show h<k-1 by omega) (show j<k-1 by omega) (c.symm.trans e)
  · obtain ⟨_,w⟩ := two_eq (by omega) (by omega) d
    obtain ⟨r,q⟩ := two_eq (Nat.mod_lt _ p) (Nat.mod_lt _ p) w
    exact unique_first m l b s v f y r q
  · omega
  · omega
  obtain ⟨_,w⟩ := two_eq (by omega) (by omega) d
  obtain ⟨r,q⟩ := two_eq (Nat.mod_lt _ p) (Nat.mod_lt _ p) w
  exact unique_second m l b f y r q

#print axioms cert_bound
#print axioms cert_one
end
end OrderedChoice

namespace OrderedChoice
noncomputable section
open Classical
variable {k i j l h r p q s b a : Nat} {t u v x : Row} {B : Marks} {D : Family}

def Wide (k r : Nat) (t : Row) :=
  Bounded k r t ∧ ∀ i, i+1<k → t i+2≤t (i+1)

def Cross (k : Nat) (t u : Row) :=
  (∀ i,i<k → t i<u i) ∧ (∀ i,i+1<k → u i<t (i+1))

def liftRow (k : Nat) (t u : Row) (p i : Nat) :=
  if i<k ∧ k≤i+p then u i-(k-p) else t i+p

theorem lift_first (k : Nat) (t u : Row) : liftRow k t u 0=t := by
  funext i;unfold liftRow;rw [if_neg (by omega),Nat.add_zero]

theorem lift_last (k : Nat) (t u : Row) (i : Nat) (b : i<k) :
    liftRow k t u k i=u i := by
  unfold liftRow;rw [if_pos (by omega)];omega

theorem lift_band (g : Far k k t u) (p : Nat) (pk : p≤k) (i : Nat) (b : i<k) :
    t i+p≤liftRow k t u p i ∧ liftRow k t u p i+(k-p)≤u i := by
  have := g i b;unfold liftRow;split <;> omega

theorem lift_wide (m : Wide k r t) (l : Wide k r u)
    (g : Far k k t u) (p : Nat) (pk : p≤k) :
    Wide k r (liftRow k t u p) := by
  constructor
  · intro i b
    have := (lift_band g p pk i b).2
    have := l.1 i b;omega
  intro i b
  have := m.2 i b
  have := l.2 i b
  have := g i (by omega)
  have := g (i+1) b
  unfold liftRow;split <;> split <;> omega

theorem lift_cross (m : Wide k r t) (l : Wide k r u)
    (g : Far k k t u) (p : Nat) (pk : p<k) :
    Cross k (liftRow k t u p) (liftRow k t u (p+1)) := by
  constructor
  · intro i b
    have := g i b
    unfold liftRow;split <;> split <;> omega
  intro i b
  have := m.2 i b
  have := l.2 i b
  have := g i (by omega)
  have := g (i+1) b
  unfold liftRow;split <;> split <;> omega

/-- Some (Y), respectively all (L), of the available rows at t are ahead.
    A witness for each intermediate tuple guarantees L implies Y. -/
structure Relay (k r : Nat) (B : Marks) (L Y : Light) : Prop where
  keep : ∀ t,Wide k r t → ∀ j,j+1<k → B t j → Warm L t j → Hot Y t (j+1)
  stop : ∀ t,Wide k r t → B t (k-1) → ¬ Warm L t (k-1)
  full : ∀ t,Wide k r t → ∀ j s,0<j → j<k → t (j-1)≤s → s<t j → L t j s → Y t j s
  pass : ∀ t u,Wide k r t → Wide k r u → Cross k t u → ∀ j s,
         0<j → j<k → u (j-1)≤s → s<t j → Y t j s → L u j s

variable {L Y : Light}

theorem Relay.over (g : Relay k r B L Y) (m : Wide k r t) (l : Wide k r u)
    (f : Far k k t u) (a : 0<j) (b : j<k) (c : u (j-1)<t j)
    (hot : Hot Y t j) : Warm L u j := by
  let Z := fun p=>liftRow k t u p
  let s := u (j-1)
  have sl (p) (q : p≤k) : Z p (j-1)≤s := by
    have := (lift_band f p q (j-1) (by omega)).2
    unfold Z s;omega
  have sr (p) (q : p≤k) : s<Z p j := by
    have := (lift_band f p q j b).1
    unfold Z s;omega
  have go (p) (q : p<k) : Y (Z p) j s := by
    induction p with
    | zero =>
      have v := sl 0 (by omega)
      rw [show Z 0=t from lift_first _ _ _] at v ⊢
      exact hot _ v c
    | succ p ih =>
      have n := lift_wide m l f (p+1) (by omega)
      apply g.full _ n _ _ a b (sl _ (by omega)) (sr _ (by omega))
      exact g.pass _ _ (lift_wide m l f p (by omega)) n
        (lift_cross m l f p (by omega)) _ _ a b (sl _ (by omega))
        (sr _ (by omega)) (ih (by omega))
  have e : Cross k (Z (k-1)) u := by
    have x := lift_cross m l f (k-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at x
    constructor
    · intro i y;rw [←lift_last k t u i y];exact x.1 i y
    intro i y
    have w := x.2 i y
    rwa [lift_last k t u i (by omega)] at w
  have last := sr k (by omega)
  rw [show Z k j=u j from lift_last _ _ _ _ b] at last
  exact .inr ⟨s,Nat.le_refl _,last,
    g.pass _ _ (lift_wide m l f (k-1) (by omega)) l e _ _ a b
      (Nat.le_refl _) (sr _ (by omega)) (go _ (by omega))⟩

theorem Relay.warm (g : Relay k r B L Y) (m : Wide k r t) (b : j<k)
    (e : skip (Wide k r) B k k j t) : Warm L t j := by
  induction j generalizing t with
  | zero => exact .inl rfl
  | succ j ih =>
    obtain ⟨u,l,f,z,h,w⟩ := e
    exact g.over l m f (by omega) b z (g.keep u l j b h (ih l (by omega) w))

theorem Relay.spaced (g : Relay k r B L Y) (p : 0<k) : SpacedClear (Wide k r) B k k :=
  fun t m e b => g.stop t m b (g.warm m (by omega) e)

theorem Relay.clear (g : Relay k r B L Y) (p : 0<k) :
    Clear (kept (Wide k r) B k k) B k :=
  thin (g.spaced p) p

theorem Relay.safe (g : Relay k r B L Y) (p : 0<k) (a : Asc k t)
    (d : kept (Wide k r) B k k t) :
    let i := pick (kept (Wide k r) B k k) B k t
    i<k ∧ ¬B t i :=
  OrderedChoice.safe (g.clear p) p d a

#print axioms Relay.clear
#print axioms Relay.safe
end
end OrderedChoice
