import Cylinders

/-
Cyclic scores on a three-dimensional cube. See 少坐标限制与循环分界.md.
Main statements: Boxes.score_bound, Boxes.score_sharp.
The example is for the local hypotheses alone, without a common order.
-/

/- Monotone crossings and the upper bound -/
namespace Boxes
noncomputable section
open Classical

abbrev Score := Nat → Nat → Int
variable {F G H : Score} {n h a b c a₀ b₀ c₀ a₁ b₁ c₁ : Nat}

def Band (h : Nat) (F : Score) (b c : Nat) :=
  F b c ≤ (b:Int) ∧ (b:Int)<F b c+h

def Rise (F : Score) (b c : Nat) := F b c<F (b+1) c

def Active (n : Nat) (F : Score) (c : Nat) :=
  ∃ b, b+1<n ∧ Rise F b c

def Guard (n : Nat) (F G : Score) :=
  ∀ c, c<n → Active n F c → ∀ a, a+1<n → G c (a+1)≤G c a

def NoCycle (n : Nat) (F G H : Score) :=
  ∀ a b c, a+1<n → b+1<n → c+1<n → Rise F b c → Rise G c a → ¬Rise H a b

theorem first {p : Nat → Prop} (ab : a≤b) (pb : p b) :
    ∃ j, a≤j ∧ j≤b ∧ p j ∧ ∀ t, a≤t → t<j → ¬p t := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases e : ∃ t, a≤t ∧ t<b ∧ p t
    · obtain ⟨t,u,v,w⟩ := e
      obtain ⟨j,r,s,k,g⟩ := ih t v u w
      exact ⟨j,r,by omega,k,g⟩
    exact ⟨b,ab,Nat.le_refl _,pb,fun t x y z => e ⟨t,x,y,z⟩⟩

theorem down {g : Nat → Int} (ab : a≤b) (bn : b<n)
    (d : ∀ i, i+1<n → g (i+1)≤g i) : g b≤g a := by
  induction b with
  | zero => have : a=0 := by omega
            simp [this]
  | succ b ih =>
    by_cases w : a=b+1
    · simp [w]
    exact Int.le_trans (d b bn) (ih (by omega) (by omega))

theorem becomes_active (p : 1≤h) (gap : b₀+h≤b₁) (u : b₁<n)
    (l : Band h F b₀ c) (r : Band h F b₁ c) : Active n F c := by
  apply Classical.byContradiction
  intro no
  have d (i) (e : i+1<n) : F (i+1) c≤F i c :=
    Int.le_of_not_gt (fun g => no ⟨i,e,g⟩)
  have := down (a:=b₀) (by omega) u d
  unfold Band at l r;omega

def Segment (a b i : Nat) := a≤i ∧ i<b
def Inc (f : Nat → Nat) (a b c d : Nat) :=
  (∀ i, Segment a b i → Segment c d (f i)) ∧
  (∀ i j, Segment a b i → Segment a b j → i≤j → f i≤f j)

theorem Inc.comp {d e k : Nat} {f g : Nat → Nat} (u : Inc f a b c d)
    (v : Inc g c d e k) : Inc (g ∘ f) a b e k :=
  ⟨fun _ hi => v.1 _ (u.1 _ hi),
    fun _ _ hi hj p => v.2 _ _ (u.1 _ hi) (u.1 _ hj) (u.2 _ _ hi hj p)⟩

theorem Inc.fixed {f : Nat → Nat} (u : Inc f a b a b) (p : a<b) :
    ∃ x, Segment a b x ∧ f x=x := by
  have e := u.1 (b-1) ⟨by omega,by omega⟩
  obtain ⟨x,l,r,bx,t⟩ := first (p:=fun x => f x≤x)
    (a:=a) (b:=b-1) (by omega) (by unfold Segment at e;omega)
  have w : Segment a b x := ⟨l,by omega⟩
  have k := u.1 _ w
  have z := u.2 _ _ k w bx
  have : ¬f x<x := fun h => t _ k.1 h z
  exact ⟨x,w,by omega⟩

def Cross (F : Score) (b₀ b₁ c i : Nat) :=
  Segment b₀ b₁ i ∧ F i c ≤ (b₀:Int) ∧ (b₀:Int)<F (i+1) c ∧
    ∀ j, b₀≤j → j≤i → F j c ≤ (b₀:Int)

theorem Cross.rise {i : Nat} (v : Cross F b₀ b₁ c i) : Rise F i c :=
  Int.lt_of_le_of_lt v.2.1 v.2.2.1

theorem cross_exists (g : Guard n H F) (lb : Active n H b₀) (rb : Active n H b₁)
    (p : 1≤h) (gap : b₀+h≤b₁) (u : b₁<n) (v : c₁<n)
    (l : Band h F b₀ c₀) (r : Band h F b₁ c₁) (w : Segment c₀ c₁ c) :
    ∃ i, Cross F b₀ b₁ c i := by
  have x : F b₀ c ≤ (b₀:Int) :=
    Int.le_trans (down w.1 (Nat.lt_trans w.2 v) (g b₀ (by omega) lb)) l.1
  have y := down (Nat.le_of_lt w.2) v (g b₁ u rb)
  have e : (b₀:Int)<F b₁ c := by unfold Band at r;omega
  obtain ⟨j,a,b,z,t⟩ := first (p:=fun i => (b₀:Int)<F i c)
    (a:=b₀) (by omega) e
  have lt : b₀<j := by
    by_cases d : j=b₀
    · subst j;omega
    omega
  have low (k) (s : b₀≤k) (f : k≤j-1) := Int.le_of_not_gt (t k s (by omega))
  refine ⟨j-1,⟨by omega,by omega⟩,low _ (by omega) (by omega),?_,low⟩
  rwa [Nat.sub_add_cancel (by omega : 1≤j)]

/-- A crossing on every line, together with the previous family's
    crossings, makes the leftmost crossings monotone. -/
theorem cut_map (g : Guard n H F) (u : b₁<n) (v : c₁<n)
    (act : ∀ i, Segment b₀ b₁ i → Active n H i)
    (cut : ∀ c, Segment c₀ c₁ c → ∃ i, Cross F b₀ b₁ c i) :
    ∃ f, Inc f c₀ c₁ b₀ b₁ ∧ ∀ c, Segment c₀ c₁ c → Rise F (f c) c := by
  have e (c) : ∃ i, Segment c₀ c₁ c → Cross F b₀ b₁ c i := by
    by_cases w : Segment c₀ c₁ c
    · obtain ⟨i,k⟩ := cut c w
      exact ⟨i,fun _ => k⟩
    exact ⟨0,fun j => False.elim (w j)⟩
  let f (c) := Classical.choose (e c)
  have ok (c) (w : Segment c₀ c₁ c) : Cross F b₀ b₁ c (f c) := Classical.choose_spec (e c) w
  refine ⟨f,⟨fun _ w => (ok _ w).1,?_⟩,fun _ w => (ok _ w).rise⟩
  intro c t hc ht ct
  have l := ok c hc
  have r := ok t ht
  apply Nat.le_of_not_lt
  intro no
  have w : Segment b₀ b₁ (f t+1) := by
    have := r.1.1; have := l.1.2; constructor <;> omega
  have h := down ct (Nat.lt_trans ht.2 v)
    (g _ (Nat.lt_trans w.2 u) (act _ w))
  exact Int.not_lt_of_ge (Int.le_trans h (l.2.2.2 _ w.1 no)) r.2.2.1

theorem cross_active (u : b₁<n) (cut : ∃ i, Cross F b₀ b₁ c i) :
    Active n F c := by
  obtain ⟨i,k⟩ := cut
  exact ⟨i,Nat.lt_of_le_of_lt k.1.2 u,k.rise⟩

def Good (h : Nat) (F G H : Score) (x : Pt) :=
  Band h F (x 1) (x 2) ∧ Band h G (x 2) (x 0) ∧ Band h H (x 0) (x 1)

theorem good_local : Cylinders 3 n 1 (Good h F G H) := by
  intro x _ no
  by_cases f : Band h F (x 1) (x 2)
  · by_cases g : Band h G (x 2) (x 0)
    · refine ⟨[2],by simp,rfl,by simp,?_⟩
      intro y _ ag gy
      have t := gy.2.2
      rw [ag 0 (by decide),ag 1 (by decide)] at t
      exact no ⟨f,g,t⟩
    refine ⟨[1],by simp,rfl,by simp,?_⟩
    intro y _ ag gy
    have t := gy.2.1
    rw [ag 2 (by decide),ag 0 (by decide)] at t
    exact g t
  refine ⟨[0],by simp,rfl,by simp,?_⟩
  intro y _ ag gy
  have t := gy.1
  rw [ag 1 (by decide),ag 2 (by decide)] at t
  exact f t

theorem all_active {x : Pt} (p : 1≤h) (t : Core 3 n h (Good h F G H) x) :
    Active n F (x 2) ∧ Active n G (x 0) ∧ Active n H (x 1) := by
  constructor
  · obtain ⟨j,k,r,s,u,v⟩ := t.2 1 (by decide)
    exact becomes_active p r s (by simpa [put] using u.1) (by simpa [put] using v.1)
  constructor
  · obtain ⟨j,k,r,s,u,v⟩ := t.2 2 (by decide)
    exact becomes_active p r s (by simpa [put] using u.2.1) (by simpa [put] using v.2.1)
  obtain ⟨j,k,r,s,u,v⟩ := t.2 0 (by decide)
  exact becomes_active p r s (by simpa [put] using u.2.2) (by simpa [put] using v.2.2)

theorem no_gap (p : 1≤h) (fg : Guard n F G) (gh : Guard n G H) (hf : Guard n H F)
    (no : NoCycle n F G H) (x y : Pt) (_ : Cube 3 n x) (cy : Cube 3 n y)
    (cx' : Core 3 n h (Good h F G H) x) (cy' : Core 3 n h (Good h F G H) y) :
    ¬ Far 3 h x y := by
  intro far
  obtain ⟨uf,ug,uh⟩ := all_active p cx'
  obtain ⟨vf,vg,vh⟩ := all_active p cy'
  have A := cy.1 0 (by decide)
  have B := cy.1 1 (by decide)
  have C := cy.1 2 (by decide)
  have u := far 0 (by decide)
  have v := far 1 (by decide)
  have w := far 2 (by decide)
  have D (c) := cross_exists (c:=c) hf uh vh p v B C cx'.1.1 cy'.1.1
  have E (a) := cross_exists (c:=a) fg uf vf p w C A cx'.1.2.1 cy'.1.2.1
  have J (b) := cross_exists (c:=b) gh ug vg p u A B cx'.1.2.2 cy'.1.2.2
  obtain ⟨f,fi,fr⟩ := cut_map hf B C (fun i t => cross_active A (J i t)) D
  obtain ⟨g,gi,gr⟩ := cut_map fg C A (fun i t => cross_active B (D i t)) E
  obtain ⟨k,ki,kr⟩ := cut_map gh A B (fun i t => cross_active C (E i t)) J
  obtain ⟨a,s,e⟩ := ((gi.comp fi).comp ki).fixed (by omega)
  have t := gi.1 _ s
  have l := fi.1 _ t
  have z := kr _ l
  change k (f (g a))=a at e
  rw [e] at z
  exact no a (f (g a)) (g a) (Nat.lt_of_le_of_lt s.2 A)
    (Nat.lt_of_le_of_lt l.2 B) (Nat.lt_of_le_of_lt t.2 C) (fr _ t) (gr _ s) z

/-- Sharp cyclic score bound. Rearranging gives n h (2 n - h). -/
theorem score_bound (u : 1≤h) (v : h<n)
    (fg : Guard n F G) (gh : Guard n G H) (hf : Guard n H F)
    (no : NoCycle n F G H) :
    size 3 n (Good h F G H)+n*(n-h)^2≤n^3 := by
  simpa using core_bound (d:=3) (a:=1) (r:=2) good_local rfl u v
    (no_gap u fg gh hf no)

#print axioms score_bound

end
end Boxes

/- An extremal triple under Guard and NoCycle -/
namespace Boxes
noncomputable section
open Classical

variable {n h : Nat}
def exampleF (k : Nat) : Score := fun b c => if c<k then k else (min b k : Nat)
def exampleG (k : Nat) : Score := fun c _ => (min c k : Nat)
def exampleH : Score := fun a _ => a

theorem example_rules (n k : Nat) :
    Guard n (exampleF k) (exampleG k) ∧ Guard n (exampleG k) exampleH ∧
    Guard n exampleH (exampleF k) ∧ NoCycle n (exampleF k) (exampleG k) exampleH := by
  refine ⟨fun _ _ _ _ _ => Int.le_refl _,fun _ _ _ _ _ => Int.le_refl _,?_,?_⟩
  · intro b _ _ c _
    simp only [exampleF];split <;> split <;> omega
  intro a b c _ _ _ u v _
  simp only [Rise,exampleF,exampleG] at u v
  split at u <;> omega

theorem good_iff {x : Pt} (p : 1≤h) (c : Cube 3 n x) :
    Good h (exampleF (n-h)) (exampleG (n-h)) exampleH x ↔ n-h≤x 1 ∨ n-h≤x 2 := by
  have := c.1 0 (by decide)
  have b := c.1 1 (by decide)
  have d := c.1 2 (by decide)
  simp only [Good,Band,exampleF,exampleG,exampleH]
  split <;> omega

theorem slice_count {A B : Type} (l : List A) (f : A → List B)
    (p : B → Bool) (q : A → Bool) (k : Nat)
    (w : ∀ x∈l, ((f x).filter p).length=if q x then k else 0) :
    ((l.flatMap f).filter p).length=(l.filter q).length*k := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have z := w x (by simp)
    have u := ih (fun _ b => w _ (.tail _ b))
    rw [List.flatMap_cons,List.filter_append,List.length_append,z,u]
    cases e : q x <;> simp [e,Nat.add_mul,Nat.add_comm]

theorem first_k {k n : Nat} (p : k≤n) :
    ((List.range n).filter fun i => decide (i<k)).length=k := by
  induction n with
  | zero => simp;omega
  | succ n ih =>
    by_cases e : k=n+1
    · have j : (List.range (n+1)).filter (fun i => decide (i<k))=List.range (n+1) :=
        List.filter_eq_self.mpr (fun _ w => decide_eq_true (by rw [e];exact List.mem_range.mp w))
      rw [j,List.length_range,e]
    have b : ¬ n<k := by omega
    rw [List.range_succ,List.filter_append]
    simp [b,ih (by omega)]

theorem lower_corner {k n : Nat} (s : k≤n) :
    ((pts n 3).filter fun x => decide (x 1<k ∧ x 2<k)).length=n*k^2 := by
  let q := fun i => decide (i<k)
  have cnt : ((pts n 2).filter fun x => decide (x 1<k)).length=k*n := by
    rw [pts,slice_count _ _ _ q n,first_k s]
    intro j _
    by_cases u : j<k
    · rw [List.filter_eq_self.mpr (by intro x h; obtain ⟨z,_,rfl⟩ := List.mem_map.mp h; simp [u])]
      simp [q,u,count]
    have e : ∀ x∈(pts n 1).map (fun x => put x 1 j), ¬decide (x 1<k)=true := by
      intro x h; obtain ⟨z,_,rfl⟩ := List.mem_map.mp h; simp [u]
    rw [List.filter_eq_nil_iff.mpr e]; simp [q,u]
  rw [pts,slice_count _ _ _ q (k*n),first_k s]
  · rw [Nat.pow_two]; ac_rfl
  intro j _
  by_cases u : j<k
  · simp [List.filter_map,Function.comp_def,put,u,q,cnt]
  have e : ∀ x∈(pts n 2).map (fun x => put x 2 j), ¬decide (x 1<k ∧ x 2<k)=true := by
    intro x h; obtain ⟨z,_,rfl⟩ := List.mem_map.mp h; simp [u]
  rw [List.filter_eq_nil_iff.mpr e]; simp [q,u]

theorem score_sharp (p : 1≤h) (n : Nat) :
    ∃ F G H, Guard n F G ∧ Guard n G H ∧ Guard n H F ∧ NoCycle n F G H ∧
      size 3 n (Good h F G H)+n*(n-h)^2=n^3 := by
  let k := n-h
  let P := Good h (exampleF k) (exampleG k) exampleH
  obtain ⟨a,b,c,d⟩ := example_rules n k
  refine ⟨_,_,_,a,b,c,d,?_⟩
  have eq : (pts n 3).filter (fun x => !decide (P x)) =
      (pts n 3).filter fun x => decide (x 1<k ∧ x 2<k) := by
    apply List.filter_congr
    intro x u
    have := good_iff p (listed.mp u)
    simp only [P,k,this,← decide_not,not_or,Nat.not_le]
  have w := (List.filter_append_perm (fun x => decide (P x)) (pts n 3)).length_eq
  rw [List.length_append,eq,lower_corner (show k≤n by unfold k;omega),count] at w
  exact w

#print axioms score_sharp

end
end Boxes
