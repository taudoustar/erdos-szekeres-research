/-
  A finite reduction for weighted point clusters.
  Lean 4.24.0, standard library. The array s is an arbitrary cost table.
  An application takes s i j to be the largest size of a convex subset
  with leftmost point i and rightmost point j. The extreme positions
  (0 and M) keep their type on restriction to a sublist.
-/
import Std

namespace Blowup

abbrev Label := Nat → Nat
abbrev Cost := Nat → Nat → Nat

def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, r + 1 => binom n r + binom n (r + 1)

def tail (n : Nat) : Nat → Nat
  | 0 => binom n 0
  | r + 1 => tail n r + binom n (r + 1)

theorem binom_zero (n : Nat) : binom n 0 = 1 := by cases n <;> rfl

theorem tail_zero (n : Nat) : tail n 0 = 1 := binom_zero n

theorem tail_succ (n r : Nat) :
    tail (n + 1) (r + 1) = tail n r + tail n (r + 1) := by
  induction r with
  | zero => simp [tail, binom, binom_zero]
  | succ r ih =>
    simp only [tail, binom] at ih ⊢
    omega

theorem binom_self (a : Nat) : binom a a = 1 := by
  have e : ∀ n r : Nat, n < r → binom n r = 0 := by
    intro n
    induction n with
    | zero => intro r h; cases r <;> simp_all [binom]
    | succ n ih =>
      intro r h
      cases r with
      | zero => omega
      | succ r => rw [binom, ih r (by omega), ih (r+1) (by omega)]
  induction a with
  | zero => rfl
  | succ a ih => rw [binom, ih, e a (a+1) (by omega)]

def weight (M K i a b : Nat) :=
  if i = 0 then tail (K-1) a
  else if i = M then tail (K-1) b
  else binom (a+b) a

def mass (M K : Nat) (X Y : Label) (L : List Nat) : Nat :=
  (L.map (fun i => weight M K i (X i) (Y i))).sum

structure Valid (M K : Nat) (s : Cost) (X Y : Label) (L : List Nat) : Prop where
  size : 0 < M
  range : ∀ i ∈ L, i ≤ M
  own : ∀ i ∈ L, i ≠ 0 → i ≠ M → X i + Y i ≤ K
  pair : ∀ i ∈ L, ∀ j ∈ L, i < j → X i + Y j + s i j ≤ K

def Covered (M : Nat) (X Y : Label) (L : List Nat) :=
  ∀ i ∈ L, i ≠ 0 → i ≠ M → 0 < X i + Y i

def Gate (M K : Nat) (s : Cost) (X Y : Label) (L : List Nat) :=
  ∃ u ∈ L, ∃ i ∈ L, ∃ v ∈ L, u < i ∧ i < v ∧
    i ≠ 0 ∧ i ≠ M ∧ X i = 0 ∧ Y i = 0 ∧
    X u + s u i = K ∧ Y v + s i v = K

def predL (X : Label) : Label := fun i => X i - 1
def keepX (M : Nat) (X : Label) (i : Nat) : Bool := decide (0 < X i ∨ i = M)
def keepY (Y : Label) (i : Nat) : Bool := decide (0 < Y i ∨ i = 0)

theorem weight_split (M K i a b : Nat) (pos : 0 < M) (k : 2 ≤ K)
    (use : i ≠ 0 → i ≠ M → 0 < a + b) :
    weight M K i a b =
     (if 0 < a ∨ i = M then weight M (K-1) i (a-1) b else 0) +
     (if 0 < b ∨ i = 0 then weight M (K-1) i a (b-1) else 0) := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 2 := ⟨K - 2, by omega⟩
  by_cases e : i = 0
  · subst i
    cases a with
    | zero => simp [weight, tail_zero, Nat.ne_of_lt pos]
    | succ a => simp [weight, tail_succ]
  by_cases f : i = M
  · subst i
    cases b with
    | zero => simp [weight, e, tail_zero]
    | succ b => simp [weight, e, tail_succ, Nat.add_comm]
  specialize use e f
  cases a with
  | zero =>
    cases b with
    | zero => omega
    | succ b => simp [weight, e, f, binom_zero]
  | succ a =>
    cases b with
    | zero => simp [weight, e, f, binom_self]
    | succ b =>
      simp only [weight, e, f, if_false, Nat.succ_pos, true_or, if_true,
                 Nat.succ_sub_one]
      rw [show a+1+(b+1) = a+(b+1)+1 by omega, binom, show a+1+b = a+(b+1) by omega]

variable {M K : Nat} {s : Cost} {X Y : Label} {L : List Nat}

theorem mass_split (pos : 0 < M) (k : 2 ≤ K) (cov : Covered M X Y L) :
    mass M K X Y L =
    mass M (K-1) (predL X) Y (L.filter (keepX M X)) +
    mass M (K-1) X (predL Y) (L.filter (keepY Y)) := by
  induction L with
  | nil => simp [mass]
  | cons i l ih =>
    have rest_eq := ih (fun j hj => cov j (by simp [hj]))
    have step := weight_split M K i (X i) (Y i) pos k (cov i (by simp))
    unfold mass at *
    simp only [List.filter_cons, keepX, keepY, decide_eq_true_eq,
               List.map_cons, List.sum_cons, predL]
    by_cases a : 0 < X i ∨ i = M <;> by_cases b : 0 < Y i ∨ i = 0 <;>
      simp only [a, b, if_true, if_false, List.map_cons, List.sum_cons] at step ⊢ <;>
      simp only [predL] at rest_eq <;> omega

theorem validX (h : Valid M K s X Y L) :
    Valid M (K-1) s (predL X) Y (L.filter (keepX M X)) := by
  refine ⟨h.size, ?_, ?_, ?_⟩
  · intro i hi
    exact h.range i (List.mem_filter.mp hi).1
  · intro i hi l r
    obtain ⟨p,q⟩ := List.mem_filter.mp hi
    simp [keepX, r] at q
    have := h.own i p l r
    unfold predL
    omega
  · intro i hi j hj ij
    obtain ⟨p,q⟩ := List.mem_filter.mp hi
    have t := (List.mem_filter.mp hj).1
    have := h.pair i p j t ij
    have := h.range j t
    simp [keepX] at q
    unfold predL
    omega

theorem validY (h : Valid M K s X Y L) :
    Valid M (K-1) s X (predL Y) (L.filter (keepY Y)) := by
  refine ⟨h.size, ?_, ?_, ?_⟩
  · intro i hi
    exact h.range i (List.mem_filter.mp hi).1
  · intro i hi l r
    obtain ⟨p,q⟩ := List.mem_filter.mp hi
    simp [keepY, l] at q
    have := h.own i p l r
    unfold predL
    omega
  · intro i hi j hj ij
    obtain ⟨p,q⟩ := List.mem_filter.mp hj
    have := h.pair i (List.mem_filter.mp hi).1 j p ij
    simp [keepY] at q
    unfold predL
    omega

/-- Increasing an empty coordinate at an interior point is free. -/
theorem same_mass {A B : Label}
    (step : ∀ i ∈ L, (A i = X i ∧ B i = Y i) ∨
      (i ≠ 0 ∧ i ≠ M ∧ X i = 0 ∧ Y i = 0 ∧ A i + B i = 1)) :
    mass M K A B L = mass M K X Y L := by
  unfold mass
  congr 1
  apply List.map_congr_left
  intro i hi
  rcases step i hi with ⟨u,v⟩ | ⟨l,r,x,y,t⟩
  · simp [u,v]
  · have d : (A i = 0 ∧ B i = 1) ∨ (A i = 1 ∧ B i = 0) := by omega
    rcases d with ⟨u,v⟩ | ⟨u,v⟩ <;> simp [weight, l, r, x, y, u, v, binom]

theorem fill (h : Valid M K s X Y L) (pos : 0 < K) :
    ∃ A B, Valid M K s A B L ∧ mass M K A B L = mass M K X Y L ∧
           (Covered M A B L ∨ Gate M K s A B L) := by
  classical
  let Free (i : Nat) := i ≠ 0 ∧ i ≠ M ∧ X i = 0 ∧ Y i = 0
  let CanX (i : Nat) := ∀ v ∈ L, i < v → 1 + Y v + s i v ≤ K
  let A (i : Nat) := if Free i ∧ CanX i then 1 else X i
  have hx : Valid M K s A Y L := by
    refine ⟨h.size, h.range, ?_, ?_⟩
    · intro i hi l r
      have eq := h.own i hi l r
      unfold A
      split
      · rename_i t
        rw [t.1.2.2.2]
        omega
      · exact eq
    · intro i hi j hj ij
      unfold A
      split
      · rename_i t
        exact t.2 j hj ij
      · exact h.pair i hi j hj ij
  let CanY (i : Nat) := ∀ u ∈ L, u < i → A u + 1 + s u i ≤ K
  let B (i : Nat) := if Free i ∧ ¬ CanX i ∧ CanY i then 1 else Y i
  have hy : Valid M K s A B L := by
    refine ⟨h.size, h.range, ?_, ?_⟩
    · intro i hi l r
      unfold B
      split
      · rename_i t
        have n := t.2.1
        simp [A,n,t.1.2.2.1]
        omega
      · exact hx.own i hi l r
    · intro i hi j hj ij
      unfold B
      split
      · rename_i t
        exact t.2.2 i hi ij
      · exact hx.pair i hi j hj ij
  refine ⟨A, B, hy, ?_, ?_⟩
  · apply same_mass
    intro i hi
    by_cases f : Free i
    · rcases f with ⟨l,r,x,y⟩
      by_cases a : CanX i <;> by_cases b : CanY i <;>
        simp [A,B,a,b,Free,l,r,x,y]
    · left
      simp [A,B,f]
  · by_cases e : Covered M A B L
    · exact Or.inl e
    right
    simp only [Covered, Classical.not_imp, Classical.not_forall, Nat.not_lt] at e
    obtain ⟨i, hi, l, r, p⟩ := e
    have xa : A i = 0 := by omega
    have yb : B i = 0 := by omega
    have x : X i = 0 := by
      unfold A at xa
      split at xa <;> omega
    have y : Y i = 0 := by
      unfold B at yb
      split at yb <;> omega
    have f : Free i := ⟨l,r,x,y⟩
    have nx : ¬ CanX i := fun a => by simp [A,f,a] at xa
    have ny : ¬ CanY i := fun b => by simp [B,f,nx,b] at yb
    simp only [CanX, Classical.not_imp, Classical.not_forall, Nat.not_le] at nx
    simp only [CanY, Classical.not_imp, Classical.not_forall, Nat.not_le] at ny
    obtain ⟨v,hv,iv,q⟩ := nx
    obtain ⟨u,hu,ui,t⟩ := ny
    have m : Y v ≤ B v := by
      unfold B
      split
      · rename_i w
        rw [w.1.2.2.2]
        omega
      · exact Nat.le_refl _
    have l1 := hy.pair u hu i hi ui
    have l2 := hy.pair i hi v hv iv
    exact ⟨u,hu,i,hi,v,hv,ui,iv,l,r,xa,yb,by omega,by omega⟩

theorem half (h : Valid M K s X Y L) (k : 2 ≤ K) (cov : Covered M X Y L) :
    ∃ T A B, T.Sublist L ∧ Valid M (K-1) s A B T ∧
      mass M K X Y L ≤ 2 * mass M (K-1) A B T := by
  have eq := mass_split h.size k cov
  have hx := validX h
  have hy := validY h
  by_cases e : mass M K X Y L ≤
      2 * mass M (K-1) (predL X) Y (L.filter (keepX M X))
  · exact ⟨_, _, _, List.filter_sublist, hx, e⟩
  · exact ⟨_, _, _, List.filter_sublist, hy, by omega⟩

/-- Stop at level b or at a point tight in both directions.
    The normalised mass of the surviving sublist cannot go down. -/
theorem descend (b : Nat) (base : 1 ≤ b) (kb : b ≤ K) (v : Valid M K s X Y L) :
    ∃ r T A B, b ≤ r ∧ r ≤ K ∧ T.Sublist L ∧ Valid M r s A B T ∧
      mass M K X Y L ≤ 2^(K-r) * mass M r A B T ∧
      (r = b ∨ Gate M r s A B T) := by
  induction K generalizing X Y L with
  | zero => omega
  | succ k ih =>
    by_cases e : k + 1 = b
    · exact ⟨k+1, L, X, Y, kb, Nat.le_refl _, List.Sublist.refl _, v,
        by simp, Or.inl e⟩
    obtain ⟨P,Q,h,H,c⟩ := fill v (by omega)
    rcases c with cov | g
    · obtain ⟨D,C,E,d,w,m⟩ := half h (by omega) cov
      rw [H] at m
      obtain ⟨r,T,A,B,br,rk,t,V,q,a⟩ := ih (by omega) w
      refine ⟨r, T, A, B, br, by omega, t.trans d, V, ?_, a⟩
      rw [show k+1-r = k-r+1 by omega, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
      exact Nat.le_trans m (Nat.mul_le_mul_left 2 q)
    · exact ⟨k+1, L, P, Q, kb, Nat.le_refl _, List.Sublist.refl _, h,
        by simp [H], Or.inr g⟩

/-- An obstruction is detected by three original indices. -/
theorem gate_cost (h : Valid M K s X Y L) (g : Gate M K s X Y L) :
    ∃ u ∈ L, ∃ i ∈ L, ∃ v ∈ L, u < i ∧ i < v ∧
      K + s u v ≤ s u i + s i v := by
  obtain ⟨u,hu,i,hi,v,hv,ui,iv,_,_,_,_,a,b⟩ := g
  have q := h.pair u hu v hv (Nat.lt_trans ui iv)
  exact ⟨u, hu, i, hi, v, hv, ui, iv, by omega⟩

def Bound (M K : Nat) (s : Cost) (L : List Nat) :=
  ∀ T : List Nat, T.Sublist L → ∀ A B, Valid M K s A B T → mass M K A B T ≤ 2^(K-1)

/-- A counterexample above a proved base level gives a tight counterexample
    at a level no higher than the largest triple defect. -/
theorem obstruction {b : Nat} (base : 1 ≤ b) (bd : Bound M b s L) (kb : b ≤ K)
    (h : Valid M K s X Y L) (bad : 2^(K-1) < mass M K X Y L) :
    ∃ r T A B, b < r ∧ r ≤ K ∧ T.Sublist L ∧ Valid M r s A B T ∧
      2^(r-1) < mass M r A B T ∧ Gate M r s A B T ∧
      (∃ u ∈ T, ∃ i ∈ T, ∃ v ∈ T, u < i ∧ i < v ∧
       r + s u v ≤ s u i + s i v) := by
  obtain ⟨r,T,A,B,br,rk,t,V,q,a⟩ := descend b base kb h
  have exc : 2^(r-1) < mass M r A B T := by
    by_cases p : mass M r A B T ≤ 2^(r-1)
    · have up := Nat.le_trans q (Nat.mul_le_mul_left (2^(K-r)) p)
      rw [← Nat.pow_add, show K-r+(r-1) = K-1 by omega] at up
      omega
    · omega
  rcases a with e | g
  · subst r
    have := bd T t A B V
    omega
  have d : b < r := by
    by_cases w : b = r
    · subst r
      have := bd T t A B V
      omega
    · omega
  exact ⟨r,T,A,B,d,rk,t,V,exc,g,gate_cost V g⟩

theorem defect_bound {b : Nat} (base : 1 ≤ b) (bd : Bound M b s L)
    (low : ∀ u ∈ L, ∀ i ∈ L, ∀ v ∈ L, u < i → i < v →
      s u i + s i v ≤ b + s u v)
    (kb : b ≤ K) (h : Valid M K s X Y L) :
    mass M K X Y L ≤ 2^(K-1) := by
  by_cases bad : 2^(K-1) < mass M K X Y L
  · obtain ⟨r,T,_,_,br,_,t,_,_,_,u,hu,i,hi,v,hv,ui,iv,C⟩ :=
      obstruction base bd kb h bad
    have := low u (t.subset hu) i (t.subset hi) v (t.subset hv) ui iv
    omega
  · omega

/-- There are M+1 possible centres, numbered 0 through M. -/
theorem finite_range {b : Nat} (base : 1 ≤ b) (bd : Bound M b s L)
    (lo : ∀ u ∈ L, ∀ v ∈ L, u+1 < v → 3 ≤ s u v)
    (hi : ∀ u ∈ L, ∀ v ∈ L, u < v → s u v ≤ v-u+1)
    (kb : b ≤ K) (h : Valid M K s X Y L) (bad : 2^(K-1) < mass M K X Y L) :
    ∃ r T A B, b < r ∧ r + 1 ≤ M ∧ T.Sublist L ∧ Valid M r s A B T ∧
      2^(r-1) < mass M r A B T ∧ Gate M r s A B T := by
  obtain ⟨r,T,A,B,br,_,t,V,e,g,u,hu,i,hi',v,hv,ui,iv,C⟩ :=
    obstruction base bd kb h bad
  have z1 := hi u (t.subset hu) i (t.subset hi') ui
  have z2 := hi i (t.subset hi') v (t.subset hv) iv
  have z3 := lo u (t.subset hu) v (t.subset hv) (by omega)
  have z4 := V.range v hv
  exact ⟨r,T,A,B,br,by omega,t,V,e,g⟩

#print axioms Blowup.descend
#print axioms Blowup.defect_bound
#print axioms Blowup.finite_range

end Blowup

