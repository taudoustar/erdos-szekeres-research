import Std

/-!
# Common steps and the integer covering problem for cups and caps

Lean 4.24.0, no mathlib. See 共同步与整数覆盖.md. Inputs are the
conjugate heights of the incoming edge diagrams, strictly increasing ranks
along a chain, and the covering recurrence of the extremal examples.
-/

/-! The chain bound after deleting any common set of steps. -/
namespace CommonSteps
variable {A B N i j c d x y z : Nat}

/-- Number of chosen positions in [1,t]. -/
def cnt (J : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => cnt J n + if J (n+1) then 1 else 0

variable {J : Nat → Bool}

theorem cnt_mono (h : i ≤ j) : cnt J i ≤ cnt J j := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e]; exact Nat.le_refl _
    have := ih (by omega)
    rw [cnt]; omega

theorem cnt_size (h : i ≤ j) : cnt J j ≤ cnt J i + (j-i) := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e]; omega
    have := ih (by omega)
    rw [cnt]; split <;> omega

theorem cnt_gap (h : x ≤ y)
    (gap : ∀ q, x < q → q ≤ y → J q = false) : cnt J y = cnt J x := by
  induction y with
  | zero => simp [show x = 0 by omega]
  | succ y ih =>
    by_cases e : x = y+1
    · rw [e]
    rw [cnt, gap _ (by omega) (by omega), ih (by omega) (by
      intro q hq hq'
      exact gap q hq (by omega))]
    simp

/-- Increasing positions with a sentinel at 0. -/
structure Row (A N : Nat) where
  p : Nat → Nat
  zero : p 0 = 0
  lt : ∀ {i j}, i < j → j ≤ A → p i < p j
  le : ∀ {i}, i ≤ A → p i ≤ N

def Fixed (J : Nat → Bool) (r : Row A N) : Prop :=
  ∀ t, 0 < t → t ≤ N → J t = true → ∃ i, 0 < i ∧ i ≤ A ∧ r.p i = t

variable {r s : Row A N}

theorem stay (e : Fixed J r) (h : i+1 ≤ A) (l : y < r.p (i+1)) :
    cnt J y ≤ cnt J (r.p i) := by
  by_cases hy : y ≤ r.p i
  · exact cnt_mono hy
  apply Nat.le_of_eq (cnt_gap (by omega) ?_)
  intro q hq hq'
  by_cases j : J q = true
  · obtain ⟨k,_,hk,hk'⟩ := e q (by omega) (by have := r.le h; omega) j
    rcases Nat.lt_trichotomy k i with a|a|a
    · have := r.lt a (by omega); omega
    · subst k; omega
    · by_cases b : k=i+1
      · subst k; omega
      have := r.lt (i:=i+1) (by omega) hk; omega
  · simp [j]

def free (J : Nat → Bool) (r : Row A N) (i : Nat) := i - cnt J (r.p i)

theorem used_le (e : Fixed J r) (h : i ≤ A) : cnt J (r.p i) ≤ i := by
  induction i with
  | zero => simp [r.zero,cnt]
  | succ i ih =>
    have a := r.lt (Nat.lt_succ_self i) h
    have b := stay (i:=i) (y:=r.p (i+1)-1) e h (Nat.sub_lt (Nat.zero_lt_of_lt a) (by omega))
    have c : cnt J (r.p (i+1)) ≤ cnt J (r.p (i+1)-1)+1 := by
      have := cnt_size (J:=J) (i:=r.p (i+1)-1) (j:=r.p (i+1)) (by omega);omega
    have := ih (by omega); omega

theorem free_mono (e : Fixed J r) (h : i ≤ j) (b : j ≤ A) :
    free J r i ≤ free J r j := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases z : i = j+1
    · rw [z]; exact Nat.le_refl _
    have a := r.lt (Nat.lt_succ_self j) b
    have u := stay (i:=j) (y:=r.p (j+1)-1) e b (Nat.sub_lt (Nat.zero_lt_of_lt a) (by omega))
    have v := cnt_size (J:=J) (i:=r.p (j+1)-1) (j:=r.p (j+1)) (by omega)
    have w := ih (by omega) (by omega)
    unfold free at *
    omega

theorem cost (e : Fixed J r) : cnt J N = cnt J (r.p A) := by
  apply cnt_gap (r.le (Nat.le_refl A))
  intro q hq hq'
  by_cases j : J q = true
  · obtain ⟨k,_,hk,hk'⟩ := e q (by omega) hq' j
    by_cases a : k = A
    · subst k; omega
    have := r.lt (i:=k) (j:=A) (by omega) (by omega)
    omega
  · simp [j]

theorem jump (e : Fixed J r) (hi : i+1 ≤ A) (drop : s.p (i+1) < r.p (i+1)) :
    free J r i + 1 ≤ free J s (i+1) := by
  have := stay e hi drop
  have := used_le e (show i ≤ A by omega)
  unfold free; omega

/-- j is the last edge rank (0 is allowed for a singleton), l counts edges. -/
inductive Walk (J : Nat → Bool) : Row A N → Nat → Nat → Prop where
  | base (r : Row A N) (e : Fixed J r) : Walk J r 0 0
  | next {r s : Row A N} {i j l : Nat}
      (w : Walk J r i l) (e : Fixed J s) (inc : i ≤ j) (b : j+1 ≤ A)
      (drop : s.p (j+1) < r.p (j+1)) : Walk J s (j+1) (l+1)

theorem Walk.rank {l : Nat} (w : Walk J r i l) :
    Fixed J r ∧ i ≤ A ∧ l ≤ free J r i := by
  induction w with
  | base t e => exact ⟨e,Nat.zero_le _,Nat.zero_le _⟩
  | next _ e inc b drop ih =>
    obtain ⟨a,_,c⟩ := ih
    have u := free_mono a inc (by omega)
    have v := jump a b drop
    exact ⟨e,b,by omega⟩

theorem Walk.bound {l : Nat} (w : Walk J r i l) : l + cnt J N ≤ A := by
  obtain ⟨a,b,c⟩ := w.rank
  have u := free_mono a b (Nat.le_refl A)
  have v := used_le a (Nat.le_refl A)
  unfold free at *
  rw [cost a]
  omega

end CommonSteps

/-! Two conjugate column-height sequences of a downset. -/
namespace CommonSteps
variable {A B N t i c d : Nat}

structure Heights (A B : Nat) where
  f : Nat → Nat
  le : ∀ {j}, 0 < j → j ≤ A → f j ≤ B
  dec : ∀ {i j}, 0 < i → i < j → j ≤ A → f j ≤ f i

def Heights.row (h : Heights A B) : Row A (A+B) where
  p i := if i=0 then 0 else i+B-h.f i
  zero := rfl
  lt := by
    intro i j hij hj
    have := h.le (j:=j) (by omega) hj
    simp only [if_neg (show j≠0 by omega)]
    by_cases e : i=0
    · rw [if_pos e];omega
    have := h.dec (by omega) hij hj
    rw [if_neg e];omega
  le := by
    intro i hi
    split <;> omega

theorem Heights.atPos (h : Heights A B) (hc : 0 < c) :
    h.row.p c = c+B-h.f c := if_neg (by omega)

theorem Heights.drop {x y : Heights A B} (hc : 0 < c) (hc' : c ≤ A)
    (e : x.f c < d) (z : d ≤ y.f c) : y.row.p c < x.row.p c := by
  have := y.le hc hc'
  rw [x.atPos hc, y.atPos hc]; omega

def Conjugate (h : Heights A B) (g : Heights B A) : Prop :=
  ∀ {c d}, 0<c → c≤A → 0<d → d≤B → (d ≤ h.f c ↔ c ≤ g.f d)

variable {h : Heights A B} {g : Heights B A}

theorem Conjugate.disjoint (e : Conjugate h g) (hc : 0<c) (hc' : c≤A)
    (hd : 0<d) (hd' : d≤B) : h.row.p c + g.row.p d ≠ A+B+1 := by
  have := e hc hc' hd hd'
  have := h.le hc hc'
  have := g.le hd hd'
  rw [h.atPos hc,g.atPos hd]; omega

theorem last_before (r : Row A N) (ht : t > 0) (hi : i ≤ A) :
    ∃ c, c≤i ∧ r.p c < t ∧ (c=i ∨ t ≤ r.p (c+1)) := by
  induction i with
  | zero => exact ⟨0,by omega, by rw [r.zero];omega,Or.inl rfl⟩
  | succ i ih =>
    by_cases u : r.p (i+1) < t
    · exact ⟨i+1,by omega,u,Or.inl rfl⟩
    obtain ⟨c,h1,h2,h3⟩ := ih (by omega)
    refine ⟨c,by omega,h2,Or.inr ?_⟩
    rcases h3 with rfl|a
    · omega
    · exact a

theorem Conjugate.complete (e : Conjugate h g) (ht : t > 0) (ht' : t ≤ A+B) :
    (∃ c, 0<c ∧ c≤A ∧ h.row.p c=t) ∨
    (∃ d, 0<d ∧ d≤B ∧ g.row.p d+t=A+B+1) := by
  obtain ⟨c,hc,x,y⟩ := last_before h.row ht (Nat.le_refl A)
  by_cases w : c<A ∧ h.row.p (c+1)=t
  · exact Or.inl ⟨c+1,by omega,by omega,w.2⟩
  let d := c+B+1-t
  have l : c < t := by
    by_cases z : c=0
    · omega
    rw [h.atPos (by omega)] at x
    have := h.le (j:=c) (by omega) hc
    omega
  have r : t ≤ c+B := by
    by_cases z : c=A
    · omega
    have hy : t < h.row.p (c+1) := by omega
    rw [h.atPos (by omega)] at hy; omega
  have hd : 0<d := by unfold d; omega
  have hdb : d≤B := by unfold d; omega
  have u : c ≤ g.f d := by
    by_cases z : c=0
    · omega
    apply (e (by omega) hc hd hdb).mp
    rw [h.atPos (by omega)] at x
    unfold d; omega
  have v : g.f d ≤ c := by
    by_cases z : c=A
    · have := g.le hd hdb;omega
    have hy : t < h.row.p (c+1) := by omega
    rw [h.atPos (by omega)] at hy
    have hh := e (c:=c+1) (by omega) (by omega) hd hdb
    have hx : h.f (c+1) < d := by unfold d;omega
    omega
  refine Or.inr ⟨d,hd,hdb,?_⟩
  rw [g.atPos hd, Nat.le_antisymm v u];unfold d;omega

end CommonSteps

/-! Integer minimax on the standard two-child cups/caps examples. -/
namespace CommonSteps
variable {a b u v k r q i j : Int}

/-- Cost of k in the dual minimization. -/
def price (a b u v k : Int) := max (v+k*a) (u-(k+1)*b)

/-- Recurrence for what a family of u cup-short and v cap-short sets can cover
on every leaf. The empty cluster does not occur. -/
inductive Reach : Int → Int → Int → Int → Int → Prop where
  | left {b u v q : Int} (qv : q ≤ v) : Reach 0 b u v q
  | right {a u v q : Int} (qu : q ≤ u) : Reach a 0 u v q
  | split {a b u v q : Int} (i j : Int)
      (l : Reach (a-1) b (u-i) (v-j) (q-i))
      (r : Reach a (b-1) (u-i) (v-j) (q-j)) : Reach a b u v q

/-- The integer comparison has no intermediate case. -/
theorem Reach.bound (e : Reach a b u v q) (k : Int) : q ≤ price a b u v k := by
  induction e with
  | left h => simp only [price,Int.mul_zero, Int.add_zero]; omega
  | right h => simp only [price,Int.mul_zero, Int.sub_zero]; omega
  | split i j _ _ l r =>
    simp only [price,Int.mul_sub,Int.mul_one] at l r ⊢
    rcases Int.lt_or_le k (i-j) with d|d <;> omega

/-- A complete block of a+b coordinates followed by a prefix of length r.
Here r is the remainder; multiple full blocks contribute k*a. -/
def value (a b v k r : Int) := v+k*a+max 0 (r-b)

theorem price_exact (eq : u-v=k*(a+b)+r) :
    price a b u v k = value a b v k r := by
  rw [Int.mul_add] at eq
  unfold price value
  rw [Int.add_mul,Int.one_mul]
  omega

theorem price_min (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (eq : u-v=k*(a+b)+r) (r0 : 0 ≤ r) (rn : r ≤ a+b) (j : Int) :
    value a b v k r ≤ price a b u v j := by
  unfold price value
  rw [Int.mul_add] at eq
  rw [Int.add_mul,Int.one_mul]
  rcases Int.lt_trichotomy j k with h|h|h
  · have z := Int.mul_le_mul_of_nonneg_right (show j+1 ≤ k by omega) b0
    rw [Int.add_mul,Int.one_mul] at z;omega
  · subst j;omega
  · have z := Int.mul_le_mul_of_nonneg_right (show k+1 ≤ j by omega) a0
    rw [Int.add_mul,Int.one_mul] at z;omega

theorem cover_lower (eq : u-v=k*(a+b)+r) (x : Int)
    (x0 : 0 ≤ x) (xr : r-b ≤ x) :
    price a b u v k ≤ v+k*a+x := by
  rw [price_exact eq]
  unfold value
  omega

theorem cover_upper (eq : u-v=k*(a+b)+r) (e : Reach a b u v q) :
    q ≤ value a b v k r := (price_exact eq) ▸ e.bound k

/-- Minimum size of a one-sided family covering every point at least half the time. -/
theorem balanced (u0 : 0 < u)
    (e : Reach a b u 0 q) (h : u≤2*q) : 2*b ≤ u := by
  have x := e.bound 0
  simp only [price,Int.zero_mul,Int.zero_add,Int.one_mul] at x
  omega

end CommonSteps
