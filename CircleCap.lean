import Std
/-!
# A uniform length increase for blocks in arbitrary directions
Numerical part of 任意方向的块长差额.md.  All sums use integers.
-/
namespace CircleCap

def tri : Nat → Int
| 0 => 0
| n+1 => tri n + (n: Int) + 1

theorem tri_twice (n : Nat) : 2 * tri n = (n:Int) * ((n:Int)+1) := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    rw [tri,Int.natCast_succ,Int.add_mul,Int.one_mul,
        Int.mul_add (n:Int) ((n:Int)+1) 1, Int.mul_one]
    omega

theorem tri_diff (n : Nat) : tri (n+2) + tri n = 2*tri (n+1) + 1 := by
  simp only [tri,Int.natCast_succ]
  omega

def Concave (f : Nat → Int) (n : Nat) : Prop :=
  ∀ i, i+2 ≤ n → f i + f (i+2) ≤ 2*f (i+1)

theorem segment {f : Nat → Int} {n i j : Nat} (h : Concave f n)
    (ij : i ≤ j) (jn : j < n) :
    f (j+1) - f j ≤ f (i+1) - f i := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases e : i = j+1
    · simp [e]
    have h₀ := ih (by omega) (by omega)
    have h₁ : f j + f (j+1+1) ≤ 2*f (j+1) := h j (by omega)
    omega

theorem top (f : Nat → Int) (n : Nat) (h : Concave f n)
    (l : 0 ≤ f 0) (r : 0 ≤ f n) (i : Nat) (e : i ≤ n) :
    0 ≤ f i := by
  by_cases u : ∀ j, j < i → f j ≤ f (j+1)
  · have mono : ∀ j, j ≤ i → 0 ≤ f j := by
      intro j hj
      induction j with
      | zero => exact l
      | succ j ih => exact Int.le_trans (ih (by omega)) (u j (by omega))
    exact mono i (by omega)
  · have v : ∃ j, j < i ∧ f (j+1) < f j := by
      apply Classical.byContradiction
      intro w
      exact u (by
        intro j hj
        apply Int.le_of_not_gt
        intro a
        exact w ⟨j,hj,a⟩)
    obtain ⟨j,hj,b⟩ := v
    have mono : ∀ k, i ≤ k → k ≤ n → f k ≤ f i := by
      intro k hk kn
      induction k with
      | zero => simp [show i = 0 by omega]
      | succ k ih =>
        by_cases v : i = k+1
        · simp [v]
        have v₀ := ih (by omega) (by omega)
        have v₁ := segment h (show j ≤ k by omega) (by omega)
        omega
    exact Int.le_trans r (mono n e (by omega))

def gap (W : Nat → Int) (M i : Nat) := tri (M-i) - W i

theorem concave_gap (W : Nat → Int) {M n : Nat} (hn : n ≤ M)
    (birth : ∀ i, i+2 ≤ n → 2*W (i+1)+1 ≤ W i + W (i+2)) :
    Concave (gap W M) n := by
  intro i hi
  unfold gap
  have g := tri_diff (M-(i+2))
  rw [show M-(i+2)+2=M-i by omega, show M-(i+2)+1=M-(i+1) by omega] at g
  have d := birth i hi
  omega

theorem scale (f : Nat → Int) {n : Nat} (h : Concave f n)
    (a b : Int) (ha : 0 ≤ a) :
    Concave (fun i => a * f i - (i:Int) * b) n := by
  intro i hi
  have u := Int.mul_le_mul_of_nonneg_left (h i hi) ha
  rw [Int.mul_add,Int.mul_left_comm a 2] at u
  simp only [Int.natCast_add,Int.natCast_one,
    Int.add_mul,Int.one_mul]
  omega

theorem interpolate {f : Nat → Int} {n : Nat} (h : Concave f n)
    (l : 0 ≤ f 0) (a b : Int) (ha : 0 ≤ a) (r : (n:Int)*b ≤ a*f n)
    {i : Nat} (hi : i ≤ n) : (i:Int)*b ≤ a*f i := by
  apply Int.sub_nonneg.mp
  refine top _ _ (scale f h a b ha) ?_ (by omega) i hi
  simpa using Int.mul_nonneg ha l
/-- 'W C L i' is the maximum after trimming i from words with maximum
length C and maximum inflated rank C+L.  Negative lengths are omitted. -/
structure Data where
  W : Nat → Nat → Nat → Int
  raw (C L : Nat) : W C L 0 ≤ tri (C+L)
  stop (C L : Nat) : W C L C = 0
  birth (C L i : Nat) : i+2 ≤ C →
    2*W C L (i+1)+1 ≤ W C L i + W C L (i+2)
  peel (c l : Nat) : l < c →
    W (c+1) (l+1) (l+1) ≤ W c (l+2) (l+1) ∨
    W (c+1) (l+1) (l+1) ≤ W c l l + (c:Int) - l

def loss (d : Data) (C L : Nat) := gap (d.W C L) (C+L)

theorem zero (d : Data) (C L : Nat) : 0 ≤ loss d C L 0 := by
  have e := d.raw C L
  unfold loss gap
  rw [Nat.sub_zero]
  omega

theorem final (d : Data) (C L : Nat) : loss d C L C = tri L := by
  unfold loss gap
  rw [d.stop,show C+L-C=L by omega, Int.sub_zero]

theorem line (d : Data) (C L : Nat)
    (mid : L ≤ C → tri L ≤ loss d C L L) {i : Nat}
    (hi : i ≤ C) (il : i ≤ L) :
    (i:Int) * ((L:Int)+1) ≤ 2 * loss d C L i := by
  have h : Concave (loss d C L) (min C L) :=
    concave_gap _ (by omega) (by intro a e; exact d.birth _ _ _ (by omega))
  apply interpolate h (zero d C L) 2 ((L:Int)+1) (by omega) _ (show i ≤ min C L by omega)
  by_cases e : L ≤ C
  · rw [Nat.min_eq_right e, ← tri_twice]
    have f := mid e
    omega
  · rw [Nat.min_eq_left (show C ≤ L by omega), final, tri_twice]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
theorem middle (d : Data) (C L : Nat) : L ≤ C → tri L ≤ loss d C L L := by
  induction C generalizing L with
  | zero =>
    intro le
    simp [show L = 0 by omega, final]
  | succ c ih =>
    cases L with
    | zero => intro _; exact zero d _ _
    | succ l =>
      intro le
      by_cases e : l = c
      · simp [e, final]
      rcases d.peel c l (by omega) with a|a
      · have h := line d c (l+2) (ih _) (show l+1 ≤ c by omega) (by omega)
        have j := tri_twice (l+1)
        rw [show ((l+2:Nat):Int)+1 = ((l+1:Nat):Int)+1+1 by omega,
          Int.mul_add _ _ 1,Int.mul_one] at h
        unfold loss gap at *
        rw [show c+1+(l+1)=c+(l+2) by omega]
        omega
      · have h := ih l (by omega)
        unfold loss gap at *
        rw [show c+l-l = c by omega] at h
        rw [show c+1+(l+1)-(l+1) = c+1 by omega, tri, tri]
        omega

theorem first (d : Data) {C L i : Nat} (hi : i ≤ C) (il : i ≤ L) :
    (i:Int) * ((L:Int)+1) ≤ 2 * loss d C L i :=
  line d C L (middle d C L) hi il

theorem long (d : Data) {C L i : Nat} (hi : i ≤ C) (li : L ≤ i) :
    tri L ≤ loss d C L i := by
  have h : Concave (loss d C L) C :=
    concave_gap _ (by omega) (d.birth _ _)
  have g : Concave (fun j => loss d C L (L+j) - tri L) (C-L) := by
    intro j e
    have a := h (L+j) (by omega)
    simp only [← Nat.add_assoc]
    omega
  have p := middle d C L (by omega)
  have q := final d C L
  have r := top _ _ g (by simp; omega) (by rw [show L+(C-L)=C by omega];omega)
    (i-L) (by omega)
  rw [show L+(i-L)=i by omega] at r
  omega

theorem short (d : Data) {C L i : Nat} (hi : i ≤ C) :
    (i:Int) * tri L ≤ (C:Int) * loss d C L i := by
  apply interpolate (show Concave (loss d C L) C from
    concave_gap _ (by omega) (d.birth _ _)) (zero d C L) C (tri L)
    (by omega) _ hi
  rw [final]
  exact Int.le_refl _

theorem error_bound (d : Data) {C L i : Nat} (hi : i ≤ C) (il : i ≤ L) :
    2*tri L - 2*tri (L-i) ≤ 2 * loss d C L i + (i:Int) * ((L-i:Nat):Int) := by
  have u := first d hi il
  rw [tri_twice,tri_twice]
  have a : (L:Int) = (i:Int) + ((L-i:Nat):Int) := by omega
  generalize ((L-i:Nat):Int) = y at *
  have e : (L:Int)*((L:Int)+1) - y*(y+1) =
      (i:Int)*((L:Int)+1) + (i:Int)*y := by
    rw [a, Int.add_mul]
    have e₁ : y * ((i:Int)+y+1) = y * (y+1) + (i:Int)*y := by
      rw [show (i:Int)+y+1 = (y+1)+i by omega, Int.mul_add, Int.mul_comm y (i:Int)]
    omega
  omega

/- The columns that survive at the exterior-algebra boundary. -/
def active (r c t k s p : Nat) : Prop :=
  k ≤ s ∧ (p+2 ≤ c ∨ p+k+t ≤ r)

variable {m r c t k s p d : Nat}

theorem boundary (hu : 2 ≤ k) (hq : t=0 ∨ c=r)
    (hs : k ≤ s) (hp : p+k ≤ r) : active r c t k s p := by
  unfold active
  omega

theorem restrict (ht : 0 < t) (hr : 0 < r) :
    active (r-1) c (t-1) k s p ↔ active r c t k s p := by
  unfold active
  omega

theorem shorter (hk : 2 ≤ k) (hd : 0 < d) (hc : d < c)
    (hp : d ≤ p)
    (h : active (r-d) (c-d) (t+d) (k-1) (s-d) (p-d)) :
    active r c t k s p := by
  unfold active at *
  omega

theorem next_index (hk : 2 ≤ k) (hd : 0 < d) (hc : d < c)
    (h : r - (c+t) < k) :
    (r-d) - ((c-d)+(t+d)) < k-1 := by omega

theorem cutoff (h : r - (c+t) < 1) : r ≤ c+t := by omega

end CircleCap
