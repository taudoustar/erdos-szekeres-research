import Bands
/-! Charging the last four levels of a family of paths.
    See 末尾四层与六层缺口.md. Lean 4.24.0 Std. -/
open Twin Pressure
namespace ShortLoss
variable {n h r t A u z e j : Nat} {a : Row}

def threshold (u : Nat) := if u=4 then 3 else 2
def extra (u j : Nat) :=
  if (u=4 ∧ (j=0 ∨ j=2)) ∨ (u=3 ∧ j=0) then 1 else 0
def paid (u z : Nat) := if z < threshold u then z else 0
def due (u z e j : Nat) :=
  if j+1 ≤ e+z ∧ z < threshold u then j+1-e-extra u j else 0

theorem budget (hu : u ≤ 4) :
    total u (extra u) ≤ u/2 := by
  rcases (show u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 by omega) with h|h|h|h|h
  all_goals subst u; decide

theorem column (hu : u ≤ 4) : total u (due u z e) ≤ paid u z := by
  by_cases hz : z < threshold u
  · have hz' : z ≤ 2 := by unfold threshold at hz; split at hz <;> omega
    by_cases he : e ≤ 3
    · have test : ((List.range 5).all fun b =>
        (List.range 3).all fun c => (List.range 4).all fun d =>
          decide (total b (due b c d) ≤ paid b c)) = true := by decide
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at test
      exact test _ (by omega) _ (by omega) _ (by omega)
    · have zero : total u (due u z e) ≤ total u (fun _ => 0) := by
        apply mono; intro i hi; unfold due; split <;> omega
      rw [all_zero] at zero; omega
  · have zero : total u (due u z e) ≤ total u (fun _ => 0) := by
      apply mono; intro i _; simp [due,hz]
    rw [all_zero] at zero; omega

/-- Either the mark has its old cap e+z, or it was turned around and
    the path either ends there or loses z units of the original cap. -/
theorem pointwise (hu : u ≤ 4) (hj : j < u)
    (small : z < threshold u → j+1 ≤ e+z)
    (large : threshold u ≤ z → j+1 ≤ e ∨ j+1+z ≤ u) :
    j+1 ≤ e + extra u j + due u z e j := by
  by_cases hz : z < threshold u
  · have := small hz
    simp only [due,if_pos (And.intro this hz)]
    omega
  specialize large (by omega)
  unfold threshold at hz
  unfold extra
  split at hz <;> split <;> omega

variable (S : Paths n h r r a)
def hitCount (rows : Nat → Row) (i q : Nat) :=
  total n (fun w => rows i w * bill S q w)

structure Offers (A u t : Nat) (z e : Row) (rows : Nat → Row) : Prop where
  room : r ≤ t+A+u
  short : u ≤ 4
  weight : ∀ i, i<n → A + e i ≤ total n (fun w => a w * rows i w)
  once : ∀ i, i<n → ∀ q, q<h → hitCount S rows i q ≤ 1
  chosen : ∀ j, j < r-(t+A) → ∃ i, i<n ∧
    (∀ q, q<h → t+A+j+1 ≤ S.cost q → hitCount S rows i q = 0) ∧
    (z i < threshold u → j+1 ≤ e i + z i) ∧
    (threshold u ≤ z i → j+1 ≤ e i ∨ j+1+z i ≤ u)

theorem payment {z e : Row} {rows : Nat → Row}
    (D : Offers S A u t z e rows) :
    ∃ x, Fits S x ∧ tri (r-t) ≤ tri A + total n (fun i => a i * x i) +
      u/2 + total n (fun i => paid u (z i)) := by
  let p := r-(t+A)
  let good (j i : Nat) := i<n ∧
    (∀ q, q<h → t+A+j+1 ≤ S.cost q → hitCount S rows i q = 0) ∧
    (z i < threshold u → j+1 ≤ e i + z i) ∧
    (threshold u ≤ z i → j+1 ≤ e i ∨ j+1+z i ≤ u)
  have ex (j : Nat) : ∃ i, j<p → good j i := by
    by_cases hj : j<p
    · obtain ⟨i,H⟩ := D.chosen j hj
      exact ⟨i, fun _ => H⟩
    · exact ⟨0,fun h0 => (hj h0).elim⟩
  let P (j : Nat) := Classical.choose (ex j)
  have ok (j : Nat) (hj : j<p) : good j (P j) := Classical.choose_spec (ex j) hj
  let x (w : Nat) := total p (fun j => rows (P j) w)
  have exchange (f : Row) :
      total n (fun w => f w * x w) =
        total p (fun j => total n (fun w => rows (P j) w * f w)) := by
    simp only [x, ←Nested.scale]
    rw [show total n (fun i => total p (fun j => f i * rows (P j) i)) =
        total p (fun j => total n (fun i => f i * rows (P j) i)) from
      flip n p (fun i j => f i * rows (P j) i)]
    simp only [Nat.mul_comm]
  refine ⟨x, ?_, ?_⟩
  · intro q hq
    rw [exchange]
    have lim : total p (fun j => hitCount S rows (P j) q) ≤
        total p (fun j => if S.cost q-(t+A) ≤ j then 1 else 0) := by
      apply mono; intro j hj
      obtain ⟨hi,avoid,_⟩ := ok j hj
      split
      · exact D.once _ hi q hq
      · exact Nat.le_of_eq (avoid _ hq (by omega))
    rw [credits] at lim
    have := S.bound q hq
    unfold hitCount at lim
    dsimp [p] at *
    omega
  · have hu := D.short
    have hp : p ≤ u := by have := D.room; dsimp [p]; omega
    have pay : total p (fun j => total n (fun i => due u (z i) (e i) j)) ≤
        total n (fun i => paid u (z i)) := by
      have swap := flip p n (fun j i => due u (z i) (e i) j)
      unfold box at swap
      rw [swap]; apply mono; intro i _
      exact Nat.le_trans (widen hp) (column hu)
    have small := Nat.le_trans (widen (f:=extra u) hp) (budget hu)
    have gain : total p (fun j => A+j+1) ≤
        total n (fun i => a i*x i) + total p (extra u) +
        total p (fun j => total n (fun i => due u (z i) (e i) j)) := by
      rw [exchange, ←splitSum, ←splitSum]
      apply mono; intro j hj
      obtain ⟨hi,_,sm,lg⟩ := ok j hj
      have step1 := pointwise hu (Nat.lt_of_lt_of_le hj hp) sm lg
      have step2 := Bands.entry (fun i => due u (z i) (e i) j) hi
      have w := D.weight _ hi
      simp only [Nat.mul_comm (a _) (rows _ _)] at w
      dsimp only at step2
      omega
    have add (k : Nat) : tri (A+k) = tri A + total k (fun j => A+j+1) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [←Nat.add_assoc]
        unfold tri at *
        rw [step,ih,step (n:=k) (f:=fun j => A+j+1),Nat.add_assoc]
    have top : tri (r-t) ≤ tri (A+p) := by
      apply widen
      dsimp [p]; omega
    rw [add] at top
    omega

end ShortLoss
