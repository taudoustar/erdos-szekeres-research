import StrongArcs
/-! Arithmetic of 一列两侧的容量.md. -/
namespace SplitColumn
open Twin StrongArcs
variable {t y d u k i r : Nat}

/-- Walk up from k, with enough fuel to reach t+1. We use the doubled
version of B_t(t+1) ≤ B_t(t+1-k)+B_t(y)+d. -/
def twiceB (t y : Nat) := y*(y+1) - (y-t)*(y-t+1)
def target (t k d : Nat) := twiceB t (t+1) - (twiceB t (t+1-k)+2*d)
def seek (t m : Nat) : Nat → Nat → Nat
  | 0, i => i
  | n+1, i => if m ≤ twiceB t i then i else seek t m n (i+1)

theorem found {m : Nat} (n : Nat) (h : m ≤ twiceB t y) (hi : i ≤ y) :
    seek t m n i ≤ y := by
  induction n generalizing i with
  | zero => exact hi
  | succ n ih =>
    rw [seek]
    split
    · exact hi
    · have : i ≠ y := by intro e; subst i; contradiction
      exact ih (by omega)

def units (t u d k : Nat) :=
  (seek t (target t k d) (t+1-k) k - u) - (k-u)
def lhs (t u d : Nat) := d + total (t-1) (fun i => units t u d (i+2))
def goal (t u : Nat) := (u-1)*t+1

theorem col (h : k ≤ y)
    (lim : twiceB t (t+1) ≤ twiceB t (t+1-k) + 2*d + twiceB t y) :
    units t u d k ≤ (y-u)-(k-u) := by
  have v := found (t:=t) (m:=target t k d) (t+1-k)
    (show target t k d ≤ twiceB t y by unfold target; omega) h
  unfold units
  omega

def test (t : Nat) : Bool :=
  let u := 1+t/4
  (List.range (goal t u)).all fun d => decide (goal t u ≤ lhs t u d)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
theorem finite : (List.range 16).all (fun i => test (i+4)) = true := by
  decide +kernel

theorem small (lo : 4 ≤ t) (hi : t < 20) (e Y : Row)
    (cap : ∀ i, i < t-1 →
      i+2 ≤ Y i ∧
      twiceB t (t+1) ≤ twiceB t (t+1-(i+2)) + 2*d + twiceB t (Y i) ∧
      Y i - (1+t/4) ≤ e i + (i+2-(1+t/4))) :
    goal t (1+t/4) ≤ d+total (t-1) e := by
  by_cases hd : d < goal t (1+t/4)
  · have ht := List.all_eq_true.mp finite (t-4) (List.mem_range.mpr (by omega))
    rw [show t-4+4=t by omega] at ht
    unfold test at ht
    have hv := List.all_eq_true.mp ht d (List.mem_range.mpr hd)
    have v : goal t (1+t/4) ≤ lhs t (1+t/4) d := of_decide_eq_true hv
    refine Nat.le_trans v (Nat.add_le_add_left (mono ?_) d)
    intro i hi
    obtain ⟨le,h,k⟩ := cap i hi
    have := col (u:=1+t/4) le h
    omega
  · omega

theorem average {a b x y g : Nat} (ha : 0 < a) (hb : 0 < b)
    (left : g ≤ a*x) (right : g ≤ b*y) :
    4*g ≤ (a+b)*(x+y) := by
  have square (p q : Nat) : 4*(p*q) ≤ (p+q)*(p+q) := by
    have aux (r s : Nat) (h : r ≤ s) : 4*(r*s) ≤ (r+s)*(r+s) := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      simp only [Nat.mul_add,Nat.add_mul]
      rw [Nat.mul_comm d r]
      omega
    rcases Nat.le_total p q with h|h
    · exact aux _ _ h
    · rw [Nat.mul_comm p q,Nat.add_comm p q]
      exact aux _ _ h
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos ha hb)
  calc
    a*b*(4*g) = 4*(a*b)*g := by ac_rfl
    _ ≤ (a+b)*(a+b)*g := Nat.mul_le_mul_right _ (square a b)
    _ = (a+b)*(b*g+a*g) := by rw [Nat.mul_assoc,Nat.add_comm a b,Nat.add_mul b a g]
    _ ≤ (a+b)*(b*(a*x)+a*(b*y)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ left)
          (Nat.mul_le_mul_left _ right))
    _ = a*b*((a+b)*(x+y)) := by
      rw [← Nat.mul_assoc b a x, ← Nat.mul_assoc a b y, Nat.mul_comm b a, ← Nat.mul_add]
      ac_rfl

theorem priceStep (h : t+1 ≤ r) (hu : u ≤ t) (pos : 1 ≤ u) :
    band t r ≤ band t (r-u) + min t (r-u) + goal t u := by
  have diff (n z : Nat) :
      band t (z+n) ≤ band t z + n*t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc,stepB,Nat.succ_mul]
      omega
  unfold goal
  by_cases one : u=1
  · rw [one]
    have k := stepB t (r-1)
    rw [show r-1+1=r by omega] at k
    simp
    omega
  have split : band t r ≤ band t (r-u+2)+(u-2)*t := by
    simpa only [show r-u+2+(u-2)=r by omega] using diff (u-2) (r-u+2)
  rw [show r-u+2=r-u+1+1 by omega] at split
  have small := stepB t (r-u)
  have large := stepB t (r-u+1)
  rw [show u-1=u-2+1 by omega, Nat.succ_mul]
  omega

theorem baseSum (h : u ≤ r) :
    total r (fun j => min t (j+1-u)) = band t (r-u) := by
  induction r with
  | zero => simp [band]
  | succ r ih =>
    by_cases g : u ≤ r
    · rw [step,ih g,show r+1-u=r-u+1 by omega,stepB]
    · rw [show r+1-u=0 by omega]
      refine Eq.trans (b:=total (r+1) (fun _ => 0)) ?_ ?_
      · exact Twin.congr fun i hi => by omega
      · rw [all_zero]
        rfl

end SplitColumn
