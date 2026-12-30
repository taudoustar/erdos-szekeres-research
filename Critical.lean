import NestedCuts
/-!
Paired rectangles: the square error and the compensation estimates.
See 临界高次项与平方误差.md.  Here d = k-2 and pas x d = binom(x+d,d).
All sums are finite, with zero-based indices.
-/
open Twin
namespace Critical
variable {a d N j r n b c k : Nat}

def tri2 (n : Nat) := n*(n+1)

/-- Twice the triangular identity. The last argument v can count cells
    not covered by either rectangle. -/
theorem square {t E S V v : Nat} (ht : t+t ≤ N)
    (cap : 2*S ≤ tri2 N) (trim : 2*V ≤ tri2 (N-(t+t)))
    (inc : E+v = S+V) : E+v ≤ tri2 (N-t) + t*t := by
  let m := N-(t+t)
  change 2*V ≤ tri2 m at trim
  rw [show N-t = m+t by omega]
  rw [show N = m+t+t by omega] at cap
  simp only [tri2,Nat.mul_add,Nat.add_mul,Nat.mul_one] at cap trim ⊢
  omega

def W (a d j : Nat) := pas (a+j) d
def Q (a d r : Nat) := total r (fun t => t*t*W a d t)

theorem ratio (hj : 0<j)
    (ineq : c*(a+j) ≤ b*(a+j+d)) :
    c*W a d (j-1) ≤ b*W a d j := by
  have eq : (a+j) * W a d j = (a+j+d)*W a d (j-1) := by
    unfold W
    have h := Nested.pas_ratio (a+(j-1)) d
    rw [show a+(j-1)+1=a+j by omega] at h
    exact h
  apply Nat.le_of_mul_le_mul_left _ (show 0<a+j by omega)
  calc
    _ = (c*(a+j))*W a d (j-1) := by ac_rfl
    _ ≤ (b*(a+j+d))*W a d (j-1) := Nat.mul_le_mul_right _ ineq
    _ = _ := by rw [Nat.mul_assoc,←eq]; ac_rfl

theorem large (hr : 9 ≤ r) (hd : 2*r+2*a ≤ d+4) :
    5*Q a d r ≤ 4*W a d (2*r-1) := by
  have R (i : Nat) (hi : i < 2*r-1) :
      9*W a d i ≤ 5*W a d (i+1) :=
    ratio (j:=i+1) (by omega) (by omega)
  have front (l : Nat) (hl : l < r) :
      4*Q a d (l+1) ≤ (r-1)*(r-1)*(9*W a d l) := by
    induction l with
    | zero => simp [Q,step]
    | succ l ih =>
      have h := Nat.le_trans (ih (by omega))
        (Nat.mul_le_mul_left _ (R l (by omega)))
      have z := Nat.mul_le_mul_right (W a d (l+1))
        (Nat.mul_le_mul (show l+1 ≤ r-1 by omega) (show l+1 ≤ r-1 by omega))
      unfold Q at *
      rw [step]
      rw [Nat.mul_left_comm _ 9]
      rw [Nat.mul_left_comm _ 5] at h
      omega
  have back (l : Nat) (hl : l ≤ r) :
      9^l*W a d (r-1) ≤ 5^l*W a d (r-1+l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.pow_succ,Nat.pow_succ, Nat.mul_right_comm _ 9,
        Nat.mul_assoc (5^l), ←Nat.add_assoc (r-1) l 1]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (ih (by omega)))
        (by rw [Nat.mul_right_comm, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (R _ (by omega)))
  have pow (i : Nat) (hi : 9 ≤ i) :
      45*((i-1)*(i-1))*5^i ≤ 16*9^i := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases e : i=8
      · rw [e]; decide
      have w : 5*(i*i) ≤ 9*((i-1)*(i-1)) := by
        have m : 4*i ≤ 5*(i-1) := by omega
        have h := Nat.mul_le_mul m m
        rw [show 4*i*(4*i)=16*(i*i) by rw [Nat.mul_mul_mul_comm],
            show 5*(i-1)*(5*(i-1))=25*((i-1)*(i-1)) by rw [Nat.mul_mul_mul_comm]] at h
        omega
      rw [Nat.add_sub_cancel,Nat.pow_succ,Nat.pow_succ]
      have u := Nat.mul_le_mul_right (5^i) w
      have v := ih (by omega)
      rw [Nat.mul_assoc 5,Nat.mul_assoc 9] at u
      rw [Nat.mul_assoc 45] at v
      rw [Nat.mul_assoc 45,←Nat.mul_assoc (i*i),←Nat.mul_assoc 16]
      omega
  have f := front (r-1) (by omega)
  rw [show r-1+1=r by omega] at f
  have g := back r (Nat.le_refl r)
  rw [show r-1+r=2*r-1 by omega] at g
  apply Nat.le_of_mul_le_mul_left _ (show 0<4*9^r from Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  calc
    _ = (5*9^r)*(4*Q a d r) := by ac_rfl
    _ ≤ (5*9^r)*((r-1)*(r-1)*(9*W a d (r-1))) := Nat.mul_le_mul_left _ f
    _ = (45*((r-1)*(r-1)))*(9^r*W a d (r-1)) := by
      rw [show 45=5*9 by decide]; ac_rfl
    _ ≤ (45*((r-1)*(r-1)))*(5^r*W a d (2*r-1)) := Nat.mul_le_mul_left _ g
    _ ≤ (16*9^r)*W a d (2*r-1) := by
      rw [←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (pow r hr)
    _ = _ := by rw [show 16=4*4 by decide]; ac_rfl

theorem small (hr : r ≤ 8) (hd : 2*r+2*a ≤ d+4)
    (strict : 2*r ≤ d+3 ∨ 6 ≤ r) : 5*Q a d r ≤ 4*W a d (2*r-1) := by
  by_cases low : r ≤ 1
  · have h := widen (f:=fun t => t*t*W a d t) low
    simp only [step,base,Nat.zero_mul,Nat.add_zero] at h
    unfold Q
    omega
  have c : r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 := by omega
  rcases c with h | h | h | h | h | h | h
  · subst r
    have t2 : 3*W a d 1 ≤ 2*W a d 2 := ratio (j:=2) (by decide) (by omega)
    have t3 : 4*W a d 2 ≤ 3*W a d 3 := ratio (j:=3) (by decide) (by omega)
    simp only [Q, step, base, Nat.zero_mul, Nat.zero_add, Nat.reduceMul, Nat.reduceSub]
    omega
  · subst r
    have t2 : 7*W a d 1 ≤ 3*W a d 2 := ratio (j:=2) (by decide) (by omega)
    have t3 : 2*W a d 2 ≤ 1*W a d 3 := ratio (j:=3) (by decide) (by omega)
    have t4 : 7*W a d 3 ≤ 4*W a d 4 := ratio (j:=4) (by decide) (by omega)
    have t5 : 8*W a d 4 ≤ 5*W a d 5 := ratio (j:=5) (by decide) (by omega)
    simp only [Q, step, base, Nat.zero_mul, Nat.zero_add, Nat.reduceMul, Nat.reduceSub]
    omega
  · subst r
    have t2 : 3*W a d 1 ≤ 1*W a d 2 := ratio (j:=2) (by decide) (by omega)
    have t3 : 5*W a d 2 ≤ 2*W a d 3 := ratio (j:=3) (by decide) (by omega)
    have t4 : 11*W a d 3 ≤ 5*W a d 4 := ratio (j:=4) (by decide) (by omega)
    have t5 : 2*W a d 4 ≤ 1*W a d 5 := ratio (j:=5) (by decide) (by omega)
    have t6 : 11*W a d 5 ≤ 6*W a d 6 := ratio (j:=6) (by decide) (by omega)
    have t7 : 12*W a d 6 ≤ 7*W a d 7 := ratio (j:=7) (by decide) (by omega)
    simp only [Q, step, base, Nat.zero_mul, Nat.zero_add, Nat.reduceMul, Nat.reduceSub]
    omega
  · subst r
    have t2 : 3*W a d 1 ≤ 1*W a d 2 := ratio (j:=2) (by decide) (by omega)
    have t3 : 3*W a d 2 ≤ 1*W a d 3 := ratio (j:=3) (by decide) (by omega)
    have t4 : 13*W a d 3 ≤ 5*W a d 4 := ratio (j:=4) (by decide) (by omega)
    have t5 : 7*W a d 4 ≤ 3*W a d 5 := ratio (j:=5) (by decide) (by omega)
    have t6 : 15*W a d 5 ≤ 7*W a d 6 := ratio (j:=6) (by decide) (by omega)
    have t7 : 2*W a d 6 ≤ 1*W a d 7 := ratio (j:=7) (by decide) (by omega)
    have t8 : 15*W a d 7 ≤ 8*W a d 8 := ratio (j:=8) (by decide) (by omega)
    have t9 : 16*W a d 8 ≤ 9*W a d 9 := ratio (j:=9) (by decide) (by omega)
    simp only [Q, step, base, Nat.zero_mul, Nat.zero_add, Nat.reduceMul, Nat.reduceSub]
    omega
  · subst r
    have t2 : 3*W a d 1 ≤ 1*W a d 2 := ratio (j:=2) (by decide) (by omega)
    have t3 : 3*W a d 2 ≤ 1*W a d 3 := ratio (j:=3) (by decide) (by omega)
    have t4 : 3*W a d 3 ≤ 1*W a d 4 := ratio (j:=4) (by decide) (by omega)
    have t5 : 13*W a d 4 ≤ 5*W a d 5 := ratio (j:=5) (by decide) (by omega)
    have t6 : 7*W a d 5 ≤ 3*W a d 6 := ratio (j:=6) (by decide) (by omega)
    have t7 : 15*W a d 6 ≤ 7*W a d 7 := ratio (j:=7) (by decide) (by omega)
    have t8 : 2*W a d 7 ≤ 1*W a d 8 := ratio (j:=8) (by decide) (by omega)
    have t9 : 17*W a d 8 ≤ 9*W a d 9 := ratio (j:=9) (by decide) (by omega)
    have t10 : 9*W a d 9 ≤ 5*W a d 10 := ratio (j:=10) (by decide) (by omega)
    have t11 : 19*W a d 10 ≤ 11*W a d 11 := ratio (j:=11) (by decide) (by omega)
    simp only [Q, step, base, Nat.zero_mul, Nat.zero_add, Nat.reduceMul, Nat.reduceSub]
    omega
  · subst r
    have t2 : 3*W a d 1 ≤ 1*W a d 2 := ratio (j:=2) (by decide) (by omega)
    have t3 : 3*W a d 2 ≤ 1*W a d 3 := ratio (j:=3) (by decide) (by omega)
    have t4 : 3*W a d 3 ≤ 1*W a d 4 := ratio (j:=4) (by decide) (by omega)
    have t5 : 3*W a d 4 ≤ 1*W a d 5 := ratio (j:=5) (by decide) (by omega)
    have t6 : 8*W a d 5 ≤ 3*W a d 6 := ratio (j:=6) (by decide) (by omega)
    have t7 : 17*W a d 6 ≤ 7*W a d 7 := ratio (j:=7) (by decide) (by omega)
    have t8 : 9*W a d 7 ≤ 4*W a d 8 := ratio (j:=8) (by decide) (by omega)
    have t9 : 19*W a d 8 ≤ 9*W a d 9 := ratio (j:=9) (by decide) (by omega)
    have t10 : 2*W a d 9 ≤ 1*W a d 10 := ratio (j:=10) (by decide) (by omega)
    have t11 : 21*W a d 10 ≤ 11*W a d 11 := ratio (j:=11) (by decide) (by omega)
    have t12 : 11*W a d 11 ≤ 6*W a d 12 := ratio (j:=12) (by decide) (by omega)
    have t13 : 23*W a d 12 ≤ 13*W a d 13 := ratio (j:=13) (by decide) (by omega)
    simp only [Q, step, base, Nat.zero_mul, Nat.zero_add, Nat.reduceMul, Nat.reduceSub]
    omega
  · subst r
    have t2 : 3*W a d 1 ≤ 1*W a d 2 := ratio (j:=2) (by decide) (by omega)
    have t3 : 3*W a d 2 ≤ 1*W a d 3 := ratio (j:=3) (by decide) (by omega)
    have t4 : 3*W a d 3 ≤ 1*W a d 4 := ratio (j:=4) (by decide) (by omega)
    have t5 : 3*W a d 4 ≤ 1*W a d 5 := ratio (j:=5) (by decide) (by omega)
    have t6 : 3*W a d 5 ≤ 1*W a d 6 := ratio (j:=6) (by decide) (by omega)
    have t7 : 19*W a d 6 ≤ 7*W a d 7 := ratio (j:=7) (by decide) (by omega)
    have t8 : 5*W a d 7 ≤ 2*W a d 8 := ratio (j:=8) (by decide) (by omega)
    have t9 : 7*W a d 8 ≤ 3*W a d 9 := ratio (j:=9) (by decide) (by omega)
    have t10 : 11*W a d 9 ≤ 5*W a d 10 := ratio (j:=10) (by decide) (by omega)
    have t11 : 23*W a d 10 ≤ 11*W a d 11 := ratio (j:=11) (by decide) (by omega)
    have t12 : 2*W a d 11 ≤ 1*W a d 12 := ratio (j:=12) (by decide) (by omega)
    have t13 : 25*W a d 12 ≤ 13*W a d 13 := ratio (j:=13) (by decide) (by omega)
    have t14 : 13*W a d 13 ≤ 7*W a d 14 := ratio (j:=14) (by decide) (by omega)
    have t15 : 9*W a d 14 ≤ 5*W a d 15 := ratio (j:=15) (by decide) (by omega)
    simp only [Q, step, base, Nat.zero_mul, Nat.zero_add, Nat.reduceMul, Nat.reduceSub]
    omega

/-- The main one-layer estimate. With d=k-2, it covers k ≥ N+2a-2
    except a=0, k=N-2 even and k<10. -/
theorem fifths (hd : N+2*a ≤ d+4)
    (strict : 2*(N/2) ≤ d+3 ∨ 12 ≤ N) :
    5*Q a d (N/2) ≤ 4*W a d (N-1) := by
  have h : 5*Q a d (N/2) ≤ 4*W a d (2*(N/2)-1) := by
    by_cases low : N/2 ≤ 8
    · exact small low (by omega) (by omega)
    · exact large (by omega) (by omega)
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nested.pas_left (by omega) _))

def outside (k : Nat) := Q 0 (k-2) ((k+2)/2)
def inside (k : Nat) := Q 1 (k-2) (k/2)
def unit0 (k : Nat) := pas (k+1) (k-2)
def unit1 (k : Nat) := pas k (k-2)
def extra (k : Nat) := if k=6 then 35 else 0

theorem factor (hk : 2 ≤ k) : unit0 k ≤ (k-1)*unit1 k := by
  by_cases e : k=2
  · rw [e]; decide
  have h : unit0 k ≤ 2*unit1 k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<k+1 by omega)
    unfold unit0 unit1
    rw [Nested.pas_ratio,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (by omega))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem twoLayers (hk : 2 ≤ k) :
    outside k + (k-1)*inside k ≤ (k-1)*unit1 k + (k-1)*extra k := by
  by_cases e : k ≤ 8
  · have cases : k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
    rcases cases with v|v|v|v|v|v|v <;> rw [v] <;> decide +kernel
  have h : 5*outside k ≤ 4*unit0 k := by
    have z := fifths (a:=0) (d:=k-2) (N:=k+2) (by omega) (by omega)
    simpa only [outside,unit0,W,Nat.zero_add,Nat.add_sub_cancel] using z
  have g : 5*inside k ≤ 4*unit1 k := by
    have z := fifths (a:=1) (d:=k-2) (N:=k) (by omega) (by omega)
    simpa only [inside,unit1,W,show 1+(k-1)=k by omega] using z
  have h' : 4*unit0 k ≤ (k-1)*unit1 k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<k+1 by omega)
    unfold unit0 unit1
    rw [Nat.mul_left_comm _ 4,Nested.pas_ratio,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (show 4*(k+1+(k-2)) ≤ (k+1)*8 by omega)
      (Nat.mul_le_mul_left _ (by omega)))
  have g' := Nat.mul_le_mul_left (k-1) g
  rw [Nat.mul_left_comm _ 5,Nat.mul_left_comm _ 4] at g'
  omega

theorem emptyInside (hk : 2 ≤ k) :
    outside k + unit0 k ≤ 2*((k-1)*unit1 k) := by
  have h := twoLayers hk
  have h' := factor hk
  by_cases e : k=6
  · rw [e]; decide +kernel
  simp only [extra,if_neg e,Nat.mul_zero] at h
  omega

end Critical
