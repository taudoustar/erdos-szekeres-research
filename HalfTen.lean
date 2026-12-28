import Std
/-!
Integer arithmetic for selecting half using 10-, 12- and 13-point witnesses.
The geometric and finite local results are separate. For 2*m ≤ 3*K see
HalfPlan.small. For larger m split on 5*K ≤ 3*m + m%2.
-/


namespace HalfTen

def g (K : Nat) := min (2*K+4) ((3*K+20)/2)
def offset (K : Nat) := if K ≥ 24 then 2 else 1
def h (K : Nat) := K-offset K+g K

def Bound (K m : Nat) := 68*m+24*(m%2) ≤ 115*K+7

theorem uniform (K m : Nat) (hm : 68*m+17 ≤ 115*K) : Bound K m := by
  unfold Bound
  omega

theorem monotone {K n m : Nat} (l : m ≤ n) (b : Bound K n) : Bound K m := by
  unfold Bound at *
  by_cases eq : m=n <;> omega

theorem borrow (K j : Nat) (hk : 5 ≤ K) (hj : j ≤ K+1) (lo : K-offset K < j) :
    let s := j-(K-offset K)
    let I := h K-j
    1≤s ∧ s≤3 ∧ 2*(s+1)≤j ∧ I+s=g K ∧ (s+1)*I < (10-s)*j := by
  dsimp [h,g,offset] at *
  have stages : j - (K - if K ≥ 24 then 2 else 1) = 1 ∨
      j - (K - if K ≥ 24 then 2 else 1) = 2 ∨
      j - (K - if K ≥ 24 then 2 else 1) = 3 := by
    by_cases high : K≥24 <;> simp [high] at * <;> omega
  rcases stages with e|e|e <;> rw [e] <;> by_cases high : K≥24 <;>
    simp only [high, if_true, if_false] at lo e ⊢ <;> omega

theorem large (K m : Nat) (hk : 3≤K) (lo : 3*K<2*m) (hi : Bound K m) : 5≤K := by
  unfold Bound at *
  by_cases k : K=3 <;> omega

theorem dense (K m : Nat) (hk : 3≤K) (lo : 3*K<2*m) (hi : Bound K m)
    (z : 5*K ≤ 3*m+m%2) :
    ∃ a p b : Nat, 5≤K ∧ p ≤ 1 ∧ 12*a+13*p+10*b=m ∧
       5*a+5*p+4*b+K=m ∧
       (0<a → h K+12*a ≤ 2*m+11) ∧
       (0<p → g K + 4 + 12*a + 13*p ≤ 2*m+12) ∧
       (0<b → g K + m ≤ 2*m+9) := by
  have base := large K m hk lo hi
  unfold Bound at hi
  have good : 7*m+5*(m%2) ≤ 12*K := by
    by_cases k : K≤7
    · by_cases x : K=5 <;> first | omega | skip
      by_cases y : K=6 <;> omega
    by_cases p : m%2=0 <;> omega
  refine ⟨3*m+m%2-5*K,m%2,(12*K-(7*m+5*(m%2)))/2,?_⟩
  unfold h g offset
  refine ⟨base,by omega,by omega,by omega,?_,?_,by omega⟩
  · split
    · omega
    have tight : 68*m + 24*(m%2) ≤ 115*K + 5 := by
      by_cases low : 13*(m/2) + 9*(m%2) ≤ 11*K <;> omega
    omega
  · by_cases gap : 2*m≥3*K+3
    · omega
    by_cases k : K≤9 <;> omega

theorem sparse (K m : Nat) (hk : 3≤K) (lo : 3*K<2*m) (hi : Bound K m)
    (z : 3*m+m%2 < 5*K) :
    ∃ b j r : Nat, 5≤K ∧ j≤3 ∧ 10*b+r≤m ∧ 4*b+j+K=m ∧
       (0<b → g K + 10*b ≤ 2*m+9) ∧
       ((j=0 ∧ r=0) ∨ (j=1 ∧ r=4 ∧ K+2 + 10*b ≤ 2*m-1) ∨
        (j=2 ∧ r=6 ∧ K+3 + 10*b ≤ 2*m-1) ∨
        (j=3 ∧ r=8 ∧ (3*K+10)/2 + 10*b ≤ 2*m-1)) := by
  have base := large K m hk lo hi
  let b := (m-K)/4
  let j := (m-K)%4
  refine ⟨b,j,if j=0 then 0 else 2*j+2,?_⟩
  dsimp [b,j,g]
  split <;> omega

end HalfTen

