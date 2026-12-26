import Std
/-!
Arithmetic for the improved selection of half of a point set.
pack handles 2*m>3*K. small handles K<m and 2*m≤3*K.
borrow checks the two nontrivial cases when building a ten-point group.
The geometric implications are proved separately in the text.
-/


namespace HalfPlan

def f8 (K : Nat) := (3*K+10)/2
def f10 (K : Nat) := K-1+f8 K

theorem pack (K m d : Nat) (hk : 3 ≤ K) (hd : 1 ≤ d)
    (eq : 2*m = 3*K+d) (bound : 46*m ≤ 75*K+1 ∧ (K=8 ∨ K=13 ∨ K=19 → 46*m+10 ≤ 75*K)) :
    ∃ a p b c : Nat, 5 ≤ K ∧ p ≤ 1 ∧ 10*a+11*p+8*b+6*c=m ∧
      4*a+4*p+3*b+2*c+K=m ∧
      (0<a → f10 K+10*a ≤ 2*m+9) ∧
      (0<p → 2*K+7+10*a ≤ 2*m-1) ∧
      (0<b → f8 K + 10*a + 11*p + 8*b ≤ 2*m+7) ∧
      (0<c → K+3+m ≤ 2*m+5) := by
  let t := m - K
  let a := (5*d+3-K)/4
  let p := (t+d)%2
  let b := d-2*a-p
  let c := (t-4*a-4*p-3*b)/2
  have casesK : 46*m+10 ≤ 75*K ∨ 20 ≤ K ∨ K=5 ∨ K=16 := by
    by_cases d1 : d=1 <;> first | omega | skip
    by_cases d2 : d=2 <;> first | omega | skip
    by_cases d3 : d=3 <;> first | omega | skip
    by_cases d4 : d=4 <;> omega
  refine ⟨a,p,b,c,?_⟩
  unfold f10 f8
  dsimp [a,p,b,c,t]
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_,by omega,by omega⟩
  rcases casesK with h|h|h|h
  · omega
  rotate_left
  · omega
  · omega
  by_cases h1 : d≤5
  · by_cases h2 : d=5
    · by_cases h3 : K=21 <;> omega
    omega
  omega


theorem small (K m : Nat) (hk : 3≤K) (lo : K<m) (hi : 2*m≤3*K) :
    ∃ a b c : Nat, a≤1 ∧ b≤1 ∧ 4*a+9*b+6*c ≤ m ∧ a+3*b+2*c+K=m ∧
      (0<a → K+2 ≤ 2*m-1) ∧
      (0<b → K+7+4*a ≤ 2*m-1) ∧
      (0<c → K+3+m ≤ 2*m+5) := by
  by_cases q : 2*m = 3*K ∧ (m-K)%2 = 1
  · refine ⟨0,1,(m-K-3)/2,?_⟩
    omega
  · refine ⟨(m-K)%2,0,(m-K)/2,?_⟩
    omega

theorem borrow (K h : Nat) (hk : 5 ≤ K) (hh : h ≤ K+1)
    (pos : h ≥ K) :
    let d := h-(K-1)
    let I := f10 K-h
    1 ≤ d ∧ d ≤ 2 ∧ 2*(d+1) ≤ h ∧ I+d=f8 K ∧ (d+1)*I < (8-d)*h := by
  unfold f10 f8
  dsimp
  by_cases q : h=K
  · subst h
    rw [show K - (K-1) = 1 by omega]
    omega
  · rw [show h-(K-1) = 2 by omega]
    omega

end HalfPlan

