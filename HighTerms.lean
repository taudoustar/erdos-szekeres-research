import NestedCuts

/-!
Numerical part of 任意方向的高次项.md.  All weights are natural numbers.
The argument bounds finite sums directly, without a library for real series.
-/

open Twin
namespace HighTerms
variable {N a d j l n b c S : Nat}

/-- d = k-2, N = M-2a. The factor common to a whole group is suppressed. -/
def wt (N a d u : Nat) := pas (N+a-u) d
def cost (u : Nat) := u*(u+1)

theorem ratio (hj : j<N)
    (num : c*(N+a-j) ≤ b*(N+a-j+d)) :
    c*wt N a d (j+1) ≤ b*wt N a d j := by
  have hr : (N+a-j) * wt N a d j = (N+a-j+d)*wt N a d (j+1) := by
    unfold wt
    conv => lhs; rw [show N+a-j=N+a-(j+1)+1 by omega]
    rw [Nested.pas_ratio]
    rw [show N+a-(j+1)+1=N+a-j by omega]
  apply Nat.le_of_mul_le_mul_left _ (show 0<N+a-j by omega)
  calc
    _ = (c*(N+a-j))*wt N a d (j+1) := by ac_rfl
    _ ≤ (b*(N+a-j+d))*wt N a d (j+1) := Nat.mul_le_mul_right _ num
    _ = _ := by rw [Nat.mul_assoc, ←hr]; ac_rfl

theorem series (w P : Row) (hc : 0 < c)
    (eq : ∀ u, c*P u = c*(S*cost u)+b*P (u+1))
    (r : ∀ u, l ≤ u → u<N → c*w (u+1) ≤ b*w u)
    (size : l+n ≤ N) :
    S * total n (fun i => cost (l+i)*w (l+i)) + P (l+n)*w (l+n) ≤
      P l * w l := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (by omega)
    have e : S*(cost (l+n)*w (l+n))+P (l+n+1)*w (l+n+1) ≤
        P (l+n)*w (l+n) := by
      apply Nat.le_of_mul_le_mul_left _ hc
      calc
        _ = c*(S*cost (l+n))*w (l+n)+
            P (l+n+1)*(c*w (l+n+1)) := by simp only [Nat.mul_add]; ac_rfl
        _ ≤ c*(S*cost (l+n))*w (l+n)+
            P (l+n+1)*(b*w (l+n)) := by
              exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (r _ (by omega) (by omega))) _
        _ = _ := by rw [← Nat.mul_assoc c (P _),eq,Nat.add_mul]; ac_rfl
    rw [step,Nat.mul_add,← Nat.add_assoc l n 1]
    omega

def small (u : Nat) := 2420*(u*u)+6380*u+7200
def large (u : Nat) := 234*(u*u)+780*u+1183

theorem smallEq (u : Nat) :
    20*small u = 20*(1331*cost u)+9*small (u+1) := by
  simp only [small,cost,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
  omega

theorem largeEq (u : Nat) :
    13*large u = 13*(108*cost u)+7*large (u+1) := by
  simp only [large,cost,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
  omega

theorem tailSmall (low : 11 ≤ N) (high : N ≤ 14) (hd : N+2*a ≤ d+3) :
    total (N-7) (fun i => cost (7+i)*wt N a d (7+i)) < 2*wt N a d 1 := by
  have stepRatio : ∀ u, 5 ≤ u → u<N → 20*wt N a d (u+1) ≤ 9*wt N a d u :=
    fun u _ h => ratio h (by omega)
  have e := series (n:=N-7) (l:=7) _ small (by decide : 0 < 20)
    smallEq (fun u h hn => stepRatio u (by omega) hn) (by omega)
  have t1 : 9*wt N a d 2 ≤ 5*wt N a d 1 := ratio (by omega) (by omega)
  have t2 : 17*wt N a d 3 ≤ 9*wt N a d 2 := ratio (by omega) (by omega)
  have t3 : 2*wt N a d 4 ≤ wt N a d 3 := by
    rw [← Nat.one_mul (wt N a d 3)]
    exact ratio (by omega) (by omega)
  have t4 : 2*wt N a d 5 ≤ wt N a d 4 := by
    rw [← Nat.one_mul (wt N a d 4)]
    exact ratio (by omega) (by omega)
  have t5 := stepRatio 5 (by decide) (by omega)
  have t6 := stepRatio 6 (by decide) (by omega)
  have p : 0 < wt N a d 1 := Nested.pos _ _
  simp only [Nat.reduceAdd] at t5 t6
  rw [show small 7 = 170440 by decide] at e
  omega

theorem tailLarge (low : 15 ≤ N) (hd : N+2*a ≤ d+3) :
    total (N-9) (fun i => cost (9+i)*wt N a d (9+i)) < 2*wt N a d 1 := by
  have stepRatio : ∀ u, 1 ≤ u → u<N → 13*wt N a d (u+1) ≤ 7*wt N a d u :=
    fun u _ h => ratio h (by omega)
  have e := series (n:=N-9) (l:=9) _ large (by decide : 0 < 13)
    largeEq (fun u h hn => stepRatio u (by omega) hn) (by omega)
  have t1 := stepRatio 1 (by decide) (by omega)
  have t2 := stepRatio 2 (by decide) (by omega)
  have t3 := stepRatio 3 (by decide) (by omega)
  have t4 := stepRatio 4 (by decide) (by omega)
  have t5 := stepRatio 5 (by decide) (by omega)
  have t6 := stepRatio 6 (by decide) (by omega)
  have t7 := stepRatio 7 (by decide) (by omega)
  have t8 := stepRatio 8 (by decide) (by omega)
  have p : 0 < wt N a d 1 := Nested.pos _ _
  simp only [Nat.reduceAdd] at t1 t2 t3 t4 t5 t6 t7 t8
  rw [show large 9 = 27157 by decide] at e
  omega

theorem join (l n : Nat) (f : Row) :
    total (l+n) f = total l f + total n (fun i => f (l+i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [←Nat.add_assoc l n 1,step,ih,step, Nat.add_assoc]

def weighted (w f : Row) (u : Nat) := f u * w u

theorem budget (f w : Row) (hl : 2 ≤ l) (hu : l ≤ N)
    (early : ∀ u, u<l → f u ≤ cost u) (save : f 1 ≤ 1)
    (rough : ∀ u, u<N → 2*f u ≤ 3*cost u)
    (room : total (N-l) (fun i => cost (l+i)*w (l+i)) < 2*w 1) :
    total N (weighted w f) < total N (weighted w cost) := by
  have seg (k : Nat) (hk : 2 ≤ k) (h : k ≤ l) :
      total k (weighted w f) + w 1 ≤ total k (weighted w cost) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases e : k=1
      · have a0 : f 0 = 0 := Nat.eq_zero_of_le_zero (early 0 (by omega))
        have a1 := Nat.mul_le_mul_right (w 1) save
        rw [e]
        simp only [step,base,weighted,a0,cost,Nat.reduceAdd,Nat.zero_mul,Nat.one_mul]
        omega
      have h₀ := ih (by omega) (by omega)
      have h₁ : weighted w f k ≤ weighted w cost k :=
        Nat.mul_le_mul_right _ (early _ (by omega))
      rw [step,step]
      omega
  have front := seg l hl (Nat.le_refl _)
  have rear : 2*total (N-l) (fun i => weighted w f (l+i)) ≤
      3*total (N-l) (fun i => weighted w cost (l+i)) := by
    rw [←Nested.scale, ←Nested.scale]
    apply mono
    intro i hi
    unfold weighted
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (rough _ (by omega))
  change total (N-l) (fun i => weighted w cost (l+i)) < 2*w 1 at room
  have pieces (v : Row) : total N v = total l v + total (N-l) (fun i => v (l+i)) := by
    have z := join l (N-l) v
    rw [show l+(N-l)=N by omega] at z
    exact z
  rw [pieces,pieces (weighted w cost)]
  omega

/-- f(u) is the paired sum at t=N-u, with f(0)=0.
    The hypotheses are the large-t bound, the deficit at u=1,
    and the two separate estimates for the remaining values of u. -/
theorem compensated (low : 11 ≤ N) (hd : N+2*a ≤ d+3) (f : Row)
    (early : ∀ u, 2*u ≤ N+1 → f u ≤ cost u) (save : f 1 ≤ 1)
    (rough : ∀ u, u<N → 2*f u ≤ 3*cost u) :
    total N (weighted (wt N a d) f) < total N (weighted (wt N a d) cost) := by
  by_cases h : N ≤ 14
  · exact budget _ _ (l:=7) (by decide) (by omega) (fun u _ => early u (by omega))
      save rough (tailSmall low h hd)
  · exact budget _ _ (l:=9) (by decide) (by omega) (fun u _ => early u (by omega))
      save rough (tailLarge (by omega) hd)

end HighTerms
