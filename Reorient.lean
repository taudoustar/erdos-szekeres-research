import Std

/-!
  The path replacement in 区间重排与任意截断.md. Positions start at zero,
  k is the exclusive end of a block. D i k counts the vertices in the
  longest descending subsequence starting at i and stopping before k.
-/

namespace Reorient
inductive Chain (z : Nat → Nat) (b : Nat) : Nat → Nat → Prop
| last {i} (hi : i < b) : Chain z b i 0
| next {i j l} (lt : i < j) (rise : z i < z j)
    (tail : Chain z b j l) : Chain z b i (l+1)

variable {z : Nat → Nat} {n b i j l : Nat}

theorem Chain.start (u : Chain z b i l) : i < b := by
  induction u with
  | last h => exact h
  | next _ _ _ ih => omega

theorem Chain.move (u : Chain z b j l) (h : i ≤ j) (w : z i ≤ z j) :
    Chain z b i l := by
  cases u with
  | last h' => exact .last (by omega)
  | next _ _ t => exact .next (by omega) (by omega) t

theorem Chain.steps (u : Chain z b i l) : ∃ j, j < b ∧ z i + l ≤ z j := by
  induction u with
  | last e => exact ⟨_,e,by omega⟩
  | next _ _ _ ih =>
    obtain ⟨j,h,k⟩ := ih
    exact ⟨j,h,by omega⟩

/-- Direct recurrence and attainment conditions. endAt includes the last block. -/
structure Table where
  n : Nat
  endAt : Nat → Prop
  bounded : ∀ k, endAt k → k ≤ n
  x : Nat → Nat
  D : Nat → Nat → Nat
  P : Nat → Nat
  z : Nat → Nat
  distinct : ∀ i j, i < j → j < n → x i ≠ x j
  positive : ∀ i k, i < k → endAt k → 1 ≤ D i k
  follow : ∀ i j k, i < j → j < k → endAt k → x j < x i → D j k < D i k
  attain : ∀ i k, i < k → endAt k → 2 ≤ D i k →
    ∃ u, i < u ∧ u < k ∧ x u < x i ∧ D i k = D u k + 1
  mono : ∀ a b, endAt a → endAt b → a ≤ b → P a ≤ P b
  lower : ∀ i k, i < k → endAt k → z i + D i k ≤ P k + 1
  tight : ∀ i, i < n → ∃ k, i < k ∧ endAt k ∧ z i + D i k = P k + 1

namespace Table
variable (T : Table)

theorem before (h : i < j) (u : j < T.n) (w : T.x j < T.x i) :
    T.z i < T.z j := by
  obtain ⟨k,r,e,t⟩ := T.tight j u
  have m := T.follow i j k h r e w
  have p := T.lower i k (by omega) e
  omega

theorem repair {k : Nat} (ij : i < j) (rise : T.z i < T.z j)
    (jk : j < k) (e : T.endAt k) (w : T.z i + T.D i k = T.P k + 1) :
    ∃ u, i < u ∧ u ≤ j ∧ T.x u < T.x i ∧ T.z u ≤ T.z j := by
  by_cases h : T.x j < T.x i
  · exact ⟨j,ij,by omega,h,by omega⟩
  have ne := T.distinct i j ij (Nat.lt_of_lt_of_le jk (T.bounded k e))
  have a := T.lower j k jk e
  have p := T.positive j k jk e
  obtain ⟨u,b,c,d,r⟩ := T.attain i k (by omega) e (by omega)
  have f := T.lower u k c e
  refine ⟨u,b,?_,d,by omega⟩
  by_cases h' : j < u
  case neg => omega
  have g := T.follow j u k h' c e (by omega)
  omega

theorem bridge (endB : T.endAt b) (u : Chain T.z b i l) :
    ∃ k, i < k ∧ k ≤ b ∧ T.endAt k ∧
      l + 1 + T.P k ≤ T.D i k + T.P b := by
  induction l generalizing i with
  | zero =>
    have a := u.start
    have c := T.positive i b a endB
    exact ⟨b,a,by omega,endB,by omega⟩
  | succ l ih =>
    have nb := T.bounded b endB
    obtain ⟨k,hk,ek,eq⟩ := T.tight i (by have := u.start; omega)
    by_cases h : k ≤ b
    · obtain ⟨j,hj,g⟩ := u.steps
      have a := T.lower j b hj endB
      have c := T.positive j b hj endB
      exact ⟨k,hk,h,ek,by omega⟩
    cases u with
    | @next _ j _ ij rise tail =>
      have jb := tail.start
      obtain ⟨r,ir,rj,xr,zr⟩ := T.repair ij rise (by omega) ek eq
      obtain ⟨d,rd,db,ed,f⟩ := ih (tail.move rj zr)
      have g := T.follow i r d ir rd ed xr
      exact ⟨d,by omega,db,ed,by omega⟩

end Table
end Reorient

namespace Reorient
namespace Table
variable (T : Table) {i b l : Nat}

/-- Price changes across right endpoints pay for the new descent
    after any surviving increasing path up to its first element. -/
theorem protect (endB : T.endAt b) (path : Chain T.z b i l)
    (rank : Nat → Nat) (h : Nat)
    (old : ∀ k, i < k → k ≤ b → T.endAt k → h + T.D i k ≤ rank k)
    (cap : ∀ k, i < k → k ≤ b → T.endAt k →
       rank k + T.P b ≤ rank b + T.P k) : h + l + 1 ≤ rank b := by
  obtain ⟨k,ik,kb,e,a⟩ := T.bridge endB path
  have f := old k ik kb e
  have g := cap k ik kb e
  omega

theorem constantPrice (endB : T.endAt b) (path : Chain T.z b i l)
    (c : Nat) (flat : ∀ k, T.endAt k → T.P k = c)
    (extend : ∀ k, i < k → k ≤ b → T.endAt k → T.D i k ≤ T.D i b) :
    l + 1 ≤ T.D i b := by
  obtain ⟨k,ik,kb,e,a⟩ := T.bridge endB path
  have u := extend k ik kb e
  rw [flat k e, flat b endB] at a
  omega

/-- The descent starts in the part moved below the marker. -/
theorem low (endB : T.endAt b) (path : Chain T.z b i l)
    (s g g' cap : Nat)
    (δ : g + 1 < T.z i + s)
    (overlap : T.P b + s + g' ≤ cap + g) : g' + 1 + (l+1) ≤ cap := by
  obtain ⟨j,jb,f⟩ := path.steps
  have e := T.positive j b jb endB
  have a := T.lower j b jb endB
  omega

end Table

/-- Length of an increasing continuation in the shallow/deep construction. -/
theorem rightStep (s t g v d k : Nat)
    (cut : v + g + 1 ≤ t+s)
    (depth : s+1 ≤ d+v) (tail : k+d ≤ g+1) : k+1 ≤ t := by omega

theorem leftStep (s t g v q : Nat)
    (cut : v+g+1 ≤ t+s) (high : q+s ≤ g+1) : v+q ≤ t := by omega

theorem anchor (t x q g u : Nat) (full : t ≤ x) (pos : 0 < t)
    (cost : u ≤ q*t)
    (twice : 2*g + t*(t-1) ≤ 2*t*(x-1)) :
    2*(g+t+u) + t*(t-1) ≤ 2*t*(x+q) := by
  have hx : 2*t*x = 2*t*(x-1) + 2*t := by
    conv => lhs; rw [show x = (x-1)+1 by omega, Nat.mul_add, Nat.mul_one]
  rw [Nat.mul_add (2*t) x q, Nat.mul_assoc 2 t q]
  rw [Nat.mul_comm q t] at cost
  omega
end Reorient
