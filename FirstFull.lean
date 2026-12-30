import StrongArcs
/-! Numerical part of 满额块前的截断与列数.md. -/
namespace FirstFull
open Twin StrongArcs
open Pressure (tri)
variable {t b r n q m p s v c d e x z l u w : Nat}

/-- The columns with g = 1,...,r, excluding the duplicate at the end. -/
theorem slope (A : Row)
    (cap : ∀ i, i < r → A i ≤ min b (min t (t-i))) :
    total r A + band t r + min b (t-r) ≤ r*t + min b t := by
  induction r with
  | zero => simp [band]
  | succ r ih =>
    have := ih (fun i hi => cap i (by omega))
    have := cap r (by omega)
    rw [step, stepB, Nat.succ_mul]
    omega

theorem strictSlope (A : Row) (ht : 1 ≤ t) (hb : b=t) (hr : 1 ≤ r)
    (strict : A 0 < t)
    (cap : ∀ i, i < r → A i ≤ min b (min t (t-i))) :
    total r A + band t r + min b (t-r) + 1 ≤ r*t + min b t := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [step, stepB, Nat.succ_mul]
    by_cases h : r=0
    · subst r
      simp only [base,band,Nat.zero_mul]
      omega
    · have := ih (by omega) (fun i hi => cap i (by omega))
      have := cap r (by omega)
      omega

theorem grid (A : Row) (ht : 1 ≤ t) (hr : r ≤ q)
    (cap : ∀ i, i < r → A i ≤ min b (min t (t-i)))
    (duplicate : d ≤ min b (min t (t+1-r)))
    (flat : c ≤ (q-r)*t)
    (count : w+z+b = c+total r A+d)
    (paid : z=0 → r>0 → t ≤ b ∧ (b=t → A 0 < t)) :
    w + band t r ≤ q*t := by
  have lim := slope A cap
  have hl := Nat.mul_le_mul_right t hr
  rw [Nat.sub_mul] at flat
  by_cases tight : z=0 ∧ r>0 ∧ b=t
  · have := strictSlope A ht tight.2.2 tight.2.1 ((paid tight.1 tight.2.1).2 tight.2.2) cap
    omega
  omega

theorem limitFull (ht : 1 ≤ t) (hx : t ≤ x) (hu : x ≤ u) :
    1 + (x-t) + (u-x+1-t) + min (t-1) (u-x) = u+1-t := by omega

theorem arcPrice (ht : 1 ≤ t) (hs : s ≤ p+1) (hb : b ≤ p)
    (eq : v = min s (t+s-(p+1))) :
    v ≤ price (t-1) s b + (if v=t then 1 else 0) := by
  unfold price
  split
  · have := up (t:=t-1) (b:=b) (r:=s-1) (by omega)
    have h := stepB (t-1) (s-1)
    rw [show s-1+1=s by omega] at h
    split <;> omega
  split <;> omega

theorem slide (hu : u ≤ p) (hv : p ≤ q) (he : p+q=u+m) :
    band t p + band t q ≤ band t u + band t m := by
  let f : Row := fun i => min t (i+1)
  have h := Twin.shift (b:=q-u) (f:=f) (fun x y xy => by unfold f; omega)
    (p:=q) (q:=m) (by omega)
  rw [show m-(q-u)=p by omega,show q-(q-u)=u by omega] at h
  unfold band
  simpa only [f,Nat.add_comm] using h

theorem slideAny (hu : u ≤ p) (hv : u ≤ q) (he : p+q=u+m) :
    band t p + band t q ≤ band t u + band t m := by
  rcases Nat.le_total p q with pq|qp
  · exact slide hu pq he
  · rw [Nat.add_comm]
    exact slide hv qp (by omega)

theorem leftSmall (ht : 2 ≤ t) (hv : v ≤ t)
    (hm : t ≤ m) (h1 : t-v ≤ p) (h2 : t-v ≤ q)
    (sum : p+q=t-v+(m-1)) :
    (v+band t p+band t q ≤ band t m+tri (t-1-v)) ∧
    (v+band (t-1) p+band (t-1) q ≤ band (t-1) m+tri (t-1-v)+1) := by
  have := slideAny (t:=t) h1 h2 sum
  have := slideAny (t:=t-1) h1 h2 sum
  have h := stepB t (m-1)
  have j := stepB (t-1) (m-1)
  rw [show m-1+1=m by omega] at h j
  have e : tri (t-v) = tri (t-1-v) + (t-v) := by
    by_cases eq : v=t
    · simp [eq]
    · conv => lhs; rw [show t-v=t-1-v+1 by omega]
      unfold tri
      rw [step]
      omega
  have := StrongArcs.identity t (t-v)
  have := StrongArcs.identity (t-1) (t-v)
  omega

theorem fullDefect (ht : 2 ≤ t) (hv : v ≤ t)
    (hm : t ≤ m) (h1 : t-v ≤ p) (h2 : t-v ≤ q)
    (sum : p+q=t-v+(m-1))
    (upper : w+u ≤ v+1+band t p+band t q)
    (lower : w ≤ v+band (t-1) p+band (t-1) q + l)
    (bad : w = band t m + e) (miss : l+d=m+1-t) :
    u+e ≤ tri (t-1-v)+1 ∧ d+e ≤ tri (t-1-v)+1 := by
  have := leftSmall ht hv hm h1 h2 sum
  have i := StrongArcs.identity t m
  have j := StrongArcs.identity (t-1) m
  have k : tri (m-(t-1)) = tri (m-t)+(m-t+1) := by
    rw [show m-(t-1)=m-t+1 by omega]
    rfl
  omega
theorem linear (ht : 1 ≤ t) (hm : t ≤ m+1) :
    band t m = tri (t-1) + t * (m+1-t) := by
  induction m with
  | zero =>
    have : t=1 := by omega
    simp [this,band,tri]
  | succ m ih =>
    by_cases hi : t ≤ m+1
    · have mul : t*(m+1+1-t) = t*(m+1-t)+t := by
        rw [show m+1+1-t=m+1-t+1 by omega,Nat.mul_succ]
      rw [stepB, ih hi,mul]
      omega
    · have := StrongArcs.identity t (m+1)
      rw [show m+1-t=0 by omega] at this
      have zero : tri 0 = 0 := rfl
      rw [show t-1=m+1 by omega,show m+1+1-t=0 by omega, Nat.mul_zero]
      omega

theorem nonFull (ht : 1 ≤ t) (hm : t ≤ m) (he : 1 ≤ e)
    (bad : w = band t m + e) (miss : l+d=m+1-t) (lim : d+e ≤ c+1) :
    w ≤ t*l + tri (t-1) + 1 + t*c := by
  have h := linear ht (show t ≤ m+1 by omega)
  rw [← miss,Nat.mul_add] at h
  have := Nat.mul_le_mul_left t lim
  rw [Nat.mul_add,Nat.mul_succ] at this
  have ee := Nat.mul_le_mul_left t he
  rw [Nat.mul_one] at ee
  have e1 := Nat.mul_le_mul_right (e-1) ht
  rw [Nat.one_mul,Nat.mul_sub,Nat.mul_one] at e1
  omega

end FirstFull
