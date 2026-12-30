import Pressure
/-!
  Reusing longest witnesses and the numerical reduction at width 3.
  See 重复标记与三层斜边.md. Lean 4.24.0 Std.
-/
open Twin Pressure
namespace Bands
variable {n h t m j k r p q : Nat} {a : Row}

def fee (u z j : Nat) :=
  if j<u then j+1-(u-z) else 0

theorem tailTotal (u z : Nat) :
    total u (fun j => j+1-z) = tri (u-z) := by
  induction u with
  | zero => simp [tri]
  | succ u ih =>
    rw [step, ih]
    by_cases e : u < z
    · rw [show u+1-z=0 by omega, show u-z=0 by omega]; simp
    rw [show u+1-z=u-z+1 by omega]
    rfl

theorem column (n u z : Nat) : total n (fee u z) ≤ tri z := by
  have hz : total u (fee u z) ≤ tri z := by
    unfold fee
    rw [indicator _ _ (Nat.le_refl u),tailTotal]
    exact widen (by omega : u-(u-z) ≤ z)
  rcases Nat.le_total n u with e|e
  · exact Nat.le_trans (widen e) hz
  · unfold fee
    rw [indicator _ _ e,tailTotal]
    exact widen (by omega : u-(u-z) ≤ z)

theorem entry (f : Row) (hi : j<n) : f j ≤ total n f := by
  have g := widen (f:=f) (p:=j+1) (q:=n) hi
  rw [step] at g
  omega

variable (S : Paths n h m m a)
structure Height (t : Nat) (z H : Row) : Prop where
  upper : ∀ p, p<h → S.cost p ≤ H (S.first p)
  sharp : ∀ p, p<h → ∃ q, q<h ∧ S.first q=S.first p ∧ S.cost q=H (S.first p)
  tail : ∀ p, p<h → S.cost p ≤ t + z (S.first p) +
    total n (fun i => a i * mark S p i)

variable {z H : Row}

theorem pay (D : Height S t z H) : ∃ x, Fits S x ∧
    tri (m-t) ≤ total n (fun i => a i * x i) + total n (fun i => tri (z i)) := by
  let good (j p : Nat) := p<h ∧ t+j+1 ≤ S.cost p ∧
    (∀ q, q<h → t+j+1 ≤ S.cost q → S.first p ≤ S.first q) ∧
    S.cost p=H (S.first p)
  have ex (j : Nat) : ∃ p, j<m-t → good j p := by
    by_cases d : j<m-t
    · obtain ⟨p,hp,large,ord⟩ := high S (L:=t+j+1) (by omega)
      obtain ⟨q,hq,e,e'⟩ := D.sharp p hp
      refine ⟨q, fun _ => ⟨hq,?_,?_,?_⟩⟩
      · have := D.upper p hp; omega
      · rw [e]; exact ord
      · rw [e]; exact e'
    · exact ⟨0, fun h => (d h).elim⟩
  let P (j : Nat) := Classical.choose (ex j)
  have chosen (j : Nat) (hj : j<m-t) : good j (P j) :=
    Classical.choose_spec (ex j) hj
  let x (i : Nat) := total (m-t) (fun j => mark S (P j) i)
  refine ⟨x, ?_, ?_⟩
  · intro q hq
    unfold x
    rw [transpose S P _ (bill S q)]
    have lim : total (m-t) (fun j => total n (fun i => bill S q i * mark S (P j) i)) ≤
        total (m-t) (fun j => if S.cost q - t ≤ j then 1 else 0) := by
      apply mono
      intro j hj
      obtain ⟨hp,_,order,_⟩ := chosen j hj
      simp only [Nat.mul_comm (bill S q _)]
      split
      · exact once S hp hq _ (Nat.le_refl _)
      · exact Nat.le_of_eq (noHit S hp hq (order q hq (by omega)))
    rw [credits] at lim
    have := S.bound q hq
    omega
  · have f : total n (fun i => total (m-t) (fee (H i-t) (z i))) ≤
        total n (fun i => tri (z i)) := mono (fun i _ => column _ _ _)
    apply Nat.le_trans _ (Nat.add_le_add_left f _)
    unfold x
    have trans := flip n (m-t) (fun i => fee (H i-t) (z i))
    unfold box at trans
    rw [trans,transpose,←splitSum]
    apply mono
    intro j hj
    obtain ⟨hp,large,_,eq⟩ := chosen j hj
    have h0 := D.tail (P j) hp
    have b := entry (fun i => fee (H i-t) (z i) j) (S.inside (P j) hp)
    have e : fee (H (S.first (P j))-t) (z (S.first (P j))) j =
        j+1-(H (S.first (P j))-t-z (S.first (P j))) :=
      if_pos (by omega)
    dsimp only at b ⊢
    rw [e] at b
    omega

theorem band (D : Height S t z H) (b c : Row) (small : ∀ i, i<n → a i ≤ c i)
    (capacity : ∀ x, Fits S x →
      total n (fun i => area (a i) (b i+x i) (c i+x i)) ≤ tri m) :
    total n (fun i => area (a i) (b i) (c i)) + tri (m-t)
      ≤ tri m + total n (fun i => tri (z i)) := by
  obtain ⟨x,hx,profit⟩ := pay S D
  have g := capacity x hx
  have v : total n (fun i => area (a i) (b i+x i) (c i+x i)) =
      total n (fun i => area (a i) (b i) (c i) + a i*x i) :=
    Twin.congr fun i hi => addCol _ _ _ (small i hi)
  rw [v,splitSum] at g
  omega

def B (x : Nat) := if x=1 then 1 else 3*x-3
def val (s p : Nat) := min s (3+s-(p+1))
theorem value (x : Nat) : B x + tri (x-3) = tri x := by
  cases x with
  | zero => decide
  | succ x =>
    cases x with
    | zero => decide
    | succ x =>
      cases x with
      | zero => decide
      | succ x =>
        unfold B tri
        rw [show x.succ.succ.succ-3=x by omega, step,step,step]
        split <;> omega

theorem easy {s : Nat} (hm : 4 ≤ m) (hs : 1 ≤ s)
    (hp : p < m) (d : s ≤ p+1) (d' : p ≤ s) :
    val s p + B p + B (m-s) ≤ B m := by
  unfold val B
  repeat' split
  all_goals omega

theorem border {s : Nat} (hs : 1 ≤ s) (hp : p < m) (d : p = s+1) :
    val s p = 1 ∧ 2 ≤ p ∧ 2 ≤ m-s ∧ B p + B (m-s) = B m := by
  unfold B val
  repeat' split
  all_goals omega

theorem cut {x y b : Nat} (hm : 4 ≤ m) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hxy : x+y=m+1) (hb : x-1 ≤ b) (cross : y ≤ b) :
    (1 + val x b + B (x-1) + B y ≤ B m) ∨
    (b = x-1 ∧ 1 + val x b + B (x-1) + B (m-x) ≤ B m) := by
  unfold B val
  repeat' split
  all_goals omega

end Bands
