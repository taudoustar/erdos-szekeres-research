import TurnStrips
/-!
# A block length cap and a uniform increase of all lengths
Numerical details of 块长上限与二项式差额.md. Only Std and TurnStrips.
The variable k below is one less than the index in the text.
-/
namespace Capped
open Twin

variable {a b c d e h i j k m n p r s t x y : Nat}

def pay (m k p s : Nat) : Nat := choose s (k+1) * choose (m-p-1) k

def bill (m k n : Nat) (P S : Row) : Nat :=
  total n (fun i => pay m k (P i) (S i))

def trim (S : Row) (d : Nat) : Row := fun i => S i - d
def line (m k r c : Nat) := bill m k r id (fun i => min (i+1) c)
def shape (m k r c h : Nat) := line m k r c + line m k h h

@[simp] theorem pay_zero (m k p : Nat) : pay m k p 0 = 0 := by
  simp [pay,choose]

theorem pay_first (m p s : Nat) : pay m 0 p s = s := by
  have h : choose s 1 = s := by
    induction s with
    | zero => rfl
    | succ s ih => rw [addChoice, ih, choose]; omega
  simp [pay,h,show ∀ a, choose a 0 = 1 by intro a; rw [choose]]

theorem shift_one (f : Row) (n : Nat) :
    total (n+1) f = f 0 + total n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [step]
  | succ n ih => rw [step, ih, step]; omega

theorem skip (f : Row) (d n : Nat) (small : ∀ i, i<d → f i = 0) :
    total n f = total (n-d) (fun i => f (i+d)) := by
  induction d generalizing n f with
  | zero => simp
  | succ d ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [shift_one,small 0 (by omega), Nat.zero_add]
      rw [ih (fun i => f (i+1)) n (by intro i hi; exact small _ (by omega))]
      rw [show n+1-(d+1)=n-d by omega]
      apply Twin.congr
      intro i _
      rw [Nat.add_assoc]

def budget (c t d : Nat) := min d (max c (d-t))

theorem budget_eq (c t d : Nat) : budget c t d = min d c + (d-(c+t)) := by
  unfold budget
  omega

theorem shape_zero (m r c t : Nat) :
    shape m 0 r c (r-(c+t)) = total r (fun i => budget c t (i+1)) := by
  simp only [shape,line,bill,id,pay_first,budget_eq]
  rw [splitSum,skip (fun i => i+1-(c+t)) (c+t) r (by intro i hi; dsimp; omega)]
  congr 1
  apply Twin.congr
  intro i hi
  omega

/-- The masses in two possible subtriangles are the masses after
discarding the row or column through the current corner. -/
structure Grid (r c t : Nat) where
  mass : Nat → Nat → Nat
  row : Nat → Nat → Nat
  col : Nat → Nat → Nat
  empty : ∀ x y, x+y=r → mass x y=0
  removeRow : ∀ x y, x+y<r → mass x y = row x y + mass x (y+1)
  removeCol : ∀ x y, x+y<r → mass x y = col x y + mass (x+1) y
  corner : ∀ x y, x+y<r →
    min (row x y) (col x y) ≤ budget c t (r-(x+y))

theorem walk (G : Grid r c t) (x y d : Nat) (side : x+y+d=r) :
    G.mass x y ≤ total d (fun i => budget c t (i+1)) := by
  induction d generalizing x y with
  | zero =>
    rw [G.empty x y (by omega),base]
    exact Nat.le_refl _
  | succ d ih =>
    have h := G.corner x y (by omega)
    rw [show r-(x+y)=d+1 by omega] at h
    rw [step]
    by_cases e : G.row x y ≤ G.col x y
    · have z := ih x (y+1) (by omega)
      rw [G.removeRow x y (by omega)]
      omega
    · have z := ih (x+1) y (by omega)
      rw [G.removeCol x y (by omega)]
      omega

theorem triangle (G : Grid r c t) :
    G.mass 0 0 ≤ shape m 0 r c (r-(c+t)) := by
  rw [shape_zero]
  exact walk G 0 0 r (by omega)

theorem reverse_sum (f : Row) (n : Nat) :
    total n (fun i => f (n-1-i)) = total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [shift_one,step (n:=n) (f:=f)]
    have h : total n (fun i => f (n+1-1-(i+1))) =
        total n (fun i => f (n-1-i)) := by
      apply Twin.congr
      intro i _
      rw [show n+1-1-(i+1)=n-1-i by omega]
    rw [h,ih,show n+1-1-0=n by omega,Nat.add_comm]

theorem hockey (s k : Nat) :
    total s (fun i => choose (s-(i+1)) (k+1)) = choose s (k+1+1) := by
  have u : total s (fun i => choose (s-(i+1)) (k+1)) =
      total s (fun i => choose (s-1-i) (k+1)) := by
    apply Twin.congr
    intro i _
    rw [show s-(i+1)=s-1-i by omega]
  have g := tile_sum (n:=s) (e:=0) (k:=k+1) (i:=k+1)
  have y : choose (k+1) (k+1) = 1 := pas_zero (k+1)
  unfold tile at g
  simp only [Nat.add_zero,y,Nat.one_mul] at g
  rw [u, reverse_sum (fun i => choose i (k+1))]
  exact g

theorem mul_sum (f : Row) (n d : Nat) :
    total n (fun i => f i * d) = total n f * d := by
  induction n with
  | zero => simp
  | succ n ih => rw [step,ih,step,Nat.add_mul]

theorem cut_pay (sp : s ≤ p+1) (pm : p+1 < m) (k : Nat) :
    pay m (k+1) p s = pay (m-1) (k+1) p s +
      total s (fun i => pay (m-1-(i+1)) k (p-(i+1)) (s-(i+1))) := by
  have h : total s (fun i => pay (m-1-(i+1)) k (p-(i+1)) (s-(i+1))) =
      total s (fun i => choose (s-(i+1)) (k+1) * choose (m-1-p-1) k) := by
    apply Twin.congr
    intro i hi
    by_cases e : s ≤ i+1
    · simp [show s-(i+1)=0 by omega,choose]
    · unfold pay
      rw [show m-1-(i+1)-(p-(i+1))-1=m-1-p-1 by omega]
  rw [h,mul_sum (fun i => choose (s-(i+1)) (k+1)),hockey]
  unfold pay
  rw [show m-p-1=m-1-p-1+1 by omega,addChoice,Nat.mul_add,Nat.add_comm]

theorem extend_sum (f : Row) (s c : Nat) (sc : s ≤ c)
    (outside : ∀ i, s ≤ i → f i=0) : total c f = total s f := by
  rw [← indicator f s sc]
  apply Twin.congr
  intro i hi
  split
  · rfl
  · exact outside i (by omega)

theorem bill_step (P S : Row)
    (ok : ∀ i, i<n → S i ≤ P i+1 ∧ P i+1 < m ∧ S i ≤ c) :
    bill m (k+1) n P S = bill (m-1) (k+1) n P S +
      total c (fun d => bill (m-1-(d+1)) k n (trim P (d+1)) (trim S (d+1))) := by
  let f : Weight := fun i d =>
    pay (m-1-(d+1)) k (P i-(d+1)) (S i-(d+1))
  have h : total c (fun d => bill (m-1-(d+1)) k n (trim P (d+1)) (trim S (d+1))) =
      box n c f := (flip n c f).symm
  rw [h]
  unfold bill box
  rw [← splitSum]
  apply Twin.congr
  intro i hi
  obtain ⟨is,ip,ic⟩ := ok i hi
  rw [cut_pay is ip, extend_sum (f i) (S i) c ic (by
    intro j hj
    simp [f,show S i-(j+1)=0 by omega])]

theorem trimline (m k r c d : Nat) :
    bill m k r (trim id d) (trim (fun i => min (i+1) c) d) =
      line m k (r-d) (c-d) := by
  unfold bill line trim
  simp only [id]
  rw [skip _ d r (by
    intro i hi
    simp [show min (i+1) c-d=0 by omega])]
  unfold bill
  apply Twin.congr
  intro i hi
  simp only [id]
  rw [show i+d-d=i by omega, show min (i+d+1) c-d=min (i+1) (c-d) by omega]

theorem line_step (rm : r<m) (c : Nat) :
    line m (k+1) r c = line (m-1) (k+1) r c +
      total c (fun d => line (m-1-(d+1)) k (r-(d+1)) (c-(d+1))) := by
  have z := bill_step (k:=k) (m:=m) (c:=c) (n:=r) id
    (fun i => min (i+1) c) (by intro i hi; simp only [id]; omega)
  simp only [trimline] at z
  exact z

/-- The second list of rows can have length different from c.
Any extra terms beyond the first c will only increase the bound. -/
theorem shape_step (rm : r<m) (hm : h<m) (c : Nat) :
    shape (m-1) (k+1) r c h +
    total c (fun d => shape (m-1-(d+1)) k (r-(d+1)) (c-(d+1)) (h-(d+1))) ≤
    shape m (k+1) r c h := by
  let f : Row := fun d => line (m-1-(d+1)) k (h-(d+1)) (h-(d+1))
  have z : total c f ≤ total h f := by
    by_cases e : c ≤ h
    · exact widen e
    · rw [extend_sum f h c (by omega) (by
        intro i hi
        simp [f,line,bill,show h-(i+1)=0 by omega])]
      exact Nat.le_refl _
  unfold shape
  rw [splitSum,line_step rm,line_step hm]
  dsimp [f] at z
  omega

/-- This is the induction step for positive k after dropping rows
with p=m-1 and lowering the allowed rank if needed. -/
theorem transfer (P S : Row) (rm : r<m) (hm : h<m)
    (ok : ∀ i, i<n → S i ≤ P i+1 ∧ P i+1 < m ∧ S i ≤ c)
    (first : bill (m-1) (k+1) n P S ≤ shape (m-1) (k+1) r c h)
    (rest : ∀ d, d<c →
      bill (m-1-(d+1)) k n (trim P (d+1)) (trim S (d+1)) ≤
      shape (m-1-(d+1)) k (r-(d+1)) (c-(d+1)) (h-(d+1))) :
    bill m (k+1) n P S ≤ shape m (k+1) r c h := by
  rw [bill_step P S ok]
  exact Nat.le_trans (Nat.add_le_add first (mono rest)) (shape_step rm hm c)

theorem top_empty (m k c : Nat) : line (m+1) (k+1) (m+1) c =
    line (m+1) (k+1) m c := by
  unfold line bill
  rw [step]
  simp [pay,choose]

/-- For t>0, c<m and m=r the lowered shape has the same value. -/
theorem diagonal (m k c t : Nat) :
    shape (m+1) (k+1) (m+1) c (m+1-(c+(t+1))) =
    shape (m+1) (k+1) m c (m-(c+t)) := by
  unfold shape
  rw [top_empty,show m+1-(c+(t+1))=m-(c+t) by omega]

end Capped
