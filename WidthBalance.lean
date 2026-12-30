import Std

/-! Integer certificate in 宽度加权与分簇十七边形.md.
No linear programming solver, external library, or native_decide. -/
namespace WidthBalance

abbrev Row := Nat × Nat
abbrev Rule := Nat × Nat × Nat

def rules : List Rule :=
  [(0,1,7), (0,2,7), (0,3,7), (0,4,7), (0,6,19), (0,7,7), (0,8,7), (0,9,7), (0,10,7), (0,11,7), (0,12,7), (0,13,7),
   (1,1,7), (1,2,7), (1,3,7), (1,4,19), (1,5,2), (1,6,0), (1,7,7), (1,8,7), (1,9,7), (1,10,7), (1,11,7),
   (2,1,7), (2,2,7), (2,3,8), (2,4,1), (2,5,15), (2,6,4), (2,7,7), (2,8,7), (2,9,7),
   (3,1,7), (3,2,7), (3,3,6), (3,4,6), (3,5,11), (3,6,5), (3,7,7),
   (4,1,7), (4,2,7), (4,3,7), (4,4,6), (4,5,8),
   (5,1,7), (5,2,7), (5,3,7),
   (6,1,7)]

def cap (q : Rule) : Nat :=
  q.2.1 * (13 - 2 * q.1) - q.2.1 * (q.2.1 - 1) / 2

def v (b t : Nat) (r : Row) : Nat :=
  if r.2 < 13-b then min (r.1-b) (r.1+t-(r.2+1)) else 0

def w (r : Row) := (r.1 * (r.1+1) / 2) * (13-r.2)
def area (r : Row) := if 0 < v 0 5 r then r.1 else 0
def bonus (r : Row) := r.1 * (12-r.2)
def post (r : Row) := if 0 < v 0 5 r then 8 - bonus r else 0
def valid (r : Row) : Prop := 0 < r.1 ∧ r.1 ≤ r.2+1 ∧ r.2 < 13

def sum {α : Type} (f : α → Nat) (xs : List α) := (xs.map f).sum

def weight (c : Bool) (q : Rule) := if c then q.2.2 else 1
def pay (c : Bool) (q : Rule) (r : Row) := weight c q * v q.1 q.2.1 r
def bill (c : Bool) (r : Row) := sum (fun q => pay c q r) rules

def test (s p : Nat) : Bool :=
  let r := (s,p)
  decide (w r ≤ v 0 5 r + bill false r) &&
  decide (7*w r + 6*v 0 5 r + post r ≤ area r + bill true r)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem table :
    ∀ i j : Fin 13, i.val ≤ j.val → test (i.val+1) j.val = true := by
  decide +kernel

theorem totals :
    sum (fun q => weight false q * cap q) rules = 1765 ∧
    sum (fun q => weight true q * cap q) rules = 12999 ∧
    ∀ q ∈ rules, 0 < q.2.1 ∧ q.2.1 + 2*q.1 ≤ 13 ∧
      (q.2.1 ≤ 4 ∨ 13 ≤ q.2.1 + 2*q.1 + 7) := by
  decide +kernel

theorem row {r : Row} (h : valid r) :
    w r ≤ v 0 5 r + bill false r ∧
    7*w r + 6*v 0 5 r + post r ≤ area r + bill true r := by
  obtain ⟨s,p⟩ := r
  change 0 < s ∧ s ≤ p+1 ∧ p < 13 at h
  have ht := table ⟨s-1, by omega⟩ ⟨p, h.2.2⟩ (by simp; omega)
  change test (s-1+1) p = true at ht
  rw [show s-1+1=s by omega] at ht
  simpa only [test, Bool.and_eq_true, decide_eq_true_eq] using ht

@[simp] theorem nil {α : Type} (f : α → Nat) : sum f [] = 0 := rfl
@[simp] theorem cons {α : Type} (f : α → Nat) (a : α) (xs : List α) :
    sum f (a::xs) = f a + sum f xs := by simp [sum]

theorem collect (c : Bool) (z : List Rule) (x : Row) (xs : List Row) :
    sum (fun q => weight c q * sum (v q.1 q.2.1) (x::xs)) z =
    sum (fun q => pay c q x) z + sum (fun q => weight c q * sum (v q.1 q.2.1) xs) z := by
  induction z with
  | nil => simp
  | cons a z ih =>
    simp only [cons, Nat.mul_add] at ih ⊢
    unfold pay at *
    omega

theorem transpose (c : Bool) (xs : List Row) :
    sum (bill c) xs = sum (fun q => weight c q * sum (v q.1 q.2.1) xs) rules := by
  induction xs with
  | nil => simp [sum, rules]
  | cons x xs ih =>
    rw [cons, ih, collect]
    rfl

theorem estimate (c : Bool) (xs : List Row) (z : List Rule)
    (bounds : ∀ q ∈ z, sum (v q.1 q.2.1) xs ≤ cap q) :
    sum (fun q => weight c q * sum (v q.1 q.2.1) xs) z ≤
    sum (fun q => weight c q * cap q) z := by
  induction z with
  | nil => simp
  | cons a z ih =>
    rw [cons, cons]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (bounds a (by simp)))
      (ih (fun q h => bounds q (by simp [h])))

theorem rows (xs : List Row) (h : ∀ x ∈ xs, valid x) :
    sum w xs ≤ sum (v 0 5) xs + sum (bill false) xs ∧
    7*sum w xs + 6*sum (v 0 5) xs + sum post xs ≤
      sum area xs + sum (bill true) xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := row (h x (by simp))
    have := ih (fun y hy => h y (by simp [hy]))
    simp only [cons]
    omega

theorem single (xs : List Row) (r : Row) (mem : r ∈ xs) :
    post r ≤ sum post xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    rw [cons]
    rcases List.mem_cons.mp mem with eq|hr
    · rw [eq]; omega
    · have := ih hr; omega

/-- The only geometric inputs are the known width estimates and the
first positive block's area estimate when the missing width exceeds 55. -/
theorem quadratic (xs : List Row) (h : ∀ x ∈ xs, valid x)
    (widths : ∀ b t : Nat, 0 < t → t + 2*b ≤ 13 →
      (t ≤ 4 ∨ 13 ≤ t+2*b+7) → sum (v b t) xs ≤ t*(13-2*b) - t*(t-1)/2)
    (root : 55 < sum (v 0 5) xs → ∃ r ∈ xs, 0 < v 0 5 r ∧ sum area xs + bonus r ≤ 91) :
    sum w xs ≤ 1820 := by
  have hq : ∀ q ∈ rules, sum (v q.1 q.2.1) xs ≤ cap q := by
    intro q hmem
    obtain ⟨hp,hm,hd⟩ := totals.2.2 q hmem
    exact widths _ _ hp hm hd
  have lo := estimate false xs rules hq
  have hi := estimate true xs rules hq
  rw [← transpose, totals.1] at lo
  rw [← transpose, totals.2.1] at hi
  have := rows xs h
  by_cases ok : sum (v 0 5) xs ≤ 55
  · omega
  obtain ⟨r, mem, pos, credit⟩ := root (by omega)
  have hh := single xs r mem
  rw [post, if_pos pos] at hh
  omega

end WidthBalance
