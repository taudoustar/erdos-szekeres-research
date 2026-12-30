import Std

/-! Integer certificate in 两项亏损与分簇十八边形.md.
No linear programming solver, external library, or native_decide. -/
namespace DoubleLoss

abbrev Row := Nat × Nat
abbrev Rule := Nat × Nat × Nat

def rules : List Rule :=
  [(0,1,3), (0,2,0), (0,3,5), (0,4,4), (0,7,8), (0,8,3), (0,9,3), (0,10,3), (0,11,3), (0,12,3), (0,13,3), (0,14,3),
   (1,1,6), (1,2,3), (1,3,1), (1,4,5), (1,5,6), (1,6,0), (1,7,0), (1,8,3), (1,9,3), (1,10,3), (1,11,3), (1,12,3),
   (2,1,1), (2,2,5), (2,3,3), (2,4,3), (2,5,3), (2,6,4), (2,7,2), (2,8,3), (2,9,3), (2,10,3),
   (3,1,2), (3,2,4), (3,3,3), (3,4,1), (3,5,6), (3,6,3), (3,7,2), (3,8,3),
   (4,1,3), (4,2,3), (4,3,3), (4,4,2), (4,5,4), (4,6,3),
   (5,1,3), (5,2,3), (5,3,3), (5,4,3),
   (6,1,3), (6,2,3)]

def cap (q : Rule) : Nat :=
  q.2.1 * (14 - 2 * q.1) - q.2.1 * (q.2.1 - 1) / 2

def loss (q : Rule) : Nat := if q.1 ≤ 1 ∧ q.2.1 = 1 then 1 else 0

def v (b t : Nat) (r : Row) : Nat :=
  if r.2 < 14-b then min (r.1-b) (r.1+t-(r.2+1)) else 0

def w (r : Row) := (r.1 * (r.1+1) / 2) * (14-r.2)
def area (r : Row) := if 0 < v 0 6 r then r.1 else 0
def bonus (r : Row) := r.1 * (13-r.2)
def post (r : Row) := if 0 < v 0 6 r then 9 - bonus r else 0
def valid (r : Row) : Prop := 0 < r.1 ∧ r.1 ≤ r.2+1 ∧ r.2 < 14

def sum {α : Type} (f : α → Nat) (xs : List α) := (xs.map f).sum

def weight (c : Bool) (q : Rule) := if c then q.2.2 else 1
def pay (c : Bool) (q : Rule) (r : Row) := weight c q * v q.1 q.2.1 r
def bill (c : Bool) (r : Row) := sum (fun q => pay c q r) rules

def test (s p : Nat) : Bool :=
  let r := (s,p)
  decide (w r ≤ v 0 5 r + v 0 6 r + bill false r) &&
  decide (3*w r + post r ≤ area r + bill true r)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem table :
    ∀ i j : Fin 14, i.val ≤ j.val → test (i.val+1) j.val = true := by
  decide +kernel

theorem totals :
    sum (fun q => weight false q * cap q) rules = 2251 ∧
    sum (fun q => weight true q * (cap q - loss q)) rules = 7046 ∧
    ∀ q ∈ rules, 0 < q.2.1 ∧ q.2.1 + 2*q.1 ≤ 14 ∧
      (q.2.1 ≤ 4 ∨ 14 ≤ q.2.1 + 2*q.1 + 7) := by
  decide +kernel

theorem row {r : Row} (h : valid r) :
    w r ≤ v 0 5 r + v 0 6 r + bill false r ∧
    3*w r + post r ≤ area r + bill true r := by
  obtain ⟨s,p⟩ := r
  change 0 < s ∧ s ≤ p+1 ∧ p < 14 at h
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

theorem estimate (bound : Rule → Nat) (c : Bool) (xs : List Row) (z : List Rule)
    (bounds : ∀ q ∈ z, sum (v q.1 q.2.1) xs ≤ bound q) :
    sum (fun q => weight c q * sum (v q.1 q.2.1) xs) z ≤
    sum (fun q => weight c q * bound q) z := by
  induction z with
  | nil => simp
  | cons a z ih =>
    rw [cons, cons]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (bounds a (by simp)))
      (ih (fun q h => bounds q (by simp [h])))

theorem rows (xs : List Row) (h : ∀ x ∈ xs, valid x) :
    sum w xs ≤ sum (v 0 5) xs + sum (v 0 6) xs + sum (bill false) xs ∧
    3*sum w xs + sum post xs ≤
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

/-- All except two width estimates, with a strict loss in two other
estimates and the area estimate in the exceptional case. -/
theorem quadratic (xs : List Row) (h : ∀ x ∈ xs, valid x)
    (widths : ∀ b t : Nat, 0 < t → t + 2*b ≤ 14 →
      (t ≤ 4 ∨ 14 ≤ t+2*b+7) → sum (v b t) xs ≤ t*(14-2*b) - t*(t-1)/2)
    (strict : 129 < sum (v 0 5) xs + sum (v 0 6) xs →
     sum (v 0 1) xs ≤ 13 ∧ sum (v 1 1) xs ≤ 11 ∧
       ∃ r ∈ xs, 0 < v 0 6 r ∧ sum area xs + bonus r ≤ 105) :
    sum w xs ≤ 2380 := by
  have hq : ∀ q ∈ rules, sum (v q.1 q.2.1) xs ≤ cap q := by
    intro q hmem
    obtain ⟨hp,hm,hd⟩ := totals.2.2 q hmem
    exact widths _ _ hp hm hd
  have lo := estimate cap false xs rules hq
  rw [← transpose, totals.1] at lo
  have hr := rows xs h
  by_cases ok : sum (v 0 5) xs + sum (v 0 6) xs ≤ 129
  · omega
  obtain ⟨one, two, r, mem, pos, credit⟩ := strict (by omega)
  have small : ∀ q ∈ rules, sum (v q.1 q.2.1) xs ≤ cap q - loss q := by
    intro q hmem
    unfold loss
    split
    · next ht =>
        obtain ⟨h₁, h₂⟩ := ht
        unfold cap
        rcases (show q.1 = 0 ∨ q.1 = 1 by omega) with hz|hz
        · rw [h₂,hz]; exact one
        · rw [h₂,hz]; exact two
    · exact hq q hmem
  have hi := estimate (fun q => cap q - loss q) true xs rules small
  rw [← transpose, totals.2.1] at hi
  have hh := single xs r mem
  rw [post, if_pos pos] at hh
  omega

end DoubleLoss
