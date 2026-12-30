import Pressure
/-! Numerical steps of 两侧满秩与四层缺口.md. Lean 4.24.0 Std. -/
open Twin Pressure
namespace TwoSides

def forced (d z : Nat) : Nat :=
  if z=0 ∨ z=1 ∨ z=d then 1 else 0

def x (d z B : Nat) := if B+z=d+1 then d-B else 0
def y (d s A : Nat) := if A=s then d-A else 0
def charge (d z s A B : Nat) :=
  let l := x d z B
  let r := y d s A
  max (max (forced d z) (l+r)) (max (tri l) (tri r))

def valid (d z s A B : Nat) :=
  (z < s ∧ s ≤ A ∧ A ≤ d+1 ∧ d+1 ≤ B+z ∧ B ≤ d+1)

instance (d z s A B : Nat) : Decidable (valid d z s A B) := by
  unfold valid
  infer_instance

def test (d : Nat) : Bool :=
  (List.range (d+1)).all fun z =>
    (List.range (d+2)).all fun s =>
      (List.range (d+2)).all fun A =>
        (List.range (d+2)).all fun B =>
          if valid d z s A B then
            decide (tri d + (s-z) ≤ area A B (d+4) + charge d z s A B)
          else true

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem tables : test 3 = true ∧ test 4 = true := by decide

variable {d z s A B m w n c X Y : Nat}

theorem table (hd : d=3 ∨ d=4) (v : valid d z s A B) :
    tri d + (s-z) ≤ area A B (d+4) + charge d z s A B := by
  have t : test d = true := by rcases hd with e|e <;> rw [e]; exact tables.1; exact tables.2
  unfold valid at v
  simp only [test, List.all_eq_true, List.mem_range] at t
  specialize t z (by omega) s (by omega) A (by omega) B (by omega)
  rw [if_pos (show valid d z s A B from v)] at t
  exact of_decide_eq_true t

theorem up (ha : A ≤ X) (hb : B ≤ Y) (hc : c ≤ m) (hx : X ≤ m) (hy : 1 ≤ Y) :
    area A B c + (X-A) ≤ area X Y m := by
  have first : area A B c ≤ area A Y m := by
    apply mono
    intro j _
    omega
  apply Nat.le_trans (Nat.add_le_add_right first _)
  clear first hb hc
  induction X with
  | zero => simp [show A=0 by omega]
  | succ X ih =>
    by_cases e : A=X+1
    · rw [e]; simp
    specialize ih (by omega) (by omega)
    unfold Pressure.area at *
    rw [step]
    omega

theorem bound (hd : d=3 ∨ d=4) (hm : d+4 ≤ m)
    (hz : z ≤ d) (hs : z < s)
    (hX : s ≤ X) (hmX : X ≤ m) (hY : d+1 ≤ Y+z)
    (hw : charge d z (min s (d+1)) (min X (d+1)) (min Y (d+1)) ≤ w)
    (hn : area X Y m + n + w ≤ tri m) :
    s-z+n+tri d ≤ tri m := by
  have v : valid d z (min s (d+1)) (min X (d+1)) (min Y (d+1)) := by
    unfold valid; omega
  have t := table hd v
  have u := up (Nat.min_le_left X (d+1)) (Nat.min_le_left Y (d+1)) hm hmX (by omega)
  omega


/-- The first usable block in each saturated side yields one or more
    units. The last three assumptions use the larger payments proved
    for one saturated side at a time. -/
theorem enough (hd : d=3 ∨ d=4) (v : valid d z s A B)
    (start : z=0 ∨ z=1 ∨ z=d → 1 ≤ w)
    (both : x d z B + y d s A ≤ w)
    (pair : x d z B = 2 ∨ y d s A = 2 → 3 ≤ w)
    (triple : x d z B = 3 ∨ y d s A = 3 → 6 ≤ w) :
    charge d z s A B ≤ w := by
  unfold valid at v
  have h1 : x d z B ≤ 3 := by unfold x; split <;> omega
  have h2 : y d s A ≤ 3 := by unfold y; split <;> omega
  have one (k : Nat) (hk : k = x d z B ∨ k = y d s A) : tri k ≤ w := by
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with e|e|e|e
    · rw [e]; exact Nat.zero_le _
    · rw [e,show tri 1=1 by decide]; omega
    · rw [e,show tri 2=3 by decide]; exact pair (by omega)
    · rw [e,show tri 3=6 by decide]; exact triple (by omega)
  have hx := one _ (Or.inl rfl)
  have hy := one _ (Or.inr rfl)
  have hs : forced d z ≤ w := by
    unfold forced
    split
    · exact start (by assumption)
    · omega
  unfold charge
  dsimp only
  omega

end TwoSides
