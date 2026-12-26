/-
  A length-threshold proof of the binomial localized cups--caps inequality.
  Lean 4.24.0, standard library only. The output is multiplied by M!,
  so that every equality and inequality is over the natural numbers.
-/
import Std

namespace Threshold

/-- Factorial. -/
def fact : Nat → Nat
  | 0 => 1
  | k+1 => (k+1) * fact k

/-- (s+1)(s+2)...(s+r). -/
def rise (s : Nat) : Nat → Nat
  | 0 => 1
  | r+1 => (s+1) * rise (s+1) r

def choose : Nat → Nat → Nat
  | 0, 0 => 1
  | _+1, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

def wt (M a b : Nat) := fact a * fact b * rise (a+b) (M-(a+b))

theorem fact_succ (a : Nat) : fact (a+1) = (a+1)*fact a := rfl

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem rise_fact (s r : Nat) : fact s * rise s r = fact (s+r) := by
  induction r generalizing s with
  | zero => simp [rise]
  | succ r ih =>
    rw [rise, ← Nat.mul_assoc, Nat.mul_comm (fact s), ← fact_succ s,
        ih (s+1), show s+1+r = s+(r+1) by omega]

theorem choose_fact (a b : Nat) :
    choose (a+b) a * (fact a * fact b) = fact (a+b) := by
  induction a generalizing b with
  | zero =>
    cases b <;> simp [choose, fact]
  | succ a ih =>
    induction b with
    | zero =>
      have h (t : Nat) : choose t (t+1) = 0 := by
        have aux (s z : Nat) (u : s < z) : choose s z = 0 := by
          induction s generalizing z with
          | zero => cases z with
            | zero => omega
            | succ z => rfl
          | succ s h => cases z with
            | zero => omega
            | succ z => rw [choose, h z (by omega), h (z+1) (by omega)]
        exact aux t (t+1) (by omega)
      have e : choose a a = 1 := by
        have r := ih 0
        simp [fact] at r
        exact Nat.eq_of_mul_eq_mul_right (fact_pos a) (by simpa using r)
      simp [choose, e, h, fact]
    | succ b hb =>
      have u := ih (b+1)
      have v := hb
      rw [show a.succ + b = a + (b+1) by omega] at v
      rw [show a.succ+b.succ = (a+(b+1))+1 by omega, choose, Nat.add_mul]
      have u' : choose (a+(b+1)) a * (fact (a+1) * fact (b+1)) =
                (a+1) * fact (a+(b+1)) := by
        rw [← u, fact_succ a]
        ac_rfl
      have v' : choose (a+(b+1)) (a+1) * (fact (a+1) * fact (b+1)) =
                (b+1) * fact (a+(b+1)) := by
        rw [← v, fact_succ b]
        ac_rfl
      rw [u', v', ← Nat.add_mul, fact_succ (a+(b+1))]
      congr 1
      omega

/-- `wt M a b` is M! divided exactly by the binomial coefficient. -/
theorem wt_choose (M a b : Nat) (h : a+b ≤ M) :
    choose (a+b) a * wt M a b = fact M := by
  rw [wt, ← Nat.mul_assoc, choose_fact, rise_fact, Nat.add_sub_of_le h]

theorem wt_le (M a b : Nat) (h : a+b ≤ M) : wt M a b ≤ fact M := by
  have u := wt_choose M a b h
  have pos : 0 < choose (a+b) a := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [show choose (a+b) a = 0 by omega, Nat.zero_mul] at u
    exact (Nat.ne_of_gt (fact_pos M)) u.symm
  calc
    _ = 1 * wt M a b := by simp
    _ ≤ choose (a+b) a * wt M a b := Nat.mul_le_mul_right _ pos
    _ = _ := u

theorem wt_step (M a b : Nat) (h : a+b ≤ M) (p : 0 < a) :
    a * wt M (a-1) b = (a+b) * wt M a b := by
  cases a with
  | zero => omega
  | succ a =>
    simp only [wt, Nat.succ_sub_one]
    rw [show M-(a+b) = (M-(a.succ+b))+1 by omega, rise,
        show a+b+1 = a.succ+b by omega, fact_succ a]
    ac_rfl

theorem wt_step' (M a b : Nat) (h : a+b ≤ M) (p : 0 < b) :
    b * wt M a (b-1) = (a+b) * wt M a b := by
  have sy (x y : Nat) : wt M x y = wt M y x := by
    simp only [wt, Nat.add_comm x y, Nat.mul_comm (fact x) (fact y)]
  rw [sy a (b-1), wt_step M b a (by omega) p, sy b a, Nat.add_comm b a]

/-- The order on vertices is the order on Nat. A finite set is given by
a list with no repetitions. Its enumeration need not be sorted. -/
abbrev Col := Nat → Nat → Nat → Bool
def Voc (P L : List Nat) := ∀ v ∈ L, v ∈ P

/-- Strictly increasing and monochromatic on consecutive triples. -/
def Path (z : Col) (b : Bool) : List Nat → Prop
  | [] => True
  | [_] => True
  | [x,y] => x < y
  | x :: y :: u :: L => x < y ∧ z x y u = b ∧ Path z b (y :: u :: L)

/-- f is an upper bound, in edges, for the longest b-path through each point. -/
def Good (P : List Nat) (z : Col) (b : Bool) (f : Nat → Nat) :=
  ∀ L, Voc P L → Path z b L → ∀ v ∈ L, L.length ≤ f v + 1

theorem head_lt {z b x y L} (h : Path z b (x::y::L)) : x < y := by
  cases L with
  | nil => exact h
  | cons u t => exact h.1

theorem end_extend {z b} (x y : Nat) (l : List Nat)
    (h : Path z b (x::y::l)) :
    ∃ u ∈ x::y::l, ∃ v ∈ x::y::l, u < v ∧
      ∀ w, v < w → z u v w = b → Path z b ((x::y::l) ++ [w]) := by
  induction l generalizing x y with
  | nil =>
    refine ⟨x, by simp, y, by simp, h, ?_⟩
    intro w h₁ h₂
    exact ⟨h, h₂, h₁⟩
  | cons t l ih =>
    obtain ⟨u, hu, v, hv, huv, hh⟩ := ih y t h.2.2
    refine ⟨u, List.mem_cons_of_mem x hu, v, List.mem_cons_of_mem x hv, huv, ?_⟩
    intro w hw hχ
    exact ⟨h.1, h.2.1, hh w hw hχ⟩

/-- Last points of right-unextendible red paths of positive length
are in A. First points of left-unextendible blue paths are outside A. -/
def A (P : List Nat) (z : Col) (v : Nat) : Prop :=
  ∃ u ∈ P, u < v ∧ ∀ w ∈ P, v < w → z u v w = false

def RedSide (P : List Nat) (z : Col) (v : Nat) : Bool :=
  (P.any fun u => decide (u < v) &&
     P.all (fun w => !decide (v < w) || !(z u v w)))

theorem red_iff {P z v} : RedSide P z v = true ↔ A P z v := by
  have h (w : Nat) (p : Prop) : w ≤ v ∨ p ↔ (v < w → p) := by
    constructor
    · intro d l
      rcases d with h' | h'
      · omega
      · exact h'
    · intro r
      by_cases e : v < w
      · exact .inr (r e)
      · exact .inl (by omega)
  simp [RedSide, A, h]

/-- The indices i start at zero. -/
def lower (f : Nat → Nat) (i x : Nat) := if i < f x then f x - 1 else f x
def part (P : List Nat) (t : Nat → Bool) (f : Nat → Nat) (i : Nat) :=
  P.filter (fun x => !(t x && decide (i < f x)))

theorem in_part {P t f i v} :
    v ∈ part P t f i ↔ v ∈ P ∧ (t v = true → f v ≤ i) := by
  cases ht : t v <;> simp [part, ht]

theorem subpart {P t f i L} (h : Voc (part P t f i) L) : Voc P L := by
  intro x hx
  exact (in_part.mp (h x hx)).1

theorem cut_red {P z f} (g : Good P z true f) (i : Nat) :
    Good (part P (RedSide P z) f i) z true (lower f i) := by
  intro L sub ok x hx
  have sp := subpart sub
  have bound := g L sp ok x hx
  unfold lower
  split
  case isFalse => exact bound
  case isTrue he =>
    apply Nat.le_of_not_lt
    intro bad
    cases L with
    | nil => simp at hx
    | cons a L =>
      cases L with
      | nil => simp at bad
      | cons b l =>
        obtain ⟨u, hu, v, hv, uv, add⟩ := end_extend a b l ok
        have r : A P z v := by
          refine ⟨u, sp u hu, uv, ?_⟩
          intro w hw vw
          cases sw : z u v w with
          | false => rfl
          | true =>
            have inside : Voc P ((a::b::l) ++ [w]) := by
              intro j hj
              rcases List.mem_append.mp hj with h | h
              · exact sp j h
              · rw [List.mem_singleton.mp h]
                exact hw
            have too := g _ inside (add w vw sw) x (List.mem_append_left _ hx)
            simp only [List.length_append, List.length_cons, List.length_nil] at too bad
            omega
        have he' := (in_part.mp (sub v hv)).2 (red_iff.mpr r)
        have vbound := g _ sp ok v hv
        omega

theorem cut_blue {P z f} (g : Good P z false f) (i : Nat) :
    Good (part P (fun v => !(RedSide P z v)) f i) z false (lower f i) := by
  intro L sub ok x hx
  have sp := subpart sub
  have bound := g L sp ok x hx
  unfold lower
  split
  case isFalse => exact bound
  case isTrue he =>
    apply Nat.le_of_not_lt
    intro bad
    cases L with
    | nil => simp at hx
    | cons a L =>
      cases L with
      | nil => simp at bad
      | cons b l =>
        have aa : RedSide P z a = true := by
          have h := (in_part.mp (sub a (by simp))).2
          have ab := g _ sp ok a (by simp)
          cases u : RedSide P z a with
          | true => rfl
          | false =>
            have q := h (by simp [u])
            omega
        obtain ⟨u, hu, ui, r⟩ := red_iff.mp aa
        have inside : Voc P (u::a::b::l) := by
          intro j hj
          rcases List.mem_cons.mp hj with h | h
          · rw [h]; exact hu
          · exact sp j h
        have more : Path z false (u::a::b::l) :=
          ⟨ui, r b (sp b (by simp)) (head_lt ok), ok⟩
        have too := g _ inside more x (List.mem_cons_of_mem u hx)
        simp only [List.length_cons] at too bad
        omega

theorem inherited {P z b g} (ok : Good P z b g) (t f i) :
    Good (part P t f i) z b g :=
  fun L h hp => ok L (subpart h) hp

theorem part_nodup {P : List Nat} (nd : P.Nodup) (t f i) :
    (part P t f i).Nodup := by
  induction P with
  | nil => simp [part]
  | cons v P ih =>
    have ⟨nv, hn⟩ := List.nodup_cons.mp nd
    unfold part at *
    rw [List.filter_cons]
    split
    · apply List.nodup_cons.mpr
      exact ⟨fun h => nv (List.mem_filter.mp h).1, ih hn⟩
    · exact ih hn

theorem good_pos {P z b f} (ok : Good P z b f) (nd : P.Nodup)
    (large : P.length ≥ 2) {v : Nat} (hv : v ∈ P) : 0 < f v := by
  have h : ∃ w ∈ P, v ≠ w := by
    cases P with
    | nil => simp at hv
    | cons a P =>
      cases P with
      | nil => simp at large
      | cons b P =>
        by_cases e : v = a
        · have neq := (List.nodup_cons.mp nd).1
          exact ⟨b, by simp, by intro m; apply neq; simp [← e, m]⟩
        · exact ⟨a, by simp, e⟩
  obtain ⟨w, hw, ne⟩ := h
  rcases Nat.lt_or_gt_of_ne ne with r | r
  · have e := ok [v,w] (by simp [Voc, hv, hw]) r v (by simp)
    simp at e
    omega
  · have e := ok [w,v] (by simp [Voc, hv, hw]) r v (by simp)
    simp at e
    omega

/-- A finite sum over [0,n). -/
def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem total_add (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem total_const {n m : Nat} {f : Nat → Nat} (h : ∀ i, i < n → f i ≤ m) :
    total n f ≤ n*m := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, Nat.succ_mul]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem total_split {n a x y : Nat} (h : a ≤ n) :
    total n (fun i => if i < a then x else y) = a * x + (n-a) * y := by
  induction n generalizing a with
  | zero =>
    have e : a = 0 := by omega
    simp [e, total]
  | succ n ih =>
    rw [total]
    by_cases e : n < a
    · have t : a = n+1 := by omega
      have lim (j : Nat) (jle : j ≤ a) :
          total j (fun i => if i < a then x else y) = j*x := by
        induction j with
        | zero => simp [total]
        | succ j hj => rw [total, hj (by omega), if_pos (by omega), Nat.succ_mul]
      rw [lim n (by omega), if_pos e, t, Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.succ_mul]
    · rw [ih (by omega), if_neg e, show n.succ-a = n-a+1 by omega, Nat.succ_mul]
      omega

def mass (M : Nat) (c d : Nat → Nat) : List Nat → Nat
  | [] => 0
  | v :: P => wt M (c v) (d v) + mass M c d P

/-- A single vertex's contribution across all red and blue cuts. -/
theorem budget {M a b C D : Nat} (t : Bool) (ap : 0 < a) (bp : 0 < b)
    (ac : a ≤ C) (bd : b ≤ D) (cap : C+D ≤ M) :
    (a * (if t then 0 else wt M (a-1) b) + (C-a) * wt M a b) +
    (b * (if !t then 0 else wt M a (b-1)) + (D-b) * wt M a b) =
    (C+D) * wt M a b := by
  have e : C+D = (C-a) + (D-b) + (a+b) := by omega
  rw [e, Nat.add_mul, Nat.add_mul]
  cases t
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]
    rw [wt_step M a b (by omega) ap]
    omega
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]
    rw [wt_step' M a b (by omega) bp]
    omega

theorem mass_red (M : Nat) (c d : Nat → Nat) (v : Nat) (P : List Nat)
    (t : Nat → Bool) (i : Nat) :
    mass M (lower c i) d (part (v::P) t c i) =
      (if i < c v then (if t v then 0 else wt M (c v-1) (d v)) else wt M (c v) (d v)) +
      mass M (lower c i) d (part P t c i) := by
  cases h : t v <;> by_cases e : i < c v <;>
    simp [part, mass, h, e, lower]

theorem mass_blue (M : Nat) (c d : Nat → Nat) (v : Nat) (P : List Nat)
    (t : Nat → Bool) (i : Nat) :
    mass M c (lower d i) (part (v::P) t d i) =
      (if i < d v then (if t v then 0 else wt M (c v) (d v-1)) else wt M (c v) (d v)) +
      mass M c (lower d i) (part P t d i) := by
  cases h : t v <;> by_cases e : i < d v <;>
    simp [part, mass, h, e, lower]

theorem accounting {M C D : Nat} (P : List Nat) (c d : Nat → Nat)
    (t : Nat → Bool) (cap : C+D ≤ M)
    (hb : ∀ v ∈ P, 0 < c v ∧ c v ≤ C ∧ 0 < d v ∧ d v ≤ D) :
    total C (fun i => mass M (lower c i) d (part P t c i)) +
    total D (fun i => mass M c (lower d i) (part P (fun v => !t v) d i)) =
      (C+D) * mass M c d P := by
  induction P with
  | nil =>
    have h (n : Nat) : total n (fun _ => 0) = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => exact ih
    simp [part, mass, h]
  | cons v P ih =>
    obtain ⟨u, a, w, b⟩ := hb v (by simp)
    have tail := ih (fun x hx => hb x (List.mem_cons_of_mem v hx))
    simp only [mass_red, mass_blue, total_add, total_split a, total_split b]
    have h := budget (t v) u w a b cap
    rw [mass, Nat.mul_add]
    omega

theorem lower_le {n i : Nat} (h : i < n) (f : Nat → Nat) {v : Nat} (a : f v ≤ n) :
    lower f i v ≤ n-1 := by
  unfold lower
  split <;> omega

/-- Local binomial inequality, with any common scaling factor M!.
The budgets c,d can be *any* upper bounds on lengths of paths through v. -/
theorem local_binomial (z : Col) (M C D : Nat) (P : List Nat) (c d : Nat → Nat)
    (nd : P.Nodup) (cap : C+D ≤ M) (hc : Good P z true c) (hd : Good P z false d)
    (ec : ∀ v ∈ P, c v ≤ C) (ed : ∀ v ∈ P, d v ≤ D) :
    mass M c d P ≤ fact M := by
  by_cases large : P.length ≥ 2
  case neg =>
    match P with
    | [] => exact Nat.zero_le _
    | [v] =>
      have e := ec v (by simp)
      have f := ed v (by simp)
      simpa [mass] using wt_le M (c v) (d v) (by omega)
    | _::_::_ => simp at large
  have bounds : ∀ v ∈ P, 0 < c v ∧ c v ≤ C ∧ 0 < d v ∧ d v ≤ D := by
    intro x h
    exact ⟨good_pos hc nd large h, ec x h, good_pos hd nd large h, ed x h⟩
  have pos : 0 < C+D := by
    cases P with
    | nil => simp at large
    | cons x t =>
      have r := bounds x (by simp)
      omega
  let red := RedSide P z
  let blue := fun x => !(red x)
  have r : total C (fun i => mass M (lower c i) d (part P red c i)) ≤ C * fact M := by
    apply total_const
    intro i hi
    apply local_binomial z M (C-1) D _ _ _ (part_nodup nd _ _ _)
        (by omega) (cut_red hc i) (inherited hd _ _ _)
    · intro v hv
      exact lower_le hi c (ec v (in_part.mp hv).1)
    · intro v hv
      exact ed v (in_part.mp hv).1
  have s : total D (fun i => mass M c (lower d i) (part P blue d i)) ≤ D * fact M := by
    apply total_const
    intro i hi
    apply local_binomial z M C (D-1) _ _ _ (part_nodup nd _ _ _)
        (by omega) (inherited hc _ _ _) (cut_blue hd i)
    · intro v hv
      exact ec v (in_part.mp hv).1
    · intro v hv
      exact lower_le hi d (ed v (in_part.mp hv).1)
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← accounting P c d red cap bounds, Nat.add_mul]
  exact Nat.add_le_add r s
termination_by C + D
decreasing_by all_goals omega

/-- As a sum of factorial quotients. Every quotient in the sum is exact. -/
theorem binomial_sum (z : Col) (C D : Nat) (P : List Nat) (c d : Nat → Nat)
    (nd : P.Nodup) (hc : Good P z true c) (hd : Good P z false d)
    (ec : ∀ v ∈ P, c v ≤ C) (ed : ∀ v ∈ P, d v ≤ D) :
    (P.map (fun v => fact (C+D) / choose (c v + d v) (c v))).sum ≤ fact (C+D) := by
  have scale : ∀ v ∈ P, fact (C+D) / choose (c v + d v) (c v) = wt (C+D) (c v) (d v) := by
    intro v hv
    have eq := wt_choose (C+D) (c v) (d v) (Nat.add_le_add (ec v hv) (ed v hv))
    have pos : 0 < choose (c v + d v) (c v) := by
      apply Nat.pos_of_ne_zero
      intro h
      rw [h, Nat.zero_mul] at eq
      exact (Nat.ne_of_gt (fact_pos _)) eq.symm
    rw [← eq, Nat.mul_comm, Nat.mul_div_cancel _ pos]
  have aux (L : List Nat) (inc : Voc P L) :
      (L.map (fun v => fact (C+D) / choose (c v + d v) (c v))).sum =
      mass (C+D) c d L := by
    induction L with
    | nil => rfl
    | cons v L ih =>
      rw [List.map_cons, List.sum_cons, scale v (inc v (by simp)), ih, mass]
      exact fun x hx => inc x (List.mem_cons_of_mem v hx)
  rw [aux P (fun _ h => h)]
  exact local_binomial z _ C D P c d nd (Nat.le_refl _) hc hd ec ed

#print axioms binomial_sum
end Threshold
