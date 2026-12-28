import Std
/-!
# Packing odd subsets by intervals
Lean 4.24.0, Std only. See 凸包区间与奇数子集.md.

Board.count and Board.low combine the local code assumptions with the separation
of crossing columns. Row.minimal proves optimality of the greedy interval test
for a fixed collection of widths. Projection, the slope sweep and the local
within-column injection are proved separately in the accompanying note.
-/


namespace OddBoxes
structure Column where
  a : Nat
  b : Nat
  l : Nat
  r : Nat
  order : a < b
  left : l ≤ a
  right : b ≤ r

def inside (C : Column) (i : Nat) : Bool := C.a ≤ i && i ≤ C.b
def mass (C : Column) (s : List Nat) := (s.filter (inside C)).length

structure Uses (C : Column) (s : List Nat) : Prop where
  lo : C.a ∈ s
  hi : C.b ∈ s
  more : 2 * mass C s = s.length + 1
  avoid : ∀ i ∈ s, C.l ≤ i → i ≤ C.r → C.a ≤ i ∧ i ≤ C.b

def Sep (C D : Column) : Prop :=
  C.a < D.a → D.a ≤ C.b → C.b < D.b → D.b ≤ C.r ∨ D.l ≤ C.a

variable {C D : Column} {s : List Nat}

theorem outside (h : C.b < D.a) :
    mass C s + mass D s ≤ s.length := by
  induction s with
  | nil => simp [mass]
  | cons x xs ih =>
    simp only [mass, List.filter_cons, List.length_cons, inside, Bool.and_eq_true,
      decide_eq_true_eq] at *
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem mass_le (a : C.a ≤ D.a) (b : D.b ≤ C.b) :
    mass D s ≤ mass C s := by
  induction s with
  | nil => simp [mass]
  | cons x xs ih =>
    simp only [mass, List.filter_cons, inside, Bool.and_eq_true,
      decide_eq_true_eq] at *
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem mass_lt (a : C.a ≤ D.a) (b : D.b ≤ C.b)
    (x : Nat) (mem : x ∈ s) (lo : C.a ≤ x) (hi : x ≤ C.b)
    (out : x < D.a ∨ D.b < x) : mass D s < mass C s := by
  induction s with
  | nil => simp at mem
  | cons y ys ih =>
    have w := mass_le (s := ys) a b
    rcases List.mem_cons.mp mem with e | t
    · subst y
      simp only [mass, List.filter_cons, inside, Bool.and_eq_true, decide_eq_true_eq] at *
      split <;> split <;> (try simp only [List.length_cons]) <;> omega
    · specialize ih t
      simp only [mass, List.filter_cons, inside, Bool.and_eq_true, decide_eq_true_eq] at *
      split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem no_cross (u : Uses C s) (v : Uses D s) (cd : Sep C D)
    (a : C.a < D.a) : False := by
  have hc := u.more
  have hd := v.more
  have ac := C.order
  have ad := D.order
  by_cases dis : C.b < D.a
  · have t := outside (s := s) dis
    omega
  by_cases sub : D.b ≤ C.b
  · have t := mass_lt (C := C) (D := D) (Nat.le_of_lt a) sub C.a u.lo (by omega) (by omega) (by omega)
    omega
  rcases cd a (by omega) (by omega) with r | l
  · have x := u.avoid D.b v.hi (by have := C.left; omega) r
    omega
  · have y := v.avoid C.a u.lo l (by have := D.right; omega)
    omega

theorem unique (u : Uses C s) (v : Uses D s) (cd : Sep C D) (dc : Sep D C) :
    C.a = D.a ∧ C.b = D.b := by
  have h := no_cross u v cd
  have g := no_cross v u dc
  have eq : C.a = D.a := Nat.le_antisymm (Nat.le_of_not_gt g) (Nat.le_of_not_gt h)
  refine ⟨eq, ?_⟩
  have hc := u.more
  have hd := v.more
  have ac := C.order
  have ad := D.order
  rcases Nat.lt_trichotomy C.b D.b with e | e | e
  · have t := mass_lt (C := D) (D := C) (by omega) (Nat.le_of_lt e) D.b v.hi
        (by omega) (by omega) (by omega)
    omega
  · exact e
  · have t := mass_lt (C := C) (D := D) (by omega) (Nat.le_of_lt e) C.b u.hi
        (by omega) (by omega) (by omega)
    omega
end OddBoxes

namespace OddBoxes

def subsets : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => subsets k ++ (subsets k).map (k :: ·)

def odd (s : List Nat) : Bool := s.length % 2 == 1
def valid (k : Nat) (s : List Nat) : Prop :=
    s.Pairwise (· > ·) ∧ ∀ x ∈ s, x < k

theorem member {k : Nat} {s : List Nat} (v : valid k s) : s ∈ subsets k := by
  induction k generalizing s with
  | zero =>
    cases s with
    | nil => simp [subsets]
    | cons x xs => have t := v.2 x (by simp); omega
  | succ k ih =>
    rw [subsets,List.mem_append]
    by_cases w : k ∈ s
    · right
      cases s with
      | nil => simp at w
      | cons x xs =>
        obtain ⟨t,h⟩ := List.pairwise_cons.mp v.1
        have xt := v.2 x (by simp)
        have e : k = x := by
          rcases List.mem_cons.mp w with e | m
          · exact e
          · have := t k m; omega
        subst x
        exact List.mem_map.mpr ⟨xs, ih ⟨h,t⟩, rfl⟩
    · left
      apply ih
      refine ⟨v.1, ?_⟩
      intro x m
      have t := v.2 x m
      have n : x ≠ k := fun e => w (e ▸ m)
      omega

theorem all_count (k : Nat) : (subsets k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [subsets,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

theorem pair_count (L : List (List Nat)) (k : Nat) :
    (L.filter odd).length + ((L.map (k :: ·)).filter odd).length = L.length := by
  induction L with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, List.filter_cons, List.length_cons, odd, beq_iff_eq] at *
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem odd_count (k : Nat) :
    ((subsets (k+1)).filter odd).length = 2^k := by
  rw [subsets,List.filter_append,List.length_append,pair_count,all_count]
end OddBoxes

namespace OddBoxes

/-- The combinatorial assumptions after the within-column path encoding. -/
structure Board (k : Nat) (X : Type) where
  code : X → List Nat
  col : X → Column
  validCode : ∀ x, valid k (code x)
  interior : ∀ x, (code x).length ≠ 1 → Uses (col x) (code x)
  separated : ∀ x y, (code x).length ≠ 1 → (code y).length ≠ 1 → Sep (col x) (col y)
  singleton : ∀ x y, (code x).length = 1 → code x = code y → x = y
  withinCol : ∀ x y, (col x).a = (col y).a → (col x).b = (col y).b →
    code x = code y → x = y

variable {k : Nat} {X : Type}

theorem Board.inject (B : Board k X) (x y : X) (h : B.code x = B.code y) : x = y := by
  by_cases e : (B.code x).length = 1
  · exact B.singleton x y e h
  have f : (B.code y).length ≠ 1 := by rw [← h]; exact e
  have u := B.interior x e
  have v := B.interior y f
  rw [← h] at v
  have s := unique u v (B.separated x y e f) (B.separated y x f e)
  exact B.withinCol x y s.1 s.2 h

theorem Board.isOdd (B : Board k X) (x : X) : odd (B.code x) = true := by
  unfold odd
  rw [beq_iff_eq]
  by_cases e : (B.code x).length = 1
  · omega
  have t := (B.interior x e).more
  omega

theorem Board.pack (B : Board k X) (S : List X) (L : List (List Nat))
    (nd : S.Nodup) (sub : ∀ x ∈ S, B.code x ∈ L) : S.length ≤ L.length := by
  induction S generalizing L with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h,n⟩ := List.nodup_cons.mp nd
    have m := sub x (by simp)
    have w : ∀ y ∈ xs, B.code y ∈ L.erase (B.code x) := by
      intro y hy
      have ne : B.code y ≠ B.code x := fun e => h (B.inject y x e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub y (by simp [hy]))
    have t := ih _ n w
    rw [List.length_erase_of_mem m] at t
    cases L with
    | nil => simp at m
    | cons a l => simp at t; simp; omega

theorem Board.count (B : Board (k+1) X) (S : List X) (nd : S.Nodup) :
    S.length ≤ 2^k := by
  rw [← odd_count k]
  apply B.pack S _ nd
  exact fun x _ => List.mem_filter.mpr ⟨member (B.validCode x), B.isOdd x⟩

theorem Board.low (B : Board k X) (S : List X) (nd : S.Nodup) (t : Nat)
    (small : ∀ x ∈ S, (B.code x).length ≤ 2*t+1) :
    S.length ≤ (((subsets k).filter odd).filter (fun s => s.length ≤ 2*t+1)).length := by
  apply B.pack S _ nd
  intro x h
  apply List.mem_filter.mpr
  exact ⟨List.mem_filter.mpr ⟨member (B.validCode x), B.isOdd x⟩,
         decide_eq_true (small x h)⟩
end OddBoxes

namespace OddBoxes

/-- The row after choosing the smallest right endpoint forced by later columns. -/
structure Row (X : Type) where
  a : X → Nat
  b : X → Nat
  width : X → Nat
  pos : ∀ x, 1 ≤ a x
  lt : ∀ x, a x < b x

namespace Row
variable {X : Type} (D : Row X)

def crosses (x y : X) := D.a x < D.a y ∧ D.a y ≤ D.b x ∧ D.b x < D.b y
def feasible (l r : X → Nat) : Prop :=
  (∀ x, 1 ≤ l x ∧ l x ≤ D.a x ∧ D.b x ≤ r x ∧ r x ≤ D.width x + l x) ∧
  ∀ x y, D.crosses x y → D.b y ≤ r x ∨ l y ≤ D.a x

/-- A trace identifies a column attaining each nontrivial maximum. -/
structure Trace (l r : X → Nat) : Prop where
  small : ∀ x, l x = max 1 (r x - D.width x)
  base : ∀ x, D.b x ≤ r x
  force : ∀ x y, D.crosses x y → D.a x < l y → D.b y ≤ r x
  attained : ∀ x, r x = D.b x ∨ ∃ y, D.crosses x y ∧ D.a x < l y ∧ r x = D.b y

theorem success {l r : X → Nat} (h : D.Trace l r) (fits : ∀ x, l x ≤ D.a x) :
    D.feasible l r := by
  constructor
  · intro x
    have := h.small x
    have := h.base x
    have := fits x
    omega
  · intro x y xy
    by_cases n : l y ≤ D.a x
    · exact Or.inr n
    · exact Or.inl (h.force x y xy (by omega))

theorem minimal {l r u v : X → Nat} (h : D.Trace l r) (other : D.feasible u v)
    (k : Nat) (bounded : ∀ x, D.a x < k) (x : X) : l x ≤ u x ∧ r x ≤ v x := by
  suffices g : ∀ n : Nat, ∀ z, k - D.a z ≤ n → l z ≤ u z ∧ r z ≤ v z by
    exact g k x (by omega)
  intro n
  induction n with
  | zero =>
    intro z _
    have := bounded z
    omega
  | succ n ih =>
    intro z hz
    have t := other.1 z
    have rv : r z ≤ v z := by
      rcases h.attained z with e | ⟨y,zy,ly,e⟩
      · omega
      have lt := zy.1
      have tmp := ih y (by omega)
      have m := other.2 z y zy
      omega
    have := h.small z
    omega

end Row
#print axioms Board.count
#print axioms Board.low
#print axioms Row.success
#print axioms Row.minimal
end OddBoxes

