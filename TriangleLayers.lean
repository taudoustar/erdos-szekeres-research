import Std
/-!
# A sharp bound for a triangular hull and separated layers
Lean 4.24, Std only. See 三角形凸包与三种边色.md, sections 3--5.

Row.bounds and Row.step express the local rank inequalities, with f,g counting
edges. Board.together and Board.lower are the geometric inequalities (7).
Board.count verifies the full numerical upper bound from these hypotheses.
It does not formalize the geometric reduction, equality examples or converse.
-/


namespace TriangleLayers
variable {K a b t x y : Nat}

def loadTo (K : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => loadTo K i + (i+1)*(K-(i+1))

theorem mono {i j : Nat} (h : i ≤ j) : loadTo K i ≤ loadTo K j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    simp [this]
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e]; exact Nat.le_refl _
    have h' := ih (by omega)
    conv => rhs; rw [loadTo]
    omega

theorem weight (h : 0 < t) (u : t < K) : K-1 ≤ t*(K-t) := by
  have m := Nat.mul_le_mul_left (t-1) (show 1 ≤ K-t from by omega)
  have w := Nat.add_mul (t-1) 1 (K-t)
  rw [show t-1+1=t from by omega, Nat.one_mul] at w
  rw [Nat.mul_one] at m
  omega

theorem extend (lo : 0 < x) (hi : x ≤ t) (lt : t < K) :
    loadTo K (x-1) + t*(K-x) ≤ loadTo K t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [loadTo]
    by_cases e : x=t+1
    · subst x; simp
    have r := ih (by omega) (by omega)
    have w := weight (t:=t+1) (by omega) lt
    rw [Nat.succ_mul]
    omega

theorem pay (e : y = max (x+1) a) (bound : y < K)
    (room : x+b < K) : loadTo K x + a*b ≤ loadTo K y := by
  by_cases h : y+b ≤ K
  · have m := mono (K:=K) (i:=x) (j:=y-1) (by omega)
    have n := Nat.mul_le_mul (show a ≤ y by omega) (show b ≤ K-y by omega)
    have p : loadTo K y = loadTo K (y-1) + y*(K-y) := by
      cases y with
      | zero => omega
      | succ y => rw [loadTo]; simp
    omega
  · have eq : y=a := by omega
    subst a
    have m := mono (K:=K) (i:=x) (j:=K-b-1) (by omega)
    have n := extend (K:=K) (x:=K-b) (by omega) (by omega) bound
    rw [show K-(K-b)=b from by omega] at n
    omega

theorem formula (n : Nat) (hn : n ≤ K) :
    6 * loadTo K n + n*(n+1)*(2*n+1) = 3*K*n*(n+1) := by
  induction n with
  | zero => simp [loadTo]
  | succ n ih =>
    have eq := ih (by omega)
    have sub : K-(n+1)+(n+1)=K := by omega
    rw [loadTo]
    grind

theorem total (h : 1 ≤ K) : 6*loadTo K (K-1) = (K+1)*K*(K-1) := by
  have eq := formula (K:=K) (K-1) (by omega)
  have sub : K-1+1=K := by omega
  grind
end TriangleLayers


namespace TriangleLayers

/-- The rank functions f and g count edges here. α and β count vertices.
    Each alternative in step is the inequality for a color 1 or 2 edge. -/
structure Row where
  n : Nat
  a : Nat
  b : Nat
  α : Nat
  β : Nat
  f : Nat → Nat
  g : Nat → Nat
  bounds : ∀ x, x < n → f x ≤ a ∧ g x ≤ b ∧ f x < α ∧ g x < β
  step : ∀ x y, x < y → y < n →
    (g x < g y ∧ f x < a) ∨ (f y < f x ∧ g y < b)

def box (a : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | b+1 => box a b ++ (List.range a).map (fun i => (i,b))

theorem box_len (a b : Nat) : (box a b).length = a*b := by
  induction b with
  | zero => simp [box]
  | succ b ih => simp [box,ih,Nat.mul_succ]

theorem in_box {a b x y : Nat} (h : x<a) (e : y<b) : (x,y) ∈ box a b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [box,List.mem_append]
    by_cases eq : y=b
    · subst b; exact .inr (List.mem_map.mpr ⟨x,List.mem_range.mpr h,rfl⟩)
    · exact .inl (ih (by omega))

namespace Row
variable (R : Row) {x y : Nat}

def rank (p : Nat) := (R.f p, R.g p)

theorem unique (i : x < R.n) (j : y < R.n) (h : R.rank x = R.rank y) : x=y := by
  simp only [rank, Prod.mk.injEq] at h
  rcases Nat.lt_trichotomy x y with lt|eq|gt
  · have := R.step _ _ lt j; omega
  · exact eq
  · have := R.step _ _ gt i; omega

theorem inside (lt : x<y) (j : y < R.n) :
    R.rank x ∈ box R.a R.b ∨ R.rank y ∈ box R.a R.b := by
  have u := R.bounds _ (show x<R.n by omega)
  have v := R.bounds _ j
  rcases R.step _ _ lt j with h|h
  · exact .inl (in_box h.2 (by omega))
  · exact .inr (in_box (x:=R.f y) (by omega) h.2)

theorem count_aux (S : List Nat) (T : List (Nat × Nat)) (nd : S.Nodup)
    (valid : ∀ i ∈ S, i < R.n) (sub : ∀ i ∈ S, R.rank i ∈ T) :
    S.length ≤ T.length := by
  induction S generalizing T with
  | nil => simp
  | cons p S ih =>
    have h := valid p (by simp)
    have m := sub p (by simp)
    obtain ⟨ne,ns⟩ := List.nodup_cons.mp nd
    have G : ∀ q ∈ S, q < R.n := fun q hq => valid q (by simp [hq])
    have dl : ∀ q ∈ S, R.rank q ∈ T.erase (R.rank p) := by
      intro q hq
      have t : R.rank q ≠ R.rank p := fun e => ne (R.unique (G q hq) h e ▸ hq)
      exact (List.mem_erase_of_ne t).mpr (sub _ (by simp [hq]))
    have v := ih _ ns G dl
    rw [List.length_erase_of_mem m] at v
    rw [List.length_cons]
    cases T with
    | nil => simp at m
    | cons t T => simp at v; simp; omega

theorem count (T : List (Nat × Nat)) (h : ∀ i, i < R.n → R.rank i ∈ T) :
    R.n ≤ T.length := by
  have e := R.count_aux (List.range R.n) T List.nodup_range
    (fun _ m => List.mem_range.mp m) (fun _ m => h _ (List.mem_range.mp m))
  simpa only [List.length_range] using e

theorem plain : R.n ≤ R.α*R.β := by
  rw [← box_len]
  apply R.count
  intro i h
  have u := R.bounds _ h
  exact in_box u.2.2.1 u.2.2.2

theorem plus_one : R.n ≤ R.a*R.b+1 := by
  by_cases bad : ∃ x, x < R.n ∧ R.rank x ∉ box R.a R.b
  · obtain ⟨x,h,out⟩ := bad
    rw [← box_len, ← List.length_cons (a:=R.rank x)]
    apply R.count
    intro y j
    rw [List.mem_cons]
    rcases Nat.lt_trichotomy y x with lt|eq|gt
    · exact .inr ((R.inside lt h).resolve_right out)
    · subst y; exact .inl rfl
    · exact .inr ((R.inside gt j).resolve_left out)
  · have e := R.count (box R.a R.b) (by
      intro i h
      exact Classical.byContradiction (fun w => bad ⟨i,h,w⟩))
    rw [box_len] at e
    omega

end Row
end TriangleLayers


namespace TriangleLayers

/-- The cross-row assumptions are the two bounds (7) from the common
    endpoints and the cup through the projected hull vertex. -/
structure Board (K r : Nat) where
  A : Nat → Row
  left : (A 0).a = 0
  start : (A 0).α = 1
  finish : (A (r+1)).β = 1
  together : ∀ i j, i<j → j≤r+1 → (A i).a + (A j).b + (j-i) ≤ K
  lower : ∀ i, i≤r → (A i).α + (A (i+1)).β ≤ K

namespace Board
variable {K r i j : Nat} (B : Board K r)

def z : Nat → Nat
  | 0 => 0
  | t+1 => max (z t + 1) (B.A (t+1)).a

def size : Nat → Nat
  | 0 => 0
  | t+1 => size t + (B.A (t+1)).n

theorem line (h : i<j) (l : j≤r+1) :
    B.z i + (B.A j).b + (j-i) ≤ K := by
  induction i with
  | zero =>
    have t := B.together _ _ h l
    rw [B.left] at t
    exact t
  | succ i ih =>
    have p := ih (by omega)
    have q := B.together _ _ h l
    rw [z]
    omega

theorem right (h : i≤r) : B.z i + (r+1-i) ≤ K := by
  have p := B.line (i:=i) (j:=r+1) (by omega) (by omega)
  omega

theorem slots (h : i<r) :
    loadTo K (B.z i) + (B.A (i+1)).a*(B.A (i+1)).b ≤ loadTo K (B.z (i+1)) := by
  have p := B.line (i:=i) (j:=i+1) (by omega) (by omega)
  have q := B.right (i:=i+1) (by omega)
  exact pay (by rw [z]) (by omega) (by omega)

theorem packing (h : i≤r) : B.size i ≤ loadTo K (B.z i) + i := by
  induction i with
  | zero => simp [size,z,loadTo]
  | succ i ih =>
    have p := ih (by omega)
    have q := B.slots (i:=i) (by omega)
    have t := (B.A (i+1)).plus_one
    rw [size]
    omega

theorem full_z (h : i≤r) (full : r+1=K) : B.z i=i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have u := B.right h
    have v := ih (by omega)
    have w : B.z i+1 ≤ B.z (i+1) := by rw [z]; omega
    omega

theorem propagate (h : i≤r) (full : r+1=K)
    (tight : B.size i = loadTo K (B.z i) + i) : i+1 ≤ (B.A i).α := by
  induction i with
  | zero => simp [B.start]
  | succ i ih =>
    have p := B.packing (i:=i) (by omega)
    have q := B.slots (i:=i) (by omega)
    have t := (B.A (i+1)).plus_one
    rw [size] at tight
    have prev := ih (by omega) (by omega)
    have v := B.lower i (by omega)
    have top := (B.A (i+1)).plain
    by_cases e : i+2 ≤ (B.A (i+1)).α
    · exact e
    have w := Nat.mul_le_mul (show (B.A (i+1)).α ≤ i+1 by omega)
      (show (B.A (i+1)).β ≤ K-(i+1) by omega)
    rw [B.full_z h full] at tight
    rw [B.full_z (i:=i) (by omega) full] at p
    rw [loadTo] at tight
    omega

theorem count (h : 2≤K) :
    6*(B.size r+3) ≤ 6*(K+1)+(K+1)*K*(K-1) := by
  have p := B.packing (i:=r) (by omega)
  have hi := B.right (i:=r) (by omega)
  have lo := B.right (i:=0) (by omega)
  have t := mono (K:=K) (i:=B.z r) (j:=K-1) (by omega)
  rw [← total (by omega : 1≤K)]
  by_cases e : r+1=K ∧ B.size r = loadTo K (B.z r) + r
  · have v := B.propagate (i:=r) (by omega) e.1 e.2
    have w := B.lower r (by omega)
    rw [B.finish] at w
    omega
  · omega

end Board
end TriangleLayers

