import Std
/-! Numerical parts of 反向块与满长近链.md. Natural-number lengths, counts,
    and budgets. The geometric incidences are supplied as hypotheses. -/
namespace SingleOpposite

/-- The extra unit on each noninitial horizontal step forces purity. -/
theorem pure (q len blocks tail : Nat) (positive : 0 < blocks)
    (charge : len + (blocks-1) + tail ≤ q) (full : q ≤ len) :
    blocks = 1 ∧ tail = 0 := by omega

/-- A vertical step on its own has room for at most r near successors. -/
theorem isolated (q r x t v s γ : Nat)
    (cut : s+t = x+r+v+1) (side : s+γ ≤ q+x)
    (hard : t < γ+v) : r+1 < q := by omega

/-- Cost of the retained near chains. Zero-length chains are allowed. -/
theorem rows (q t b n : Nat) (sizes : List Nat)
    (size : sizes.length = t)
    (upper : ∀ a ∈ sizes, a ≤ q)
    (full : sizes.count q ≤ b)
    (content : n ≤ sizes.sum) : n+t ≤ q*t+b := by
  have aux (xs : List Nat) (h : ∀ a ∈ xs, a ≤ q) :
      xs.sum + xs.length ≤ q * xs.length + xs.count q := by
    induction xs with
    | nil => simp
    | cons a l ih =>
      have h₀ := h a (by simp)
      have h₁ := ih (fun b hb => h b (by simp [hb]))
      by_cases e : a = q
      · subst a
        simp only [List.sum_cons, List.length_cons, Nat.mul_succ, List.count_cons,
                   beq_self_eq_true, if_true]
        omega
      · simp only [List.sum_cons, List.length_cons, Nat.mul_succ, List.count_cons,
                   show (a == q) = false by simp [e]]
        omega
  have z := aux sizes upper
  rw [size] at z
  omega

/-- In the absence of early long blocks the later ones and a possible
    all-tail chain pay for the entire vertical contribution. -/
theorem later (q x t v s r a c γ : Nat)
    (cut : s+t = x+r+v+1) (side : s+γ ≤ q+x)
    (mass : q + a + c ≤ γ + r + 1) : a+c+v ≤ t := by omega

theorem both (q x t v s r a b c γ p : Nat)
    (ht : t ≤ x) (cut : s+t = x+r+v+1)
    (mass : q + a + c ≤ γ + r + 1)
    (cost : b + s + γ ≤ p) (cap : p + 2 ≤ q+t) :
    a+b+c+v+2 ≤ t := by omega

/-- Try inserting either zero or min(v,t-γ) far units.
    If both counts fail, q is forced to be large. -/
theorem necessary (q x t v s r b e γ p w n : Nat)
    (cut : s+t = x+r+v+1) (hv : 0 < v)
    (cost : b+s+γ ≤ p) (cap : p+w+1 ≤ q+t)
    (first : n+t ≤ q*t+b)
    (second : n+min v (t-γ)+t ≤ q*t+b+e)
    (hard : t < v+γ) (fail : q*t < n+v) :
    t < b+v ∧ x+r+3+w ≤ q+e := by
  rw [Nat.min_eq_right (by omega : t-γ ≤ v)] at second
  omega

/-- Every earlier long block sees a charged (q-1)-block and then y.
    This bounds the number of earlier long blocks. -/
theorem location (q t s v b k p : Nat) (hv : v+1 ≤ s)
    (gap : t < b+v) (pos : 0 < k)
    (pay : k+q+s ≤ p+1) (cap : p+2 ≤ q+t) :
    k+3 ≤ b ∧ v+3 ≤ t := by omega

/-- In a failing instance let e count the horizontal blocks of length
    q-1 that can precede y on a near chain. A q-block has to be last
    among these two kinds. -/
theorem limit (t b e v : Nat) (vt : v ≤ t) (gap : t < b+v)
    (row : e+b ≤ t)
    (earliest : e = 0 ∨ e+b < t ∨ v+3 ≤ t) :
    e+1 ≤ v ∧ (0 < e → e+2 ≤ t) ∧ (v<t → 0<e → e+3 ≤ t) := by
  -- If a q-block is first, equality in e+b ≤ t can occur.
  omega

/-- An exterior point on a chain is preceded on that chain only
    by exterior points of the same branch. If every surviving exterior
    point has a predecessor, a chain using one cannot be maximum.
    The other branch has independent length z. -/
theorem outerCut (t a b d z : Nat) (full : a+b+z = t)
    (first : a = 0) (deeper : 1 < d)
    (bound : (d-1)+b+z ≤ t) : False := by omega

/-- Cost of inserting one intervening block at width t-1. -/
theorem middle (t r p a removed : Nat)
    (pos : 1 < t) (budget : r ≤ p)
    (cost : removed ≤ r+2-t) (enough : 0 < removed → t-1 ≤ r)
    (eligible : t-1 ≤ p → r = p → 1 ≤ a) :
    removed ≤ (p+1-t) + a := by omega

/-- Starting with the outer and inner cuts, then reinserting the long
    block. The residual reserve is at least x-t+2. -/
theorem reserve (t x q v s r γ p w : Nat) (xt : t ≤ x)
    (cut : s+t = x+r+v+1) (reach : s+1+γ ≤ p)
    (width : p+w+1 = q+t) :
    let take := t-1-γ
    let spend := r+(γ+1-t)
    v+w+spend+(x-t)+2 ≤ take+q := by
  dsimp
  omega

theorem finish (t q b e j n v h lost kept : Nat)
    (made : n+v+h ≤ kept+lost)
    (grid : kept+t ≤ q*t+b+min j e)
    (fees : lost+b+min j e ≤ h+t) :
    n+v ≤ q*t := by omega

end SingleOpposite
