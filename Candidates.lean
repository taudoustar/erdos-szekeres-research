import CommonSteps
/-!
# Lists of candidate subsets, valid after any restriction

Lean 4.24.0, Std. A vertex with no membership is forbidden by testing a
singleton. A repeated vertex in an odd closed walk cuts off a shorter odd
closed walk. We only assume the halving property up to the given list size.
-/
namespace Candidate
variable {V : Type} {r n : Nat} {mem : V → Nat → Bool}

/-- Membership count for one choice along the first n terms. -/
def total (f : Nat → V) (h : V → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => total f h k + (h (f k)).toNat

def Good (r : Nat) (mem : V → Nat → Bool) : Prop :=
  ∀ (n : Nat) (f : Nat → V), 0<n → n≤r →
    (∀ i j, i<j → j<n → f i ≠ f j) →
    ∃ c, c<r ∧ n ≤ 2 * total f (fun x => mem x c) n

def Apart (r : Nat) (mem : V → Nat → Bool) (x y : V) : Prop :=
  ∀ c, c<r → mem x c = true → mem y c = false

def Walk (r : Nat) (mem : V → Nat → Bool) (f : Nat → V) (n : Nat) : Prop :=
  ∀ i, i<n → Apart r mem (f i) (f (i+1))

variable {f : Nat → V}

theorem count_walk (w : Walk r mem f n) {c : Nat} (hc : c<r) :
    2 * total f (fun x => mem x c) n + (mem (f n) c).toNat ≤
      n + (mem (f 0) c).toNat := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have q := ih (fun i h => w i (by omega))
    have t : (mem (f n) c).toNat + (mem (f (n+1)) c).toNat ≤ 1 := by
      cases e : mem (f n) c with
      | false => cases mem (f (n+1)) c <;> decide
      | true => rw [w n (by omega) c hc e]; decide
    rw [total]
    omega

theorem Good.odd (ok : Good r mem) (w : Walk r mem f n)
    (closed : f n = f 0) (odd : n%2=1) (b : n≤r) : False := by
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    by_cases simpLoop : ∀ i j, i<j → j<n → f i ≠ f j
    · obtain ⟨c,hc,h⟩ := ok n f (by omega) b simpLoop
      have t := count_walk w hc
      rw [closed] at t
      omega
    have rep : ∃ i j, i<j ∧ j<n ∧ f i=f j := by
      apply Classical.byContradiction
      intro neg
      exact simpLoop (fun i j lt jn eq => neg ⟨i,j,lt,jn,eq⟩)
    obtain ⟨i,j,lt,jn,eq⟩ := rep
    by_cases o : (j-i)%2=1
    · let g := fun k => f (i+k)
      apply ih (j-i) (by omega) (f:=g) _ _ o (by omega)
      · intro k hk
        simpa [g,Nat.add_assoc] using w (i+k) (by omega)
      · simp [g,show i+(j-i)=j by omega,eq]
    · let g := fun k => if k < i then f k else f (k+(j-i))
      have gp : ∀ k, k ≤ i → g k = f k := by
        intro k h
        by_cases m : k<i
        · simp [g,m]
        have a : k=i := by omega
        subst k
        simp [g,show i+(j-i)=j by omega,eq]
      have gs : ∀ k, i ≤ k → g k = f (k+(j-i)) := by
        intro k h
        simp [g,show ¬k<i by omega]
      apply ih (n-(j-i)) (by omega) (f:=g) _ _ (by omega) (by omega)
      · intro k hk
        by_cases m : k<i
        · rw [gp k (by omega),gp (k+1) (by omega)]
          exact w k (by omega)
        · rw [gs k (by omega),gs (k+1) (by omega),
            show k+1+(j-i)=k+(j-i)+1 by omega]
          exact w (k+(j-i)) (by omega)
      · rw [gp 0 (by omega),gs _ (by omega),
          show n-(j-i)+(j-i)=n by omega,closed]

end Candidate

namespace Candidate
variable {V : Type} {r m : Nat} {mem : V → Nat → Bool}

theorem alternating (ok : Good (2*m+1) mem) (x y : Nat → V)
    (hX : ∀ i, i≤m → ∀ c, c<2*m+1 → mem (x i) c = true → i ≤ c ∧ c < i+m)
    (hY : ∀ i, i<m → ∀ c, c<2*m+1 → mem (y i) c = true → c < i ∨ i+m < c) : False := by
  let f := fun i => if i=2*m+1 then x 0 else if i%2=0 then x (i/2) else y (i/2)
  have w : Walk (2*m+1) mem f (2*m+1) := by
    intro i hi c hc e
    by_cases ec : mem (f (i+1)) c = true
    · have a : i≠2*m+1 := by omega
      by_cases b : i+1=2*m+1
      · simp only [f, if_pos b] at ec
        simp only [f, if_neg a, if_pos (show i%2=0 by omega)] at e
        have := hX _ (by omega) c hc e
        have := hX _ (by omega) c hc ec
        omega
      by_cases z : i%2=0
      · simp only [f,if_neg a,if_pos z] at e
        simp only [f,if_neg b,if_neg (show ¬(i+1)%2=0 by omega)] at ec
        have := hX _ (by omega) c hc e
        have := hY _ (by omega) c hc ec
        omega
      · simp only [f,if_neg a,if_neg z] at e
        simp only [f,if_neg b,if_pos (show (i+1)%2=0 by omega)] at ec
        have := hY _ (by omega) c hc e
        have := hX _ (by omega) c hc ec
        omega
    · simp [ec]
  apply ok.odd w _ (by omega) (by omega)
  simp [f]

/-- One of two windows of size m+1 covers the whole vertex set.
In the first alternative use the complement of [i,i+m).
In the second use [i,i+m]. -/
theorem Good.cover (ok : Good (2*m+1) mem) :
    (∃ i, i≤m ∧ ∀ v, ∃ c, c<2*m+1 ∧ (c<i ∨ i+m≤c) ∧ mem v c=true) ∨
    (∃ i, i<m ∧ ∀ v, ∃ c, i≤c ∧ c≤i+m ∧ mem v c=true) := by
  apply Classical.byContradiction
  intro h
  have ax (i : Nat) (hi : i≤m) :
      ∃ v, ∀ c, c<2*m+1 → mem v c=true → i ≤ c ∧ c<i+m := by
    apply Classical.byContradiction
    intro neg
    apply h
    left
    refine ⟨i,hi,?_⟩
    intro v
    apply Classical.byContradiction
    intro nv
    exact neg ⟨v,fun c hc e => Classical.byContradiction
      (fun z => nv ⟨c,hc,by omega,e⟩)⟩
  have ay (i : Nat) (hi : i<m) :
      ∃ v, ∀ c, c<2*m+1 → mem v c=true → c<i ∨ i+m<c := by
    apply Classical.byContradiction
    intro neg
    apply h
    right
    refine ⟨i,hi,?_⟩
    intro v
    apply Classical.byContradiction
    intro nv
    exact neg ⟨v,fun c _ e => Classical.byContradiction
      (fun z => nv ⟨c,by omega,by omega,e⟩)⟩
  let x := fun i => Classical.choose (ax (min i m) (by omega))
  let y := fun i => if a : i<m then Classical.choose (ay i a) else x 0
  apply alternating ok x y
  · intro i hi
    have z := Classical.choose_spec (ax (min i m) (by omega))
    unfold x
    simp only [Nat.min_eq_left hi] at z ⊢
    exact z
  · intro i hi
    simp only [y,dif_pos hi]
    exact Classical.choose_spec (ay i hi)

end Candidate

namespace Candidate
open CommonSteps

/-- A deficit in a side's column count forces at least 2b columns when
every point is included at least half the time. -/
theorem side_bound {a b r h : Int} (lt : 2*h < r)
    (e : Reach a b (r-h) 0 ((r+1)/2-h)) : 2*b ≤ r := by
  have z := e.bound 0
  simp [price] at z
  omega

/-- At most b-1 short columns leave a full chain: otherwise their
complement can be added as one more short column. -/
theorem outside {a b r : Int} (lt : r < b)
    (e : Reach a b (r+1) 0 1) : False := by
  have z := e.bound 0
  simp [price] at z
  omega

/-- A single missing membership among 2d required by four choices
still guarantees half. This includes d=0. -/
theorem four {d a b c e : Nat} (enough : 2*d ≤ a+b+c+e+1) :
    d≤2*a ∨ d≤2*b ∨ d≤2*c ∨ d≤2*e := by omega

/-- Weight of all incidences computed in two orders. -/
theorem light_side {r w z : Nat} (pos : 0<r) (atMost : 2*z ≤ r*(2*w))
    (allHeavy : r*(2*w+1) ≤ 2*z) : False := by
  rw [Nat.mul_add,Nat.mul_one] at allHeavy
  omega

end Candidate
