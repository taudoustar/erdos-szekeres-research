import RotationBalls

/-!
# Counting with a distinguished point and two subproblems
See 指定点与两侧的分解.md. All chain lengths inside the middle group count edges.
The ranks of the two remaining groups exclude the distinguished point.
-/

namespace ClusterRoot
open Rotation

variable {m : Nat} {s t x y a b l u v w : Int}

/-- First l levels of the m-dimensional cube. -/
def H (m : Nat) (l : Int) := B m (l-1)

theorem zero : H m 0 = 0 := B_empty (by omega)
theorem one : H m 1 = 1 := B_zero

theorem step : H (m+1) l = H m l + H m (l-1) := B_step

theorem mono (le : x ≤ y) : H m x ≤ H m y := B_mono (by omega)

theorem pair (h : x+y=m+1) : H m x + H m y = T m :=
  B_pair (by omega)

theorem full : H m m + 1 = T m := by
  have z : H m m + H m 1 = T m := pair (by omega)
  rw [one] at z
  exact z

theorem add (x0 : 0 ≤ x) (y0 : 0 ≤ y) (cap : x+y ≤ m+1) :
    H m x + H m y ≤ H m (x+y) := by
  induction m generalizing x y with
  | zero =>
    by_cases e : x=0
    · simp [e,zero]
    · simp [show y=0 by omega,zero]
  | succ m ih =>
    by_cases e : x+y=(m+1:Nat)+1
    · rw [pair e]
      unfold H
      rw [B_all (by omega)]
      omega
    by_cases h : x=0
    · simp [h,zero]
    by_cases g : y=0
    · simp [g,zero]
    have a := ih x0 y0 (by omega)
    have b := ih (x:=x-1) (y:=y) (by omega) y0 (by omega)
    have c := mono (m:=m) (x:=y-1) (y:=y) (by omega)
    rw [step,step,step,show x+y-1=x-1+y by omega]
    omega

theorem middle (x0 : 0 ≤ x) (y0 : 0 ≤ y) (cap : x+y < m) :
    B m x + B m y ≤ B m (x+y) + 1 := by
  induction m generalizing x y with
  | zero => omega
  | succ m ih =>
    by_cases e : x+y=m
    · have z := B_pair (m:=m+1) (p:=x) (q:=y) (by omega)
      have p := full (m:=m+1)
      unfold H at p
      rw [show ((m+1:Nat):Int)-1=x+y by omega] at p
      omega
    have a := ih x0 y0 (by omega)
    have b := add (m:=m) x0 y0 (by omega)
    unfold H at b
    rw [B_step,B_step,B_step]
    omega

theorem strip (h : y<s) :
    H m y + C m (s-1) (m-y) = H m s := by
  rw [C_wide (by omega)]
  have z := B_pair (m:=m) (p:=y-1) (q:=(m:Int)-y) (by omega)
  unfold H
  omega

theorem gap (lo : 1 ≤ s) (hi : s<m) :
    H m s + C m (s-1) (m-s) + 1 ≤ H m (s+1) := by
  have p := strip (m:=m) (s:=s+1) (y:=s) (by omega)
  rw [show s+1-1=s by omega,C_Pascal lo (by omega) (by omega)] at p
  have z := C_one (m:=m) (l:=s) (k:=(m:Int)-s-1) (by omega) (by omega)
  omega

theorem join (t0 : 0 ≤ t) (s0 : 1 ≤ s) (y0 : 0 ≤ y) (l0 : l ≤ m)
    (ts : t+s ≤ l) (ty : t+y ≤ l) (yl : y<l) :
    H m t + H m y + C m (s-1) (m-y) ≤ H m l := by
  by_cases h : y<s
  · have p := strip (m:=m) h
    have u := add (m:=m) t0 (y:=s) (by omega) (by omega)
    have v := mono (m:=m) ts
    omega
  · have p := C_inc (m:=m) (i:=s-1) (l:=y-1) (j:=(m:Int)-y)
      (k:=(m:Int)-y) (by omega) (by omega)
    have g := gap (m:=m) (s:=y) (by omega) (by omega)
    have v := mono (m:=m) (x:=y+1) (y:=l) (by omega)
    by_cases e : t=0
    · simp [e,zero]; omega
    have b := middle (m:=m) (x:=t-1) (y:=y) (by omega) y0 (by omega)
    have w := mono (m:=m) ty
    unfold H at *
    rw [show y+1-1=y by omega] at g
    rw [show t-1+y=t+y-1 by omega] at b
    omega


/-- A certificate for a tree with a fixed distinguished point. The local
cost uses the two actual chain bounds and is monotone in both arguments. -/
inductive Tree (m : Nat) : Int → Int → Prop where
  | empty : Tree m 0 0
  | node {l t y a b u v w : Int}
      (left : Tree m t u) (right : Tree m y v)
      (a0 : 0 ≤ a) (b0 : 0 ≤ b)
      (cap : l ≤ m) (sa : t+a+1 ≤ l) (bySide : y+b ≤ m)
      (yb : y < l) (sum : t+y ≤ l) (cost : w ≤ C m a b) :
      Tree m l (u+v+w)

theorem rank_bounds (h : Tree m l w) : 0 ≤ l ∧ l ≤ m := by
  induction h with
  | empty => omega
  | node => omega

theorem count (h : Tree m l w) : w ≤ H m l := by
  induction h with
  | empty => rw [zero]; omega
  | @node l t y a b u v w hl hr a0 b0 cap sa bySide yb sum cost ihl ihr =>
    have z := join (m:=m) (s:=a+1) (rank_bounds hl).1 (by omega) (rank_bounds hr).1
      cap (by omega) sum yb
    rw [show a+1-1=a by omega] at z
    have p := C_inc (m:=m) (i:=a) (l:=a) (j:=b) (k:=(m:Int)-y) (by omega) (by omega)
    omega

theorem polygon (h : Tree m l w) : w+1 ≤ (2:Int)^m := by
  have z := count h
  have g := mono (m:=m) (rank_bounds h).2
  have p := full (m:=m)
  unfold T at p
  omega

/-- Cost via an ordinary binomial coefficient when the sum of the two
chain lengths is at most m+1, including the boundary m+1. -/
theorem short (a0 : 0 ≤ a) (b0 : 0 ≤ b) (h : a+b ≤ m+1) :
    C m a b = F 0 (a+b).toNat a b := by
  by_cases e : a+b ≤ m
  · exact C_tight (by omega) e
  rw [C_wide (by omega),F_opp (by omega),show (a+b).toNat=m+1 by omega]
  rw [B_step,B_step,T_step]
  have r := B_pair (m:=m) (p:=a-1) (q:=b-1) (by omega)
  omega

/-- Equality witnesses with one chain of nodes and full binomial layers. -/
theorem sharp (cap : l ≤ m) (l0 : 0 ≤ l) : Tree m l (H m l) := by
  suffices z : ∀ k : Nat, k ≤ m → Tree m k (H m k) by
    simpa [Int.toNat_of_nonneg l0] using z l.toNat (by omega)
  intro k
  induction k with
  | zero =>
    intro _
    rw [Int.natCast_zero,zero]
    exact .empty
  | succ k ih =>
    intro e
    have t := ih (by omega)
    have z := strip (m:=m) (s:=k+1) (y:=k) (by omega)
    rw [show (k:Int)+1-1=k by omega] at z
    rw [Int.natCast_succ,← z,← Int.zero_add (H m k)]
    exact .node .empty t (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (Int.le_refl _)



theorem line (a0 : 0 ≤ a) (cap : a+1 ≤ m) : C m a 1 = a+1 := by
  suffices f : ∀ k : Nat, (k:Int)+1 ≤ m → C m (k:Int) 1 = (k:Int)+1 by
    simpa [Int.toNat_of_nonneg a0] using f a.toNat (by omega)
  intro k
  induction k with
  | zero =>
    intro _
    rw [Int.natCast_zero]
    unfold C
    rw [G_inner (by omega) (by omega), B_zero]
    omega
  | succ k ih =>
    intro h
    have w : C m (k+1) 0 = 1 := by
      rw [C_symm]
      unfold C
      rw [G_inner (by omega) (by omega), B_zero]
    have x := ih (by omega)
    rw [Int.natCast_succ,C_Pascal (by omega) (by omega) (by omega),
      show (k:Int)+1-1=k by omega,show (1:Int)-1=0 by omega,w]
    omega

theorem flat (a0 : 0 < a) (b0 : 0 < b) (cap : a+b ≤ m) : a+b ≤ C m a b := by
  suffices f : ∀ k : Nat, (k:Int)+1+b ≤ m → (k:Int)+1+b ≤ C m (k+1) b by
    have p := f (a-1).toNat (by omega)
    rw [show ((a-1).toNat:Int)+1=a by omega] at p
    exact p
  intro k
  induction k with
  | zero =>
    intro h
    rw [Int.natCast_zero,Int.zero_add,C_symm,line (by omega) (by omega)]
    omega
  | succ k ih =>
    intro h
    have x := ih (by omega)
    have w := C_one (m:=m) (l:=((k:Int)+1)+1) (k:=b-1) (by omega) (by omega)
    rw [Int.natCast_succ,C_Pascal (by omega) (by omega) (by omega),
      show (k:Int)+1+1-1=k+1 by omega]
    omega

theorem low_gap (t0 : 1 ≤ t) (s0 : 1 ≤ s) (cap : t+s ≤ m) :
    H m t + H m s + m - 1 ≤ H m (t+s) := by
  have w := middle (m:=m) (x:=t-1) (y:=s-1) (by omega) (by omega) (by omega)
  have p := strip (m:=m) (s:=t+s) (y:=t+s-1) (by omega)
  have z := flat (m:=m) (a:=t+s-1) (b:=(m:Int)-(t+s-1))
    (by omega) (by omega) (by omega)
  unfold H at *
  rw [show t-1+(s-1)=t+s-1-1 by omega] at w
  omega

/-- Any use of the first side below the exceptional top split
loses at least m-2 points. -/
theorem stable (t0 : 1 ≤ t) (s0 : 1 ≤ s) (y0 : 0 ≤ y) (l0 : l ≤ m)
    (ts : t+s ≤ l) (ty : t+y ≤ l) (ys : y+2 ≤ m) :
    H m t + H m y + C m (s-1) (m-y) + m - 2 ≤ H m l := by
  by_cases h : y<s
  · have p := strip (m:=m) h
    have u := low_gap (m:=m) t0 s0 (by omega)
    have v := mono (m:=m) ts
    omega
  · have p := C_inc (m:=m) (i:=s-1) (l:=y-1) (j:=(m:Int)-y)
      (k:=(m:Int)-y) (by omega) (by omega)
    have g := strip (m:=m) (s:=y+1) (y:=y) (by omega)
    rw [show y+1-1=y by omega,C_Pascal (by omega) (by omega) (by omega)] at g
    have z := flat (m:=m) (a:=y) (b:=(m:Int)-y-1) (by omega) (by omega) (by omega)
    have b := middle (m:=m) (x:=t-1) (y:=y) (by omega) y0 (by omega)
    have w := mono (m:=m) ty
    unfold H at *
    rw [show y+1-1=y by omega] at g
    rw [show t-1+y=t+y-1 by omega] at b
    omega

theorem top (t0 : 1 ≤ t) (s0 : 1 ≤ s) (l0 : l ≤ m)
    (ts : t+s ≤ l) (ty : t+y ≤ l) (ys : m ≤ y+1) :
    t=1 ∧ l=m ∧ y+1=m ∧
      H m t + H m y + C m (s-1) (m-y) + (m-1-s) = H m l := by
  refine ⟨by omega,by omega,by omega,?_⟩
  have g := strip (m:=m) (s:=l) (y:=y) (by omega)
  rw [show (m:Int)-y=1 by omega,line (by omega) (by omega)] at g
  rw [show (m:Int)-y=1 by omega,line (by omega) (by omega),show t=1 by omega,one]
  omega


end ClusterRoot
