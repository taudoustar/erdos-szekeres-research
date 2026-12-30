import NestedCuts

/-!
Layer selection for short opposite sides, over any finite family of paths.
See 对侧秩与斜边计数.md. Rows are indexed starting at 0. The paths, also
numbered from 0, are nonempty. Hit points are G-steps and the last vertex.
-/
open Twin
namespace Pressure
variable {n h t m i j p q L : Nat} {a : Row}

def tri (r : Nat) := total r (fun u => u+1)

theorem twice (r : Nat) : 2*tri r = r*(r+1) := by
  induction r with
  | zero => simp [tri]
  | succ r ih =>
    unfold tri at *
    rw [step, Nat.mul_add, ih]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

def pre (u : Nat → Bool) (stop : Nat) (i : Nat) :=
  if i < stop ∧ u i then 1 else 0

structure Paths (n h m t : Nat) (a : Row) where
  used : Nat → Nat → Bool
  hit : Nat → Nat → Bool
  cost : Row
  first : Row
  positive : 0 < h
  bound : ∀ p, p<h → cost p ≤ m
  attain : ∃ p, p<h ∧ cost p=m
  inside : ∀ p, p<h → first p<n
  earliest : ∀ p, p<h → ∀ i, i<n → hit p i → first p ≤ i
  subset : ∀ p, p<h → ∀ i, i<n → hit p i → used p i
  same : ∀ p, p<h → ∀ q, q<h → ∀ i j, i<j → j<n →
    used p i → used p j → used q i → used q j → hit q i → hit p i
  tail : ∀ p, p<h → cost p ≤ t + total n
    (fun i => a i * pre (used p) (first p) i)

variable (S : Paths n h m t a)
def mark (p i : Nat) := pre (S.used p) (S.first p) i
def bill (q i : Nat) := if S.hit q i then 1 else 0
def overlap (p q i : Nat) := mark S p i * bill S q i

theorem high (hL : L ≤ m) : ∃ p, p<h ∧ L ≤ S.cost p ∧
    ∀ q, q<h → L ≤ S.cost q → S.first p ≤ S.first q := by
  let score (p : Nat) := if L ≤ S.cost p then S.first p else n
  obtain ⟨p,hp,hmin⟩ := minimum score S.positive
  obtain ⟨q,hq,e⟩ := S.attain
  have g := hmin q hq
  have b := S.inside q hq
  simp only [score,if_pos (show L ≤ S.cost q by omega)] at g
  have hP : L ≤ S.cost p := by
    apply Classical.byContradiction; intro hP
    rw [if_neg hP] at g
    omega
  refine ⟨p,hp,hP,?_⟩
  intro u hu s
  simpa only [score, if_pos hP, if_pos s] using hmin _ hu

theorem meet (_hp : p<h) (hq : q<h) (hi : i<n)
    (v : 0 < overlap S p q i) :
    i < S.first p ∧ S.used p i ∧ S.used q i ∧ S.hit q i := by
  simp only [overlap,mark,bill,pre] at v
  split at v <;> rename_i H
  · split at v <;> rename_i K
    · exact ⟨H.1,H.2,S.subset _ hq _ hi K,K⟩
    · simp at v
  · simp at v

theorem once (hp : p<h) (hq : q<h) (k : Nat) (hk : k ≤ n) :
    total k (overlap S p q) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [step]
    by_cases v : 0 < overlap S p q k
    · obtain ⟨_,uk,vk,_⟩ := meet S hp hq (by omega : k<n) v
      have z : total k (overlap S p q) ≤ total k (fun _ => 0) := by
        apply mono
        intro i hi
        apply Classical.byContradiction; intro g
        obtain ⟨hi',ui,vi,bi⟩ := meet S hp hq (by omega : i<n) (by omega)
        have e := S.same p hp q hq i k hi (by omega) ui uk vi vk bi
        have := S.earliest p hp i (by omega) e
        omega
      rw [all_zero] at z
      have e : overlap S p q k ≤ 1 := by
        unfold overlap mark pre bill
        repeat' split
        all_goals decide
      omega
    · have := ih (by omega)
      omega

theorem noHit (hp : p<h) (hq : q<h) (order : S.first p ≤ S.first q) :
    total n (overlap S p q) = 0 := by
  rw [← all_zero n]
  apply Twin.congr
  intro i hi
  apply Classical.byContradiction; intro e
  obtain ⟨l,_,_,g⟩ := meet S hp hq hi (by omega)
  have := S.earliest _ hq _ hi g
  omega

theorem transpose (P : Row) (k : Nat) (f : Row) :
    total n (fun i => f i * total k (fun j => mark S (P j) i)) =
    total k (fun j => total n (fun i => f i * mark S (P j) i)) := by
  simp only [←Nested.scale]
  exact flip n k (fun i j => f i * mark S (P j) i)

theorem credits {k d : Nat} :
    total k (fun j => if d ≤ j then 1 else 0) = k-d := by
  induction k with
  | zero => simp
  | succ k ih => rw [step,ih]; split <;> omega

def Fits (x : Row) := ∀ q, q<h →
  S.cost q + total n (fun i => bill S q i * x i) ≤ m

theorem layers : ∃ x, Fits S x ∧ tri (m-t) ≤ total n (fun i => a i * x i) := by
  let good (j p : Nat) := p<h ∧ t+j+1 ≤ S.cost p ∧
    ∀ q, q<h → t+j+1 ≤ S.cost q → S.first p ≤ S.first q
  have ex (j : Nat) : ∃ p, j<m-t → good j p := by
    by_cases d : j<m-t
    · obtain ⟨p,r⟩ := high S (L:=t+j+1) (by omega)
      exact ⟨p, fun _ => r⟩
    · exact ⟨0, fun h => (d h).elim⟩
  let P (j : Nat) := Classical.choose (ex j)
  have chosen (j : Nat) (hj : j<m-t) : good j (P j) :=
    Classical.choose_spec (ex j) hj
  let x (i : Nat) := total (m-t) (fun j => mark S (P j) i)
  refine ⟨x, ?_, ?_⟩
  · intro q hq
    unfold x
    rw [transpose S P _ (bill S q)]
    have lim : total (m-t) (fun j => total n (fun i => bill S q i * mark S (P j) i)) ≤
        total (m-t) (fun j => if S.cost q - t ≤ j then 1 else 0) := by
      apply mono
      intro j hj
      obtain ⟨hp,_,order⟩ := chosen j hj
      simp only [Nat.mul_comm (bill S q _)]
      split
      · exact once S hp hq _ (Nat.le_refl _)
      · exact Nat.le_of_eq (noHit S hp hq (order q hq (by omega)))
    rw [credits] at lim
    have := S.bound q hq
    omega
  · unfold x
    rw [transpose]
    apply mono
    intro j hj
    obtain ⟨hp,large,_⟩ := chosen j hj
    have r := S.tail (P j) hp
    unfold mark
    omega

def area (a b c : Nat) := total a (fun j => min b (c-j))

theorem addCol (b c x : Nat) (small : n ≤ c) :
    area n (b+x) (c+x) = area n b c + n*x := by
  induction n with
  | zero => simp [area]
  | succ n ih =>
    specialize ih (by omega)
    unfold area at *
    rw [step,step,ih,Nat.succ_mul]
    omega

/-- The input 'capacity' is the triangular bound for the expanded
    rectangles. The expansion itself is chosen by the theorem. -/
theorem band (b c : Row) (small : ∀ i, i<n → a i ≤ c i)
    (capacity : ∀ x, Fits S x →
      total n (fun i => area (a i) (b i+x i) (c i+x i)) ≤ tri m) :
    total n (fun i => area (a i) (b i) (c i)) + tri (m-t) ≤ tri m := by
  obtain ⟨x,hx,profit⟩ := layers S
  have g := capacity x hx
  have v : total n (fun i => area (a i) (b i+x i) (c i+x i)) =
      total n (fun i => area (a i) (b i) (c i) + a i*x i) :=
    Twin.congr fun i hi => addCol _ _ _ (small i hi)
  rw [v,splitSum] at g
  omega

end Pressure
