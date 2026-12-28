import FlexibleDirections
/-!
# Directional supports and ordinary hitting sets

Lean 4.24.0, Std. See 最大多边形的支撑点比例.md.
The planar construction, covering alternatives, and extraction of the
records are described in the note. Here we check the integer estimates.
-/

/- Binomial coefficients -/

namespace Rotation.Support
open Axes
variable {n m r : Nat} {a b p q c d i j k l x y z u v w h f g : Int}

/-- A binomial coefficient, extended by zero across both ends. -/
def bin (n : Nat) (i : Int) := B n i - B n (i-1)

theorem nonneg : 0 ≤ bin n i := Int.sub_nonneg.mpr (B_mono (by omega))

theorem next : bin (n+1) i = bin n i + bin n (i-1) := by
  simp only [bin,B_step]
  omega

theorem flip (w : i+j=n) : bin n i = bin n j := by
  have := B_pair (m:=n) (p:=i) (q:=j-1) (by omega)
  have := B_pair (m:=n) (p:=i-1) (q:=j) (by omega)
  unfold bin
  omega

theorem inc (h : 2*i<n) : bin n i ≤ bin n (i+1) := by
  induction n generalizing i with
  | zero =>
    have : bin 0 i=0 := by
      rw [bin,B_empty (by omega),B_empty (by omega)];rfl
    rw [this];exact nonneg
  | succ n ih =>
    by_cases w : i+(i+1)=n+1
    · exact Int.le_of_eq (flip w)
    rw [next,next]
    exact Int.add_le_add (ih (by omega))
      (by simpa using ih (i:=i-1) (by omega))

theorem grow (e : i≤j) (g : 2*j≤n) : bin n i≤bin n j := by
  suffices ∀ t : Nat, j-i=t → bin n i ≤ bin n j from this (j-i).toNat (by omega)
  intro t
  induction t generalizing j with
  | zero =>
    intro h
    rw [show j=i by omega]
    exact Int.le_refl _
  | succ t ih =>
    intro h
    have w := ih (j:=j-1) (by omega) (by omega) (by omega)
    have u := inc (n:=n) (i:=j-1) (by omega)
    rw [show j-1+1=j by omega] at u
    exact Int.le_trans w u

theorem wide (e : i≤j) (g : i+j≤n) : bin n i≤bin n j := by
  by_cases h : 2*j≤n
  · exact grow e h
  rw [flip (i:=j) (j:=↑n-j) (by omega)]
  exact grow (by omega) (by omega)

theorem peak : bin n i≤bin n (↑n/2) := by
  by_cases h : 2*i≤n
  · exact grow (by omega) (by omega)
  rw [flip (i:=i) (j:=↑n-i) (by omega)]
  exact grow (by omega) (by omega)

end Rotation.Support


/- Costs on consecutive intervals -/

namespace Rotation.Support
open Axes
variable {n m r : Nat} {a b p q c d i j k l x y z u v w h f g : Int}

def mass (m : Nat) (b p : Int) := B m p - B m (b-1)

/-- A covered cap puts d = 1 on the left. A covered cup
    puts c = 1 on the right. -/
def cost (n : Nat) (b p d c : Int) := B n (p-1+c)-B n (b-1-d)

theorem balance (hd : 0≤d ∧ d≤1) (hc : 0≤c ∧ c≤1) :
    mass (n+1) b p = cost n b p d c + (B n (p-c)-B n (b-2+d)) := by
  unfold mass cost
  rw [B_step,B_step]
  rcases show d=0 ∨ d=1 by omega with rfl|rfl <;>
    rcases show c=0 ∨ c=1 by omega with rfl|rfl <;>
    simp only [Int.add_zero,Int.sub_zero,show b-1-1=b-2 by omega,
      show b-2+1=b-1 by omega,show p-1+1=p by omega] <;> omega

theorem deletion {P : Frame} (w : Flexible P) (v : P.dim≤n)
    (hd : 0≤d ∧ d≤1) (hc : 0≤c ∧ c≤1) (e : b-1+d+c≤p)
    (cup : P.l≤p-c) (cap : P.k≤(↑n+1)-b-d) :
    cost n b p d c ≤ mass (n+1) b p - P.size := by
  have h := w.fixed v cup cap (by omega)
  have := B_pair (m:=n) (p:=b-2+d) (q:=↑n+1-b-d) (by omega)
  rw [balance hd hc]
  omega

theorem cleared (hd : 0≤d ∧ d≤1) (hc : 0≤c ∧ c≤1) (e : b-1+d+c≤p) :
    cost n b p d c ≤ mass (n+1) b p := by
  have := B_mono (m:=n) (p:=b-2+d) (q:=p-c) (by omega)
  rw [balance hd hc]
  omega

theorem reflect (h : x+p=↑n+1) (g : y+b=↑n+1) :
    cost n x y c d = cost n b p d c := by
  have := B_pair (m:=n) (p:=x-1-c) (q:=p-1+c) (by omega)
  have := B_pair (m:=n) (p:=y-1+d) (q:=b-1-d) (by omega)
  unfold cost
  omega

theorem glue (v : c+d≥1) :
    cost n b q x y ≤ cost n b p x c + cost n (p+1) q d y := by
  have := B_mono (m:=n) (p:=p+1-1-d) (q:=p-1+c) (by omega)
  unfold cost
  omega

/-- From consecutive blocks with no uncovered boundary. The last
    parameters are the number of selected points and the extra charge. -/
inductive Chain (n : Nat) : Int → Int → Int → Int → Int → Int → Prop
| piece {b p d c z w} : cost n b p d c + w ≤ z → Chain n b p d c z w
| join {b p d c z w q i j x y} : Chain n b p d c z w → Chain n (p+1) q i j x y →
    c+i≥1 → Chain n b q d j (z+x) (w+y)

theorem Chain.bound (f : Chain n b p d c z w) : cost n b p d c + w ≤ z := by
  induction f with
  | piece h => exact h
  | @join b p d c z w q i j x y _ _ v h g =>
    have := glue (n:=n) (p:=p) (b:=b) (q:=q) (x:=d) (y:=j) v
    omega

theorem Chain.all (f : Chain n 0 (↑n+1) d c z w) (hd : 0≤d) (hc : 0≤c) :
    T n + w ≤ z := by
  have t := f.bound
  rw [cost,B_all (by omega),B_empty (by omega)] at t
  omega

end Rotation.Support


/- Bonus on a four-layer block -/

namespace Rotation.Support
open Axes
variable {n m r : Nat} {a b p q c d i j k l x y z u v w h f g : Int}

/-- The two switches for the outer cup and cap. -/
def flag (d : Int) (x : Int) := if d=0 then 0 else x

theorem expand (hd : 0≤d ∧ d≤1) (hc : 0≤c ∧ c≤1) :
    cost n (a-1) (a+2) d c =
      bin n (a-1)+bin n a + bin n (a+1)+
      flag d (bin n (a-2))+flag c (bin n (a+2)) := by
  unfold cost bin flag
  rcases show d=0 ∨ d=1 by omega with rfl|rfl <;>
    rcases show c=0 ∨ c=1 by omega with rfl|rfl <;>
    simp only [Int.add_zero,Int.sub_zero,show a-1-1=a-2 by omega,
      show a+2-1=a+1 by omega,show a+1-1=a by omega,show a+1+1=a+2 by omega,
      if_true,show (1:Int)≠0 by decide,if_false] <;> omega

/-- Counts from U, Z, D and the two optional restrictions on L and A. -/
theorem extra (hd : 0≤d ∧ d≤1) (hc : 0≤c ∧ c≤1) :
    bin (n+1) a + bin (n+2) (a+1) + bin n (a-2) +
    flag d (bin (n+1) (a-2)) + flag c (bin (n+1) (a+2)) =
    cost (n+1) (a-1) (a+2) d c + bin n a := by
  rw [expand hd hc,next (n:=n+1) (i:=a+1),
      show a+1-1=a by omega,next (n:=n) (i:=a-1),
      next (n:=n) (i:=a),show a-1-1=a-2 by omega]
  omega

theorem forced (hd : 0≤d ∧ d≤1) (hc : 0≤c ∧ c≤1)
    (hU : bin (n+1) a≤u) (hZ : bin (n+2) (a+1)≤z) (hD : bin n (a-2)≤x)
    (hL : flag d (bin (n+1) (a-2))≤l) (hA : flag c (bin (n+1) (a+2))≤y) :
    Chain (n+1) (a-1) (a+2) d c (l+x+u+z+y) (bin n a) := by
  apply Chain.piece
  have := extra (n:=n) (a:=a) hd hc
  omega

/-- Horizontal minima on a native block. -/
theorem minima :
    bin (n+2) (a+2) + bin (n+1) (a-1) + bin n (a-1) + bin n a =
    cost (n+1) (a-1) (a+2) 0 1 := by
  rw [expand (by omega) (by omega),next (n:=n+1) (i:=a+2),
    show a+2-1=a+1 by omega]
  simp only [flag,if_true,show (1:Int)≠0 by decide,if_false]
  have := next (n:=n) (i:=a)
  omega

/-- Both colors on one block fill their assigned intervals. -/
theorem split_colours :
    cost n b p 1 0 + cost n b p 0 1 = mass (n+1) b p := by
  rw [balance (d:=1) (c:=0) (by omega) (by omega)]
  simp [cost,show b-2+1=b-1 by omega]

end Rotation.Support


/- The central interval -/

namespace Rotation.Support
open Axes
variable {n m r : Nat} {a b p q c d i j k l x y z u v w h f g : Int}

/-- Number of modified six-point subsets in the middle interval.
    Here n = m - 4, so the row of the bonus terms is n + 2. -/
def center (n r : Nat) := mass n (4*↑r-2) (↑n-(4*↑r-2))

def gain (n r : Nat) := bin (n+2) (4*↑r+1)

theorem next2_eq :
    bin (n+2) (i-1)=bin n (i-1)+2*bin n (i-2)+bin n (i-3) := by
  rw [next,next,next,show i-1-1=i-2 by omega,show i-2-1=i-3 by omega]
  omega

theorem small_four (h : 2*i≤n) : bin (n+2) (i-1) ≤ 4*bin n i := by
  rw [next2_eq]
  have := grow (i:=i-1) (by omega) h
  have := grow (i:=i-2) (by omega) h
  have := grow (i:=i-3) (by omega) h
  omega

theorem big_four (h : 2*i+3≤n) : 4*bin n i ≤ mass n i (↑n-i) := by
  have g := B_mono (m:=n) (p:=i+3) (q:=↑n-i) (by omega)
  have := wide (n:=n) (i:=i) (j:=i+1) (by omega) (by omega)
  have := wide (n:=n) (i:=i) (j:=i+2) (by omega) (by omega)
  have := wide (n:=n) (i:=i) (j:=i+3) (by omega) (by omega)
  simp only [bin,mass,show i+3-1=i+2 by omega,
    show i+2-1=i+1 by omega,show i+1-1=i by omega] at *
  omega

theorem center_covers (w : 8*r≤n+1) {s : Nat} (g : s<r) :
    gain n s ≤ center n r := by
  have h : 2*(4*(r:Int)-2)+3≤n := by omega
  unfold gain center
  have step := grow (i:=4*↑s+1) (j:=4*↑r-2-1) (n:=n+2) (by omega) (by omega)
  have le := small_four (i:=4*↑r-2) (n:=n) (by omega)
  have ge := big_four h
  omega

theorem short_center (g : n=4 ∨ n=5 ∨ n=6) : gain n 0≤center n 1 := by
  rcases g with rfl|rfl|rfl <;> decide +kernel

/-- Predicted excess over half for the constructed family. -/
def fees (n : Nat) : Nat → Int
  | 0 => 0
  | r+1 => fees n r + gain n r

theorem center_nonneg (h : 8*r≤n+4) : 0≤center n r := by
  unfold center mass
  exact Int.sub_nonneg.mpr (B_mono (by omega))

theorem cover_missing (w : 8*r≤n+1) (h : fees n r≤z ∨
    ∃ s : Nat, s<r ∧ fees n r≤z+gain n s) : fees n r≤z+center n r := by
  rcases h with h|⟨s,u,g⟩
  · have := center_nonneg (n:=n) (r:=r) (by omega)
    omega
  · have := center_covers w u
    omega

end Rotation.Support


/- A finite estimate for one residue class -/

namespace Rotation.Support
open Axes
variable {n m r : Nat} {a b p q c d i j k l x y z u v w h f g : Int}

/-- Deviation of the partial sum from a quarter of its full blocks.
    Here n is any row index. -/
def subrow (n : Nat) (i : Int) :=
  bin n i + bin n (i+1) + bin n (i+2) + bin n (i+3)

theorem subrow_eq : B n (i+3) = B n (i-1) + subrow n i := by
  simp only [subrow,bin,show i+3-1=i+2 by omega,show i+2-1=i+1 by omega,
    show i+1-1=i by omega]
  omega

theorem quarter (e : 2*(i+3)≤n) :
    -3*(bin n (i+3)-bin n i) ≤ subrow n i-4*bin n (i+1) ∧
    subrow n i-4*bin n (i+1) ≤ 3*(bin n (i+3)-bin n i) := by
  have := grow (n:=n) (i:=i) (j:=i+1) (by omega) (by omega)
  have := grow (n:=n) (i:=i+1) (j:=i+2) (by omega) (by omega)
  have := grow (n:=n) (i:=i+2) (j:=i+3) (by omega) (by omega)
  unfold subrow
  omega

theorem first_quarter (e : 8*r≤n+4) :
    let b := bin (n+2) (4*↑r-1)
    let z := B (n+2) (4*↑r-1) - 4*fees n r
    (-3*b ≤ z ∧ z ≤ 3*b) := by
  induction r with
  | zero =>
    simp only [Int.natCast_zero,Int.mul_zero,show (0:Int)-1= -1 by decide,
      fees,B_empty (m:=n+2) (p:=-1) (by decide)]
    have := nonneg (n:=n+2) (i:=-1)
    omega
  | succ r ih =>
    have a := ih (by omega)
    have b := grow (n:=n+2) (i:=4*↑r-1) (j:=4*↑r) (by omega) (by omega)
    have c := quarter (n:=n+2) (i:=4*↑r) (by omega)
    have d := subrow_eq (n:=n+2) (i:=4*↑r)
    dsimp only [fees,gain] at *
    rw [show 4*↑(r+1:Nat)-(1:Int)=4*↑r+3 by omega]
    omega

theorem part_count (h : i≤j) :
    0≤B n j-B n i ∧ B n j-B n i ≤ (j-i)*bin n (↑n/2) := by
  suffices ∀ t : Nat, j-i=t →
      0≤B n j-B n i ∧ B n j-B n i≤(j-i)*bin n (↑n/2)
    from this (j-i).toNat (by omega)
  intro t
  induction t generalizing j with
  | zero =>
    intro u
    rw [show j=i by omega]
    simp
  | succ t ih =>
    intro u
    have l := ih (j:=j-1) (by omega) (by omega)
    have q := peak (n:=n) (i:=j)
    have e := nonneg (n:=n) (i:=j)
    unfold bin at q e l ⊢
    rw [show j-i=(j-1-i)+1 by omega,Int.add_mul,Int.one_mul]
    omega

theorem near (g : 8*r≤n+3) (h : n+3≤8*r+9) :
    let b := bin (n+2) (↑(n+2:Nat)/2)
    let z := T (n+2) - 8*fees n r
    (-6*b ≤ z ∧ z ≤ 15*b) := by
  have f := first_quarter (n:=n) (r:=r) (by omega)
  have q := peak (n:=n+2) (i:=4*↑r-1)
  have e := nonneg (n:=n+2) (i:=↑(n+2:Nat)/2)
  have p := part_count (n:=n+2) (i:=4*↑r-1) (j:=↑(n+2:Nat)-4*↑r) (by omega)
  have l := B_pair (m:=n+2) (p:=4*↑r-1) (q:=↑(n+2:Nat)-4*↑r) (by omega)
  have t := Int.mul_le_mul_of_nonneg_right
    (show ↑(n+2:Nat)-4*↑r-(4*↑r-1)≤(9:Int) by omega) e
  dsimp only at *
  omega

end Rotation.Support

/- The six-point pattern and the bounds -/

namespace Rotation.Support
open Axes
variable {n m r : Nat} {a b p q c d i j k l x y z u v w h f g : Int}

/-- A path visiting a copy of the small pattern must land at (2,2).
    The arguments n and i are the initial sum minus 4 and the first
    parameter minus 2. A path outside the rectangle cannot return. -/
inductive Stops : Nat → Int → Int → Prop
| leaf (i : Int) : Stops 0 i (if i=0 then 1 else 0)
| low {n i} : i<0 → Stops n i 0
| high {n i} : n<i → Stops n i 0
| pair {n i x y} : Stops n (i-1) x → Stops n i y → Stops (n+1) i (x+y)

theorem Stops.count (h : Stops n i z) : z=bin n i := by
  induction h with
  | leaf i =>
    unfold bin
    simp only [B]
    split <;> split <;> split <;> omega
  | low e =>
    rw [bin,B_empty e,B_empty (by omega)];omega
  | high e =>
    rw [bin,B_all (by omega),B_all (by omega)];omega
  | pair _ _ g k => rw [g,k,next];omega

/- The two projections on the six central points, using the order
    (5,4,2,3,1,0). These checks use exactly the integer base pattern. -/
namespace Six

def coord (i : Nat) : Int × Int :=
  match i with
  | 0 => (0,0)
  | 1 => (1,-5)
  | 2 => (2,-12)
  | 3 => (22,-11)
  | 4 => (23,-18)
  | _ => (24,-23)

def det (i j l : Nat) : Int :=
  ((coord j).1-(coord i).1)*((coord l).2-(coord i).2) -
  ((coord j).2-(coord i).2)*((coord l).1-(coord i).1)

def support (i : Fin 6) (cup : Bool) : Prop :=
  ∃ a b c : Fin 6, a<b ∧ b<c ∧
      (if cup then det a b c>0 else det a b c<0) ∧
      (i=a ∨ i=b ∨ i=c) ∧
      ∀ j : Fin 6, j=a ∨ j=b ∨ j=c →
        (if cup then (coord i).2≤(coord j).2 else (coord j).2≤(coord i).2)

instance dec (i : Fin 6) (f : Bool) : Decidable (support i f) := by
  unfold support
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem supports : ∀ i : Fin 6,
    (support i true ↔ 2≤i) ∧ (support i false ↔ i≤3) := by
  decide +kernel

end Six

/-- Total lower bound, allowing a loss at one exceptional pair. -/
theorem support_bound (i : 8*r≤n+1 ∨ (r=1 ∧ (n=4 ∨ n=5 ∨ n=6)))
    (s : Chain (n+3) 0 (↑(n+3:Nat)+1) d c y z)
    (hd : 0≤d) (hc : 0≤c)
    (e : fees n r≤z ∨ ∃ j : Nat, j<r ∧ fees n r+center n r≤z+gain n j) :
    T (n+3) + fees n r ≤ y := by
  have v := s.all hd hc
  rcases e with e|⟨j,u,g⟩
  · omega
  rcases i with h|⟨rfl,t⟩
  · have := center_covers h u;omega
  · have := short_center t;rw [show j=0 by omega] at g;omega

theorem overlap (u : T n+f≤x) (v : T n+f≤y) (w : x+y≤T (n+1)+z) :
    2*f≤z := by
  rw [T_step] at w;omega

/-- Finite error bound for the ratio 17/32. -/
theorem fraction (e : 8*r≤n+3) (q : n+3≤8*r+9) :
    let b := bin (n+2) (↑(n+2:Nat)/2)
    let z := 17*T (n+4)-32*(T (n+3)+fees n r)
    (-24*b≤z ∧ z≤60*b) := by
  have := near e q
  rw [T_step (m:=n+3),T_step (m:=n+2)]
  dsimp only at *
  omega

end Rotation.Support

