import Std
/-!
# Weighted triangles for two interleaved lists
See 两列与公共尾段.md, Sections 3 to 5. This file uses only Lean 4.24 Std.
All array indices and lengths start at zero. Natural subtraction realizes
the convention that a row of nonpositive length contributes nothing.
-/
namespace Twin

abbrev Row := Nat → Nat
abbrev Weight := Nat → Row

def total (n : Nat) (f : Row) : Nat :=
  match n with
  | 0 => 0
  | k+1 => total k f + f k

variable {f g : Row} {a b d i j n p q r : Nat}

@[simp] theorem base : total 0 f = 0 := rfl
theorem step : total (n+1) f = total n f + f n := rfl

theorem mono (h : ∀ i, i<n → f i ≤ g i) : total n f ≤ total n g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step, step]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem congr (h : ∀ i, i<n → f i = g i) : total n f = total n g :=
  Nat.le_antisymm (mono fun i hi => Nat.le_of_eq (h i hi))
    (mono fun i hi => Nat.le_of_eq (h i hi).symm)

theorem splitSum (n : Nat) (f g : Row) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => simp
  | succ n ih => rw [step,ih,step,step]; omega

theorem all_zero (n : Nat) : total n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [step,ih]

theorem widen (h : p ≤ q) : total p f ≤ total q f := by
  induction q with
  | zero => simp [show p=0 by omega]
  | succ q ih =>
    by_cases e : p=q+1
    · exact Nat.le_of_eq (congrArg (fun t => total t f) e)
    have := ih (by omega)
    rw [step]
    omega

theorem indicator (f : Row) (a : Nat) (h : a ≤ n) :
    total n (fun i => if i < a then f i else 0) = total a f := by
  induction n with
  | zero => simp [show a=0 by omega]
  | succ n ih =>
    by_cases e : a=n+1
    · rw [e]
      apply congr
      intro i hi
      simp [hi]
    rw [step,ih (by omega),if_neg (by omega : ¬ n<a)]
    omega

def box (d n : Nat) (w : Weight) := total d (fun i => total n (w i))

theorem flip (d n : Nat) (w : Weight) :
    box d n w = box n d (fun j i => w i j) := by
  unfold box
  induction n with
  | zero => simp [all_zero]
  | succ n ih =>
    simp only [step]
    rw [splitSum,ih]

theorem boxPlus (w v : Weight) :
    box d n (fun i j => w i j + v i j) = box d n w + box d n v := by
  simp only [box,splitSum]

theorem boxMono {w v : Weight} (h : ∀ i, i<d → ∀ j, j<n → w i j ≤ v i j) :
    box d n w ≤ box d n v :=
  mono fun i hi => mono fun j hj => h i hi j hj

/-- Translating the last b positions to the right increases their weight.
Either interval may be truncated at zero. -/
theorem shift (mf : ∀ x y, x ≤ y → f x ≤ f y) (h : p ≤ q) :
    total p f + total (q-b) f ≤ total q f + total (p-b) f := by
  induction b with
  | zero => simp [Nat.add_comm]
  | succ b ih =>
    by_cases ep : p ≤ b
    · have e : p-b=p-(b+1) := by omega
      have v := widen (f:=f) (p:=q-(b+1)) (q:=q-b) (by omega)
      rw [e] at ih
      omega
    rw [show p-b=p-(b+1)+1 by omega,show q-b=q-(b+1)+1 by omega,step,step] at ih
    have := mf (p-(b+1)) (q-(b+1)) (by omega)
    omega



def painted (w : Weight) (x : Row) (i j : Nat) := if j < x i then w i j else 0

def ink (w : Weight) (x y : Row) (i j : Nat) :=
  painted w x i j + painted w y i j

def area (w : Weight) (d : Nat) (x : Row) := total d (fun i => total (x i) (w i))

def triangle (w : Weight) (d l : Nat) := area w d (fun i => l-i)

variable {w : Weight} {x y : Row} {l : Nat}

theorem ink_sum (hx : ∀ i, i<d → x i ≤ d) (hy : ∀ i, i<d → y i ≤ d) :
    box d d (ink w x y) = area w d x + area w d y := by
  unfold area
  rw [← splitSum]
  apply congr
  intro i hi
  unfold ink painted
  rw [splitSum, indicator _ _ (hx i hi),indicator _ _ (hy i hi)]

/-- The profit from two transpose cells. The hypotheses express that a
painted rectangle from one row cannot cross a painted rectangle from
the other list. -/
theorem pair_le (ord : i ≤ j) (wt : w j i ≤ w i j)
    (aa : x i ≤ i ∨ y i ≤ i)
    (ab : x i ≤ j ∨ y j ≤ i) (ba : x j ≤ i ∨ y i ≤ j) :
    ink w x y i j + ink w x y j i ≤ w i j + w j i := by
  unfold ink painted
  split <;> split <;> split <;> split <;> omega

theorem pair_cap (wt : ∀ i j, i≤j → w j i ≤ w i j)
    (hc : ∀ i, i<d → ∀ j, j<d → x i ≤ j ∨ y j ≤ i)
    (hx : ∀ i, i<d → x i ≤ l-i) (hy : ∀ i, i<d → y i ≤ l-i)
    (i : Nat) (hi : i<d) (j : Nat) (hj : j<d) :
    ink w x y i j + ink w x y j i ≤
      painted w (fun z => l-z) i j + painted w (fun z => l-z) j i := by
  by_cases e : i+j<l
  · unfold painted
    rw [if_pos (by omega : j<l-i),if_pos (by omega : i<l-j)]
    rcases Nat.le_total i j with o | o
    · exact pair_le o (wt _ _ o) (hc _ hi _ hi) (hc _ hi _ hj) (hc _ hj _ hi)
    · rw [Nat.add_comm, Nat.add_comm (w i j)]
      exact pair_le o (wt _ _ o) (hc _ hj _ hj) (hc _ hj _ hi) (hc _ hi _ hj)
  · have := hx i hi
    have := hx j hj
    have := hy i hi
    have := hy j hj
    unfold ink painted
    simp [show ¬ j < x i by omega,show ¬ j < y i by omega,
      show ¬ i < x j by omega,show ¬ i < y j by omega]

theorem painted_le (w : Weight) (d l : Nat) :
    box d d (painted w (fun z => l-z)) ≤ triangle w d l := by
  apply mono
  intro i _
  change total d (fun j => if j < l-i then w i j else 0) ≤ total (l-i) (w i)
  by_cases h : l-i≤d
  · rw [indicator _ _ h];exact Nat.le_refl _
  · exact Nat.le_trans (mono (g:=w i) (by intro q _;split <;> omega)) (widen (by omega))

theorem disjoint (wt : ∀ i j, i≤j → w j i ≤ w i j)
    (hc : ∀ i, i<d → ∀ j, j<d → x i ≤ j ∨ y j ≤ i)
    (hx : ∀ i, i<d → x i ≤ l-i) (hy : ∀ i, i<d → y i ≤ l-i)
    (dx : ∀ i, i<d → x i ≤ d) (dy : ∀ i, i<d → y i ≤ d) :
    area w d x + area w d y ≤ triangle w d l := by
  have g := boxMono (d:=d) (n:=d) (w:=fun i j => ink w x y i j + ink w x y j i)
    (v:=fun i j => painted w (fun z => l-z) i j + painted w (fun z => l-z) j i)
    (pair_cap wt hc hx hy)
  have ew := flip d d (ink w x y)
  have et := flip d d (painted w (fun z => l-z))
  rw [boxPlus (ink w x y) (fun i j => ink w x y j i),
    boxPlus (painted w (fun z => l-z)) (fun i j => painted w (fun z => l-z) j i),
    ← ew, ← et, ink_sum dx dy] at g
  have := painted_le w d l
  omega



theorem move (wt : ∀ i x y, x ≤ y → w i x ≤ w i y)
    (hx : ∀ i, i<d → x i ≤ l-i) (b : Nat) :
    area w d x + triangle w d (l-b) ≤
      triangle w d l + area w d (fun i => x i - b) := by
  unfold triangle area
  rw [← splitSum,← splitSum]
  apply mono
  intro i hi
  dsimp only
  rw [show l-b-i=l-i-b by omega]
  exact shift (wt i) (hx _ hi)

theorem super (wt : ∀ i x y, x ≤ y → w i x ≤ w i y) (l a b d : Nat) :
    triangle w d (l-a) + triangle w d (l-b) ≤
      triangle w d l + triangle w d (l-a-b) := by
  unfold triangle area
  rw [← splitSum,← splitSum]
  apply mono
  intro i _
  dsimp only
  rw [show l-b-i=l-i-b by omega, show l-a-b-i=l-a-i-b by omega]
  exact shift (wt i) (by omega)

/-- The two triangle inequalities, including the overlap term. -/
theorem grid (wt : ∀ i x y, x ≤ y → w i x ≤ w i y)
    (sym : ∀ i j, i≤j → w j i ≤ w i j)
    (hx : ∀ i, i<d → x i ≤ l-a-i) (hy : ∀ i, i<d → y i ≤ l-b-i)
    (dx : ∀ i, i<d → x i ≤ b+d) (dy : ∀ i, i<d → y i ≤ a+d)
    (hc : ∀ i, i<d → ∀ j, j<d → x i ≤ b+j ∨ y j ≤ a+i) :
    area w d x + area w d y + triangle w d (l-a-b) ≤
      triangle w d (l-a) + triangle w d (l-b) ∧
    area w d x + area w d y ≤ triangle w d l := by
  have p := move wt hx b
  have q := move wt hy a
  rw [show l-b-a=l-a-b by omega] at q
  have r := disjoint (d:=d) (x:=fun i => x i - b) (y:=fun i => y i - a)
    (l:=l-a-b) sym
    (by intro i hi j hj; dsimp only; have := hc i hi j hj; omega)
    (by intro i hi; dsimp only; have := hx i hi; omega)
    (by intro i hi; dsimp only; have := hy i hi; omega)
    (by intro i hi; dsimp only; have := dx i hi; omega)
    (by intro i hi; dsimp only; have := dy i hi; omega)
  have z := super wt l a b d
  omega

/-- u and v count earlier terms of the opposite list, including padding. -/
theorem interleave (wt : ∀ i x y, x ≤ y → w i x ≤ w i y)
    (sym : ∀ i j, i≤j → w j i ≤ w i j)
    (hx : ∀ i, i<d → x i ≤ l-a-i) (hy : ∀ i, i<d → y i ≤ l-b-i)
    (u v : Row) (dx : ∀ i, i<d → x i ≤ b+u i ∧ u i ≤ d)
    (dy : ∀ i, i<d → y i ≤ a+v i ∧ v i ≤ d)
    (ord : ∀ i, i<d → ∀ j, j<d → u i ≤ j ∨ v j ≤ i) :
    area w d x + area w d y ≤ triangle w d l := by
  apply (grid wt sym hx hy ?_ ?_ ?_).2
  · intro i hi;have := dx i hi;omega
  · intro i hi;have := dy i hi;omega
  · intro i hi j hj
    have := dx i hi
    have := dy j hj
    have := ord i hi j hj
    omega



/-- Binomial coefficients via Pascal recursion, with no external library. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | p+1, q+1 => choose p q + choose p (q+1)

variable {k e t : Nat}

theorem addChoice : choose (n+1) (k+1) = choose n k + choose n (k+1) := by
  rw [choose]

theorem choice_up (k : Nat) (hi : i ≤ j) : choose i k ≤ choose j k := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i=j+1
    · rw [h]; exact Nat.le_refl _
    have := ih (by omega)
    cases k with
    | zero => simp [choose]
    | succ k => rw [addChoice];omega

theorem tp (ij : i≤j) (tk : t≤k) :
    choose j t * choose i k ≤ choose i t * choose j k := by
  induction i generalizing j t k with
  | zero =>
    cases k with
    | zero => simp [choose,show t=0 by omega]
    | succ k => simp [choose]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      by_cases eq : t=k
      · rw [eq,Nat.mul_comm];exact Nat.le_refl _
      cases t with
      | zero => simpa [choose] using choice_up k ij
      | succ t =>
        cases k with
        | zero => omega
        | succ k =>
          have z : i≤j := by omega
          have p := ih (t:=t) (k:=k) z (by omega)
          have q := ih (t:=t+1) (k:=k) z (by omega)
          have r := ih (t:=t) (k:=k+1) z (by omega)
          have u := ih (t:=t+1) (k:=k+1) z (by omega)
          simp only [addChoice,Nat.add_mul,Nat.mul_add]
          omega

theorem skew (e : Nat) (ij : i≤j) (tk : t≤k) :
    choose (j+e) t * choose i k ≤ choose (i+e) t * choose j k := by
  induction e generalizing t with
  | zero => exact tp ij tk
  | succ e ih =>
    cases t with
    | zero => simpa [choose] using choice_up k ij
    | succ t =>
      have a := ih tk
      have b := ih (t:=t) (by omega)
      rw [← Nat.add_assoc,← Nat.add_assoc,addChoice,addChoice,Nat.add_mul,Nat.add_mul]
      omega

def tile (e k : Nat) (i j : Nat) := choose (i+e) k * choose j k

theorem tile_up (i x y : Nat) (xy : x≤y) : tile e k i x ≤ tile e k i y :=
  Nat.mul_le_mul_left _ (choice_up k xy)

theorem tile_skew (i j : Nat) (ij : i≤j) : tile e k j i ≤ tile e k i j :=
  skew e ij (Nat.le_refl k)

theorem tile_sum : total n (tile e k i) = choose (i+e) k * choose n (k+1) := by
  induction n with
  | zero => simp [choose]
  | succ n ih =>
    rw [step,ih,addChoice,Nat.mul_add]
    unfold tile
    omega

def count (e k d : Nat) (x : Row) := total d (fun i => choose (i+e) k * choose (x i) (k+1))

theorem area_eq : area (tile e k) d x = count e k d x := by
  apply congr
  intro i _
  exact tile_sum

/-- Inequality (6) after normalization and zero padding.
Here e = m-l, d = l-h, with the index k in Lean one lower than in the note. -/
theorem moments (hx : ∀ i, i<d → x i ≤ l-a-i) (hy : ∀ i, i<d → y i ≤ l-b-i)
    (u v : Row) (dx : ∀ i, i<d → x i ≤ b+u i ∧ u i ≤ d)
    (dy : ∀ i, i<d → y i ≤ a+v i ∧ v i ≤ d)
    (ord : ∀ i, i<d → ∀ j, j<d → u i ≤ j ∨ v j ≤ i) (e k : Nat) :
    count e k d x + count e k d y ≤ count e k d (fun i => l-i) := by
  have t := interleave (w:=tile e k) tile_up tile_skew hx hy u v dx dy ord
  exact (by simpa only [triangle,area_eq] using t)



/-- An independent check of the summed weight using Pascal's triangle. -/
def pas (i j : Nat) := choose (i+j) i

theorem pas_up (i : Nat) (h : a≤b) : pas i a ≤ pas i b :=
  choice_up _ (by omega)

theorem pas_zero (n : Nat) : pas n 0 = 1 := by
  have van : ∀ k r, r<k → choose r k = 0 := by
    intro k r
    induction r generalizing k with
    | zero =>
      intro hk
      cases k with
      | zero => omega
      | succ k => rw [choose]
    | succ r ih =>
      intro hk
      cases k with
      | zero => omega
      | succ k => rw [addChoice,ih _ (by omega),ih _ (by omega)]
  unfold pas
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_zero,addChoice,van (n+1) n (by omega),Nat.add_zero];exact ih

theorem pas_step :
    pas (i+1) (j+1) = pas i (j+1) + pas (i+1) j := by
  unfold pas
  rw [show i+1+(j+1)=i+(j+1)+1 by omega,addChoice,show i+1+j=i+(j+1) by omega]

theorem pas_sym (i j : Nat) : pas i j = pas j i := by
  induction i generalizing j with
  | zero => simp [pas_zero,show pas 0 j=1 by simp [pas,choose]]
  | succ i hi =>
    induction j with
    | zero => simp [pas_zero,show pas 0 (i+1)=1 by simp [pas,choose]]
    | succ j hj =>
      rw [pas_step,pas_step (i:=j),hi (j+1),hj]
      omega

theorem pas_offset (e : Nat) (ij : i≤j) : pas (j+e) i ≤ pas (i+e) j := by
  induction i generalizing j e with
  | zero =>
    rw [pas_zero]
    have p := pas_up (0+e) (a:=0) (b:=j) (by omega)
    rwa [pas_zero] at p
  | succ i hi =>
    cases j with
    | zero => omega
    | succ j =>
      induction e with
      | zero => simp [pas_sym (j+1) (i+1)]
      | succ e he =>
        rw [← Nat.add_assoc,← Nat.add_assoc,pas_step,pas_step]
        have p := hi (j:=j) (e:=e+2) (by omega)
        rw [show j+(e+2)=j+1+e+1 by omega, show i+(e+2)=i+1+e+1 by omega] at p
        omega

def cube (e : Nat) (i j : Nat) := pas (i+e) j
theorem cube_up (i x y : Nat) (xy : x≤y) : cube e i x ≤ cube e i y := pas_up _ xy

theorem cube_sum : total n (cube e i) = choose (i+e+n) (i+e+1) := by
  induction n with
  | zero =>
    have r := pas_zero (i+e+1)
    unfold pas at r
    rw [Nat.add_zero,addChoice] at r
    have t := pas_zero (i+e)
    unfold pas at t
    simp only [base,Nat.add_zero] at *
    omega
  | succ n ih =>
    rw [step,ih,← Nat.add_assoc,addChoice]
    unfold cube pas
    omega

def cost (e d : Nat) (x : Row) := total d (fun i => choose (i+e+x i) (i+e+1))

theorem area_cost : area (cube e) d x = cost e d x := by
  apply congr
  intro i _
  exact cube_sum



/-- A certificate supplied by two lists with zero padding. The two last
fields say that the blocks strictly between a chosen pair can contribute
one additional point apiece on the side of the later block. -/
structure Data (d l : Nat) (x y u v : Row) : Prop where
  xl : ∀ i, i<d → x i ≤ l-i
  yl : ∀ i, i<d → y i ≤ l-i
  ul : ∀ i, i<d → u i ≤ d
  vl : ∀ i, i<d → v i ≤ d
  order : ∀ i, i<d → ∀ j, j<d → u i ≤ j ∨ v j ≤ i
  xy : ∀ i, i<d → ∀ j, j<d → x i + y j + (j-u i) ≤ l
  yx : ∀ i, i<d → ∀ j, j<d → y i + x j + (j-v i) ≤ l

theorem minimum (f : Row) (h : 0 < d) : ∃ j, j<d ∧ ∀ i, i<d → f j ≤ f i := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases e : d=0
    · exact ⟨0,by omega,by intro i hi;rw [show i=0 by omega];exact Nat.le_refl _⟩
    obtain ⟨j,hj,lo⟩ := ih (by omega)
    by_cases a : f d ≤ f j
    · refine ⟨d,by omega,?_⟩
      intro i hi
      by_cases b : i=d
      · rw [b]; exact Nat.le_refl _
      exact Nat.le_trans a (lo _ (by omega))
    refine ⟨j,by omega,?_⟩
    intro i hi
    by_cases b : i=d
    · rw [b]; omega
    exact lo _ (by omega)

variable {u v : Row}

theorem one_side (xl : ∀ i, i<d → x i ≤ l-i)
    (cond : ∀ i, i<d → ∀ j, j<d → y i + x j + (j-v i) ≤ l) :
    ∃ a, (∀ i, i<d → x i ≤ l-a-i) ∧ ∀ i, i<d → y i ≤ a+v i := by
  by_cases p : 0<d
  · obtain ⟨j,hj,lo⟩ := minimum (fun i => l-i-x i) p
    refine ⟨l-j-x j,?_,?_⟩
    · intro i hi
      have z := lo i hi
      have := xl i hi
      omega
    · intro i hi
      have := cond i hi j hj
      omega
  exact ⟨0,by intro i hi; omega,by intro i hi; omega⟩

theorem bound (cert : Data d l x y u v)
    (wt : ∀ i x y, x ≤ y → w i x ≤ w i y)
    (sym : ∀ i j, i≤j → w j i ≤ w i j) :
    area w d x + area w d y ≤ triangle w d l := by
  obtain ⟨a,ax,ay⟩ := one_side cert.xl cert.yx
  obtain ⟨b,byy,bx⟩ := one_side cert.yl cert.xy
  exact interleave wt sym ax byy u v
    (fun i hi => ⟨bx _ hi,cert.ul _ hi⟩) (fun i hi => ⟨ay _ hi,cert.vl _ hi⟩) cert.order

theorem all_moments (cert : Data d l x y u v) (e k : Nat) :
    count e k d x + count e k d y ≤ count e k d (fun i => l-i) := by
  have p := bound (w:=tile e k) cert tile_up tile_skew
  simpa only [triangle,area_eq] using p

/-- The summed bound (5) with the right side in reverse order.
The ambient dimension m equals l+e. -/
theorem two_lists (dle : d ≤ l) (cert : Data d l x y u v) (e : Nat) :
    cost e d x + cost e d y ≤ total d (fun i => choose (l+e) (i+e+1)) := by
  have p := bound (w:=cube e) cert cube_up (fun _ _ h => pas_offset e h)
  unfold triangle at p
  rw [area_cost,area_cost,area_cost] at p
  apply Nat.le_trans p
  apply mono
  intro i hi
  dsimp only
  rw [show i+e+(l-i)=l+e by omega]
  exact Nat.le_refl _


end Twin
