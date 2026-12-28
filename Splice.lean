import Std
/- Long chains, ordered splices, and maximal endpoint intervals. Lean 4.24, Std. -/


namespace PrefixETV

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

def box : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 0
  | d+1, h+1 => box d (h+1) + box (d+1) h

theorem choose_small (n k : Nat) (lt : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose, ih k (by omega), ih (k+1) (by omega)]

theorem box_val (d h : Nat) (pos : 1 ≤ d+h) :
    box d h = choose (d+h-1) d := by
  induction d generalizing h with
  | zero => rw [box, choose]
  | succ d ih =>
    induction h with
    | zero => rw [box, choose_small (lt := by omega)]
    | succ h inner =>
      rw [box, ih (h+1) (by omega), inner (by omega),
        show d+1+(h+1)-1 = d+h+1 by omega,
        show d+(h+1)-1 = d+h by omega,
        show d+1+h-1 = d+h by omega]
      rfl

abbrev Row := Nat → Nat

def Good (d h : Nat) (f : Row) :=
  (∀ i, 1 ≤ i → i ≤ d → 1 ≤ f i ∧ f i ≤ h) ∧
  ∀ i j, 1 ≤ i → i ≤ j → j ≤ d → f i ≤ f j

def Diff (d : Nat) (f g : Row) :=
  ∃ i, 1 ≤ i ∧ i ≤ d ∧ f i ≠ g i

theorem cut_len {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun a => !(p a)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases q : p x <;> simp only [List.filter_cons, q, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

theorem count_grid (d h : Nat) (L : List Row)
    (ok : ∀ v ∈ L, Good d h v) (nd : L.Pairwise (Diff d)) :
    L.length ≤ box d h := by
  induction d generalizing h L with
  | zero =>
    rw [box]
    cases L with
    | nil => decide
    | cons f L =>
      cases L with
      | nil => simp
      | cons g L =>
        obtain ⟨i,h₁,h₂,_⟩ := (List.pairwise_cons.mp nd).1 g (by simp)
        omega
  | succ d ih =>
    induction h generalizing L with
    | zero =>
      cases L with
      | nil => exact Nat.zero_le _
      | cons f L =>
        have u := (ok f (by simp)).1 1 (by decide) (by omega)
        omega
    | succ h inner =>
      let P := fun f : Row => decide (f 1 = 1)
      let A := L.filter P
      let B := L.filter fun a => !(P a)
      have ah : ∀ f ∈ A, f 1 = 1 := by
        intro f hf
        exact of_decide_eq_true (List.mem_filter.mp hf).2
      have bh : ∀ f ∈ B, 2 ≤ f 1 := by
        intro f hf
        obtain ⟨mem,test⟩ := List.mem_filter.mp hf
        have gt := (ok f mem).1 1 (by decide) (by omega)
        simp [P] at test
        omega
      let shift := fun (f : Row) (i : Nat) => f (i+1)
      let down := fun (f : Row) (i : Nat) => f i - 1
      have aa : (A.map shift).length ≤ box d (h+1) := by
        apply ih
        · intro u hu
          obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
          have ov := ok v (List.mem_filter.mp hv).1
          exact ⟨fun i _ hi => ov.1 (i+1) (by omega) (by omega),
            fun i j _ ij jd => ov.2 (i+1) (j+1) (by omega) (by omega) (by omega)⟩
        · apply List.pairwise_map.mpr
          apply List.Pairwise.imp_of_mem _ (nd.filter P)
          intro f g hf hg pair
          obtain ⟨i,hi,id',diff⟩ := pair
          have ne : i ≠ 1 := by
            intro eq
            subst i
            exact diff ((ah f hf).trans (ah g hg).symm)
          exact ⟨i-1, by omega, by omega, by simpa [shift, Nat.sub_add_cancel hi] using diff⟩
      have bb : (B.map down).length ≤ box (d+1) h := by
        apply inner
        · intro u hu
          obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
          have ov := ok v (List.mem_filter.mp hv).1
          constructor
          · intro i hi id'
            have h1 := bh v hv
            have h2 := ov.1 i hi id'
            have h3 := ov.2 1 i (by decide) hi id'
            unfold down
            omega
          · intro i j hi ij jd
            exact Nat.sub_le_sub_right (ov.2 i j hi ij jd) 1
        · apply List.pairwise_map.mpr
          apply List.Pairwise.imp_of_mem _ (nd.filter fun a => !(P a))
          intro f g hf hg pair
          obtain ⟨i,hi,id',diff⟩ := pair
          have h1 := (ok f (List.mem_filter.mp hf).1).1 i hi id'
          have h2 := (ok g (List.mem_filter.mp hg).1).1 i hi id'
          exact ⟨i,hi,id',by unfold down; omega⟩
      rw [List.length_map] at aa bb
      rw [box, ← cut_len P L]
      exact Nat.add_le_add aa bb

theorem cover (d h : Nat) (L : List Row)
    (ok : ∀ v ∈ L, Good d h v) (nd : L.Pairwise (Diff d))
    (full : L.length = box d h) (f : Row) (hf : Good d h f) :
    ∃ v ∈ L, ∀ i, 1 ≤ i → i ≤ d → v i = f i := by
  apply Classical.byContradiction
  intro hbad
  have diff : ∀ v ∈ L, Diff d f v := by
    intro v hv
    apply Classical.byContradiction
    intro no
    exact hbad ⟨v,hv,fun i hi hd => Classical.byContradiction fun ne =>
      no ⟨i,hi,hd,Ne.symm ne⟩⟩
  have le := count_grid d h (f::L) (by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hf
    · exact ok _ hv) (List.pairwise_cons.mpr ⟨diff,nd⟩)
  simp [full] at le
  omega

end PrefixETV


namespace CupBridge

/-- Vertex names are the indices 0,...,N-1 in the original order.  Colors
are 1,...,d.  Step j gives the ranks of the vertices after j swaps of
sets of pairs, with every pair swapping at its own color. -/
structure Sweep (N d : Nat) where
  color : Nat → Nat → Nat
  pos : Nat → Nat → Nat
  range : ∀ {x y}, x < y → y < N → 1 ≤ color x y ∧ color x y ≤ d
  forward : ∀ {x y j}, x < y → y < N → j < color x y → pos j x < pos j y
  reverse : ∀ {x y j}, x < y → y < N → color x y ≤ j → j ≤ d → pos j y < pos j x

variable {N n d : Nat} {S : Sweep N d} {x y : Nat → Nat}

def col (S : Sweep N d) (x : Nat → Nat) (r : Nat) := S.color (x r) (x (r+1))

/-- A chain on n+1 vertices with nondecreasing colors. -/
structure Chain (S : Sweep N d) (n : Nat) (x : Nat → Nat) : Prop where
  mem : ∀ r, r ≤ n → x r < N
  inc : ∀ r, r < n → x r < x (r+1)
  rise : ∀ r, r+1 < n → col S x r ≤ col S x (r+1)

/-- A rank bound: traversing an edge strictly increases the rank of its
own color, and the rank at a vertex is nondecreasing in the color. -/
structure Labels (S : Sweep N d) (n : Nat) where
  val : Nat → Nat → Nat
  bound : ∀ {a i}, a < N → 1 ≤ i → i ≤ d → val a i ≤ n
  mono : ∀ {a i j}, a < N → 1 ≤ i → i ≤ j → j ≤ d → val a i ≤ val a j
  advance : ∀ {a b}, a < b → b < N → val a (S.color a b) < val b (S.color a b)

variable {i r j a b : Nat}

theorem Chain.limits (X : Chain S n x) (h : r<n) : 1 ≤ col S x r ∧ col S x r ≤ d :=
  S.range (X.inc r h) (X.mem _ h)

theorem Chain.before (X : Chain S n x) (h : r<n) (hst : j < col S x r) :
    S.pos j (x r) < S.pos j (x (r+1)) :=
  S.forward (X.inc r h) (X.mem _ h) hst

theorem Chain.after (X : Chain S n x) (h : r<n) (hst : col S x r ≤ j) (jd : j ≤ d) :
    S.pos j (x (r+1)) < S.pos j (x r) :=
  S.reverse (X.inc r h) (X.mem _ h) hst jd

theorem Labels.left (T : Labels S n) (X : Chain S n x) (h : r<n) :
    r ≤ T.val (x r) (col S x r) := by
  induction r with
  | zero => omega
  | succ r ih =>
    obtain ⟨l,_⟩ := X.limits (by omega : r<n)
    have hl := ih (by omega)
    have ha : T.val (x r) (col S x r) < T.val (x (r+1)) (col S x r) :=
      T.advance (X.inc r (by omega)) (X.mem _ (by omega))
    have hm := T.mono (X.mem (r+1) (by omega)) l (X.rise r h) (X.limits h).2
    omega

theorem Labels.right (T : Labels S n) (X : Chain S n x) {r : Nat} (h : r<n) :
    T.val (x (r+1)) (col S x r) ≤ r+1 := by
  by_cases e : r+1=n
  · exact Nat.le_trans (T.bound (X.mem (r+1) h) (X.limits h).1 (X.limits h).2) (by omega)
  have h' : r+1<n := by omega
  have hb := right T X h'
  have ha : T.val (x (r+1)) (col S x (r+1)) < T.val (x (r+1+1)) (col S x (r+1)) :=
    T.advance (X.inc _ h') (X.mem _ h')
  have hm := T.mono (X.mem (r+1) h) (X.limits h).1 (X.rise _ h') (X.limits h').2
  omega
termination_by n-r

end CupBridge


namespace CupBridge

variable {N n d : Nat} {S : Sweep N d} {x y : Nat → Nat} {i r j a b : Nat}

theorem Sweep.flip (ha : a < N) (hb : b < N) (lt : i ≤ j) (top : j ≤ d)
    (ini : S.pos i a < S.pos i b) (fin : S.pos j b < S.pos j a) :
    a < b ∧ i < S.color a b ∧ S.color a b ≤ j := by
  by_cases ab : a < b
  · refine ⟨ab,?_,?_⟩
    · apply Classical.byContradiction; intro hx
      have := S.reverse ab hb (by omega : S.color a b ≤ i) (by omega)
      omega
    · apply Classical.byContradiction; intro hx
      have := S.forward ab hb (by omega : j < S.color a b)
      omega
  have ba : b < a := by
    apply Classical.byContradiction; intro hg
    have : a=b := by omega
    subst a; omega
  by_cases h : i < S.color b a
  · have := S.forward ba ha h
    omega
  have := S.reverse ba ha (by omega : S.color b a ≤ j) top
  omega

def Join (S : Sweep N d) (n : Nat) (x y : Nat → Nat) (r : Nat) : Prop :=
  r<n ∧ x r < y (r+1) ∧
  (∀ p, p+1=r → col S x p ≤ S.color (x r) (y (r+1))) ∧
  (r+1<n → S.color (x r) (y (r+1)) ≤ col S y (r+1))

/-- A prefix of x ends at r, the suffix of y starts at r+1. -/
def cut (x y : Nat → Nat) (r : Nat) (u : Nat) := if u ≤ r then x u else y u

theorem Join.chain (X : Chain S n x) (Y : Chain S n y) (h : Join S n x y r) :
    Chain S n (cut x y r) := by
  obtain ⟨lt,ab,lo,hi⟩ := h
  constructor
  · intro k hk
    unfold cut
    split
    · exact X.mem k hk
    · exact Y.mem k hk
  · intro k hk
    by_cases ka : k < r
    · simpa [cut, Nat.le_of_lt ka, show k+1 ≤ r by omega] using X.inc k hk
    by_cases kb : k = r
    · subst k;simpa [cut,show ¬r+1≤r by omega] using ab
    simpa [cut, show ¬k ≤ r by omega, show ¬k+1 ≤ r by omega] using Y.inc k hk
  · intro k hk
    by_cases ka : k+1 < r
    · simpa [col,cut,show k ≤ r by omega,show k+1 ≤ r by omega,show k+1+1 ≤ r by omega]
        using X.rise k hk
    by_cases kb : k+1=r
    · subst r;simpa [cut,col,show ¬k+1≤k by omega] using lo k rfl
    by_cases kc : k=r
    · subst r;simpa [cut,col,show ¬k+1≤k by omega,show ¬k+1+1≤k by omega] using hi hk
    simpa [col,cut,show ¬k ≤ r by omega,show ¬k+1 ≤ r by omega,show ¬k+1+1 ≤ r by omega]
      using Y.rise k hk

def Fit (S : Sweep N d) (n : Nat) (x y : Nat → Nat) : Prop :=
  ∀ r, r+1<n → col S x r ≤ col S y (r+1)

def Ahead (S : Sweep N d) (n : Nat) (x y : Nat → Nat) (r : Nat) : Prop :=
  ∃ j, j ≤ d ∧ (∀ p, p+1=r → j+1 ≥ col S x p) ∧ (r<n → j ≤ col S x r) ∧
  (r+1<n → j ≤ col S y (r+1)) ∧ S.pos j (x r) < S.pos j (y (r+1))

theorem Ahead.final (X : Chain S n x) (Y : Chain S n y) (h : Ahead S n x y r) (lt : r<n)
    (bad : ¬Join S n x y r) (hi : i ≤ d) (step : r+1<n → i = col S y (r+1))
    (last : r+1=n → i=d) : S.pos i (x r) < S.pos i (y (r+1)) := by
  obtain ⟨j,jd,lo,_,jhi,ini⟩ := h
  have ji : j≤i := by
    by_cases eq : r+1=n
    · rw [last eq]; exact jd
    rw [step (by omega)]
    exact jhi (by omega)
  apply Classical.byContradiction; intro out
  have ab : x r ≠ y (r+1) := by intro e; rw [e] at ini;omega
  have orient : S.pos i (y (r+1)) < S.pos i (x r) := by
    by_cases c : y (r+1) < x r
    · by_cases h : i < S.color (y (r+1)) (x r)
      · exact S.forward c (X.mem _ (by omega)) h
      have := S.reverse c (X.mem _ (by omega)) (by omega : S.color (y (r+1)) (x r) ≤ i) hi
      omega
    have c' : x r < y (r+1) := by omega
    by_cases h : i < S.color (x r) (y (r+1))
    · have := S.forward c' (Y.mem _ lt) h
      omega
    exact S.reverse c' (Y.mem _ lt) (by omega) hi
  obtain ⟨ab',l,u⟩ := Sweep.flip (X.mem _ (by omega)) (Y.mem _ lt) ji hi ini orient
  apply bad
  exact ⟨lt,ab', fun p e => Nat.le_trans (lo p e) l,
    fun b => by rw [← step b];exact u⟩

end CupBridge


namespace CupBridge

variable {N n d : Nat} {S : Sweep N d} {x y : Nat → Nat} {i r j a b : Nat}

theorem Sweep.middle (ha : a<N) (hb : b<N) (lt : i ≤ r) (rt : r ≤ j) (top : j ≤ d)
    (ini : S.pos i a < S.pos i b) (fin : S.pos j a < S.pos j b) :
    S.pos r a < S.pos r b := by
  by_cases ab : a < b
  · apply S.forward ab hb
    by_cases js : j < S.color a b
    · omega
    have := S.reverse ab hb (by omega : S.color a b ≤ j) top
    omega
  have ba : b < a := by
    by_cases e : a=b
    · subst b;omega
    omega
  by_cases c : i < S.color b a
  · have := S.forward ba ha c;omega
  exact S.reverse ba ha (by omega) (by omega)

theorem same (T : Labels S n) (X : Chain S n x) (Y : Chain S n y)
    (h : r+1<n) (hx : col S x r=i) (hy : col S y (r+1)=i)
    (ord : S.pos i (x (r+1)) < S.pos i (y (r+1))) :
    S.pos (i-1) (x (r+1)) < S.pos (i-1) (y (r+1)) := by
  have h1 : r<n := by omega
  have l := X.limits h1
  have nx := X.mem (r+1) h1
  have ny := Y.mem (r+1) h1
  by_cases a : x (r+1) < y (r+1)
  · by_cases c : i < S.color (x (r+1)) (y (r+1))
    · exact S.forward a ny (Nat.lt_of_le_of_lt (Nat.sub_le ..) c)
    have := S.reverse a ny (by omega : S.color (x (r+1)) (y (r+1)) ≤ i) (by omega)
    omega
  have b : y (r+1) < x (r+1) := by
    by_cases e : x (r+1)=y (r+1)
    · rw [e] at ord;omega
    omega
  by_cases c : i < S.color (y (r+1)) (x (r+1))
  · have := S.forward b nx c;omega
  by_cases eq : S.color (y (r+1)) (x (r+1))=i
  · have hi := T.left Y h
    have lo := T.right X h1
    have step := T.advance b nx
    rw [hy] at hi
    rw [hx] at lo
    rw [eq] at step
    omega
  exact S.reverse b nx (by omega) (by omega)

theorem Ahead.next (T : Labels S n) (X : Chain S n x) (Y : Chain S n y)
    (fit : Fit S n x y) (h : Ahead S n x y r) (hr : r+1<n)
    (bad : ¬Join S n x y r) : Ahead S n x y (r+1) := by
  have lt : r<n := by omega
  obtain ⟨lo,hi⟩ := X.limits lt
  have tail := h.final X Y lt bad (Y.limits hr).2 (fun _ => rfl) (fun z => by omega)
  have f := fit r hr
  have q := Sweep.middle (X.mem r (by omega)) (Y.mem (r+1) lt)
    (h.choose_spec.2.2.1 lt) f (Y.limits hr).2 h.choose_spec.2.2.2.2 tail
  have a := Nat.lt_trans (X.after lt (Nat.le_refl _) hi) q
  have b : ∃ j, col S x r ≤ j+1 ∧ j ≤ col S x r ∧ j < col S y (r+1) ∧
      S.pos j (x (r+1)) < S.pos j (y (r+1)) := by
    by_cases eq : col S x r=col S y (r+1)
    · exact ⟨col S x r-1,by omega,by omega,by omega,same T X Y hr rfl eq.symm a⟩
    exact ⟨col S x r,by omega,by omega,by omega,a⟩
  obtain ⟨j,jlo,jhi,jy,out⟩ := b
  exact ⟨j,by omega,fun p e => by rw [Nat.succ.inj e];exact jlo,
    fun _ => Nat.le_trans jhi (X.rise _ hr),
    fun hk => Nat.le_trans (Nat.le_of_lt jy) (Y.rise _ hk),Nat.lt_trans out (Y.before hr jy)⟩

theorem bridge (T : Labels S n) (X : Chain S n x) (Y : Chain S n y)
    (pos : 0<n) (init : x 0 ≤ y 0) (last : x n ≤ y n) (fit : Fit S n x y) :
    ∃ r, Join S n x y r := by
  apply Classical.byContradiction
  intro bad
  have all : ∀ r, r<n → Ahead S n x y r := by
    intro r hr
    induction r with
    | zero =>
      have x0 := Nat.lt_of_le_of_lt init (Y.inc 0 pos)
      exact ⟨0,Nat.zero_le _,fun p h => by omega,fun _ => Nat.zero_le _,fun _ => Nat.zero_le _,
        S.forward x0 (Y.mem 1 pos) (S.range x0 (Y.mem 1 pos)).1⟩
    | succ r ih =>
      exact (ih (by omega)).next T X Y fit hr (fun u => bad ⟨r,u⟩)
  have out := (all (n-1) (by omega)).final X Y (by omega)
    (fun u => bad ⟨_,u⟩) (Nat.le_refl d) (fun a => by omega) (fun _ => rfl)
  have h := X.inc (n-1) (by omega)
  rw [show n-1+1=n by omega] at out h
  have le := Nat.lt_of_lt_of_le h last
  have := S.reverse le (Y.mem n (Nat.le_refl _)) (S.range le (Y.mem n (Nat.le_refl _))).2
    (Nat.le_refl d)
  omega

theorem splice (T : Labels S n) (X : Chain S n x) (Y : Chain S n y)
    (pos : 0<n) (init : x 0 ≤ y 0) (last : x n ≤ y n) (fit : Fit S n x y) :
    ∃ r, r<n ∧ Chain S n (cut x y r) ∧ cut x y r 0 = x 0 ∧ cut x y r n = y n := by
  obtain ⟨r,h⟩ := bridge T X Y pos init last fit
  exact ⟨r,h.1,h.chain X Y,by simp [cut],by simp [cut,Nat.not_le.mpr h.1]⟩

end CupBridge

namespace CupBridge

variable {N n d : Nat} {S : Sweep N d} {x y : Nat → Nat} {i r j a b : Nat}

theorem Chain.take (X : Chain S (n+1) x) : Chain S n x :=
  ⟨fun r h => X.mem _ (by omega),fun r h => X.inc _ (by omega),fun r h => X.rise _ (by omega)⟩

theorem Chain.jump (X : Chain S n x) (a : r≤i) (b : i<n) : col S x r ≤ col S x i := by
  induction i with
  | zero => rw [show r=0 by omega];exact Nat.le_refl _
  | succ i ih =>
    by_cases q : r=i+1
    · rw [q];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega) (by omega)) (X.rise i b)

/-- Number of edges with color at most j, for a nondecreasing chain. -/
def phase (S : Sweep N d) (x : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => if col S x m ≤ j then m+1 else phase S x j m

theorem phase_le (S : Sweep N d) (x : Nat → Nat) (j n : Nat) : phase S x j n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [phase];split <;> omega

theorem Chain.entry (X : Chain S n x) (h : r<n) : r < phase S x i n ↔ col S x r ≤ i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [phase]
    split
    next hj => exact iff_of_true h (Nat.le_trans (X.jump (by omega) (by omega : n<n+1)) hj)
    next hj =>
      by_cases eq : r=n
      · subst r;exact iff_of_false (Nat.not_lt.mpr (phase_le S x i n)) hj
      exact ih X.take (by omega)

theorem phase_mono (S : Sweep N d) (x : Nat → Nat) (n : Nat) (ij : i≤j) :
    phase S x i n ≤ phase S x j n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [phase,phase]
    have := phase_le S x i n
    split <;> split <;> omega

theorem phase_fit (X : Chain S n x) (Y : Chain S n y) :
    Fit S n x y ↔ ∀ i, 1 ≤ i → i < d → phase S y i n ≤ phase S x i n + 1 := by
  constructor
  · intro fit i _ _
    by_cases h : phase S x i n + 1 < phase S y i n
    · have h' := Nat.lt_of_lt_of_le h (phase_le S y i n)
      have yl := (Y.entry h').mp h
      have xl := (X.entry (Nat.lt_trans (Nat.lt_succ_self _) h')).mpr
        (Nat.le_trans (fit _ h') yl)
      omega
    omega
  · intro comp k l
    have h := Y.limits l
    have hx := X.limits (by omega : k<n)
    by_cases eq : col S y (k+1) = d
    · omega
    have a := comp _ h.1 (by omega)
    have b := (Y.entry (i:=col S y (k+1)) l).mpr (Nat.le_refl _)
    apply (X.entry (by omega : k<n)).mp
    omega

def number (S : Sweep N d) (n : Nat) (x : Nat → Nat) (j : Nat) :=
  phase S x j n / 2 + 1

/-- A cross pair is ruled out even though the two endpoints move forward. -/
def Apart (S : Sweep N d) (n : Nat) (x y : Nat → Nat) : Prop :=
  x 0 ≤ y 0 ∧ x n ≤ y n ∧
    ¬∃ w, Chain S n w ∧ w 0 = x 0 ∧ w n = y n

theorem Apart.separate (T : Labels S n) (X : Chain S n x) (Y : Chain S n y)
    (pos : 0<n) (h : Apart S n x y) :
    ∃ i, 1 ≤ i ∧ i < d ∧ phase S x i n + 2 ≤ phase S y i n := by
  apply Classical.byContradiction
  intro a
  have fit := (phase_fit X Y).mpr (by
    intro i lo hi
    have q : ¬phase S x i n + 2 ≤ phase S y i n := fun b => a ⟨i,lo,hi,b⟩
    omega)
  obtain ⟨r,_,w,l,u⟩ := splice T X Y pos h.1 h.2.1 fit
  exact h.2.2 ⟨_,w,l,u⟩

open PrefixETV

theorem apart_bound (T : Labels S n) (pos : 0<n) (L : List (Nat → Nat))
    (good : ∀ x ∈ L, Chain S n x) (no : L.Pairwise (Apart S n)) :
    L.length ≤ choose (d-1 + n/2) (d-1) := by
  have h : (L.map (number S n)).length ≤ box (d-1) (n/2+1) := by
    apply count_grid
    · intro f hf
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hf
      constructor
      · intro i hi hd
        have := phase_le S x i n
        unfold number
        omega
      · intro i j hi ij jd
        have := phase_mono S x n ij
        unfold number
        omega
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ no
      intro x y hx hy a
      obtain ⟨i,l,u,e⟩ := a.separate T (good x hx) (good y hy) pos
      exact ⟨i,l,by omega,by unfold number;omega⟩
  rw [List.length_map,box_val (pos:=by omega),show d-1+(n/2+1)-1=d-1+n/2 by omega] at h
  exact h

#print axioms splice
#print axioms phase_fit
#print axioms apart_bound

end CupBridge

namespace CupBridge

variable {N n d : Nat} {S : Sweep N d} {x y : Nat → Nat} {i r j a b : Nat}

def Maximal (S : Sweep N d) (n : Nat) (x : Nat → Nat) : Prop :=
  Chain S n x ∧ ∀ w, Chain S n w → w 0 ≤ x 0 → x n ≤ w n →
    w 0 = x 0 ∧ w n = x n

theorem Maximal.apart (X : Maximal S n x) (Y : Maximal S n y) (lt : x 0 < y 0) :
    Apart S n x y := by
  have e : x n < y n := by
    by_cases h : x n < y n
    · exact h
    have := (Y.2 x X.1 (by omega) (by omega)).1
    omega
  refine ⟨by omega,by omega,?_⟩
  rintro ⟨w,ok,l,u⟩
  have := (X.2 w ok (by omega) (by omega)).2
  omega

open Classical
noncomputable section

def longest (f : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => if f (n+1) then n+1 else longest f n

theorem longest_top (f : Nat → Prop) (z : f 0) (n : Nat) :
    longest f n ≤ n ∧ f (longest f n) ∧ (∀ a, a ≤ n → f a → a ≤ longest f n) := by
  induction n with
  | zero =>
    rw [longest]
    exact ⟨Nat.le_refl _,z,fun a l _ => l⟩
  | succ n ih =>
    rw [longest]
    split
    next q => exact ⟨Nat.le_refl _,q,fun a l _ => l⟩
    next q =>
      refine ⟨Nat.le_succ_of_le ih.1,ih.2.1,?_⟩
      intro a l w
      by_cases h : a = n+1
      · exact False.elim (q (h ▸ w))
      exact ih.2.2 _ (by omega) w

def Ends (S : Sweep N d) (a j n : Nat) : Prop :=
  ∃ x, Chain S n x ∧ x n = a ∧ ∀ k, k+1=n → col S x k ≤ j

theorem Ends.zero (S : Sweep N d) (ha : a<N) (j : Nat) : Ends S a j 0 := by
  exact ⟨fun _ => a,⟨fun _ _ => ha,fun _ h => by omega,fun _ h => by omega⟩,rfl,
    fun _ h => by omega⟩

theorem Ends.follow (h : Ends S a (S.color a b) n) (ab : a<b) (hb : b<N) :
    Ends S b (S.color a b) (n+1) := by
  obtain ⟨x,X,ex,hi⟩ := h
  let y := fun t => if t ≤ n then x t else b
  have e : col S y n = S.color a b := by
    simp [col,y,ex,show ¬n+1 ≤ n by omega]
  refine ⟨y,?_,by simp [y,show ¬n+1≤n by omega],fun k hk => by rw [Nat.succ.inj hk,e];exact Nat.le_refl _⟩
  constructor
  · intro t _
    unfold y
    split
    next q => exact X.mem _ q
    · exact hb
  · intro t ht
    by_cases eq : t=n
    · subst t; simp [y,ex,ab,show ¬n+1 ≤ n by omega]
    simpa [y,show t≤n by omega,show t+1≤n by omega] using X.inc t (by omega)
  · intro t ht
    by_cases eq : t+1=n
    · rw [eq,e]
      simpa [y,col,show t≤n by omega,show t+1≤n by omega] using hi _ eq
    simpa [y,col,show t≤n by omega,show t+1≤n by omega,show t+1+1≤n by omega] using
      X.rise t (by omega)

def labelsOf (S : Sweep N d) (n : Nat) (absent : ∀ x, ¬Chain S (n+1) x) : Labels S n where
  val a i := longest (Ends S a i) n
  bound {a i} ha _ _ := (longest_top _ (Ends.zero S ha i) n).1
  mono {a i j} ha _ h _ := by
    obtain ⟨le,⟨x,X,e,last⟩,_⟩ := longest_top _ (Ends.zero S ha i) n
    exact (longest_top _ (Ends.zero S ha j) n).2.2 _ le
      ⟨x,X,e,fun k hk => Nat.le_trans (last k hk) h⟩
  advance {a b} ab hb := by
    obtain ⟨le,z,_⟩ := longest_top _ (Ends.zero S (Nat.lt_trans ab hb) (S.color a b)) n
    have step := z.follow ab hb
    have lt : longest (Ends S a (S.color a b)) n < n := by
      by_cases e : longest (Ends S a (S.color a b)) n = n
      · rw [e] at step
        obtain ⟨x,X,_⟩ := step
        exact False.elim (absent _ X)
      omega
    exact (longest_top _ (Ends.zero S hb (S.color a b)) n).2.2 _ lt step

theorem max_count (absent : ∀ w, ¬Chain S (n+1) w) (pos : 0<n)
    (L : List (Nat → Nat)) (good : ∀ x ∈ L, Maximal S n x)
    (sorted : L.Pairwise (fun x y => x 0 < y 0)) :
    L.length ≤ PrefixETV.choose (d-1 + n/2) (d-1) := by
  apply apart_bound (labelsOf S n absent) pos L (fun x hx => (good x hx).1)
  apply List.Pairwise.imp_of_mem _ sorted
  intro x y hx hy lt
  exact (good x hx).apart (good y hy) lt

end
end CupBridge


namespace CupBridge

variable {N d : Nat} {S : Sweep N d} {x y : Nat → Nat}

/-- For four-vertex chains just compare the middle colors. -/
theorem four_fit (X : Chain S 3 x) (Y : Chain S 3 y) (med : col S x 1 ≤ col S y 1) :
    Fit S 3 x y := by
  intro r h
  by_cases e : r=0
  · subst r;exact Nat.le_trans (X.rise 0 (by decide)) med
  have e' : r=1 := by omega
  subst r;exact Nat.le_trans med (Y.rise 1 (by decide))

theorem max_middle (absent : ∀ w, ¬Chain S 4 w) (X : Maximal S 3 x)
    (Y : Maximal S 3 y) (early : x 0 < y 0) :
    col S y 1 < col S x 1 := by
  have no := X.apart Y early
  by_cases h : col S x 1 ≤ col S y 1
  · obtain ⟨_,_,ok,l,u⟩ := splice (labelsOf S 3 absent) X.1 Y.1
      (by decide) no.1 no.2.1 (four_fit X.1 Y.1 h)
    exact False.elim (no.2.2 ⟨_,ok,l,u⟩)
  omega

theorem max_four (absent : ∀ w, ¬Chain S 4 w) (L : List (Nat → Nat))
    (good : ∀ x ∈ L, Maximal S 3 x) (sorted : L.Pairwise (fun x y => x 0 < y 0)) :
    L.length ≤ d := by
  have bound : ∀ h : Nat, ∀ A : List (Nat → Nat), (∀ x ∈ A, Maximal S 3 x) →
      A.Pairwise (fun x y => x 0 < y 0) → (∀ x ∈ A, col S x 1 ≤ h) → A.length ≤ h := by
    intro h A
    induction A generalizing h with
    | nil => simp
    | cons x A ih =>
      intro ok ps hi
      have q := List.pairwise_cons.mp ps
      have hx := ok x (List.mem_cons_self ..)
      have val := hi x (List.mem_cons_self ..)
      have lo := (hx.1.limits (r:=1) (by decide)).1
      have lim := ih (h-1) (fun y hy => ok y (List.mem_cons_of_mem x hy)) q.2 (by
        intro y hy
        have := max_middle absent hx (ok y (List.mem_cons_of_mem x hy)) (q.1 y hy)
        omega)
      rw [List.length_cons]
      omega
  exact bound d L good sorted (fun x hx => ((good x hx).1.limits (by decide : 1 < 3)).2)

#print axioms max_count
#print axioms max_middle
#print axioms max_four

end CupBridge

