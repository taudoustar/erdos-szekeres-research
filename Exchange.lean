import Std
/- Two-way splicing of nondecreasing chains and simultaneous sorting.
Lean 4.24.0 with Std. See 同时交换两条长链.md. The preliminary definitions,
and a one-way variant, also appear in Splice.lean. -/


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
variable {N n d : Nat} {S : Sweep N d} {x y : Nat → Nat} {i r j a b c e u : Nat}

/-- Every label between the incoming and outgoing colors equals the position. -/
theorem hold_left (T : Labels S n) (X : Chain S n x) (h : r<n) :
    T.val (x r) (col S x r) = r ∧ T.val (x (r+1)) (col S x r) = r+1 := by
  have p := T.left X h
  have q := T.right X h
  have w := T.advance (X.inc r h) (X.mem (r+1) h)
  unfold col at *
  omega

theorem Sweep.noneq (na : a<N) (nb : b<N) (ne : a ≠ b) (l : i≤d) :
    S.pos i a ≠ S.pos i b := by
  intro bad
  rcases Nat.lt_or_gt_of_ne ne with h|h
  · by_cases c : i<S.color a b
    · have := S.forward h nb c;omega
    have := S.reverse h nb (Nat.le_of_not_lt c) l;omega
  by_cases c : i<S.color b a
  · have := S.forward h na c;omega
  have := S.reverse h na (Nat.le_of_not_lt c) l;omega

theorem keep (T : Labels S n) (na : a<N) (nb : b<N) (ij : i≤j) (h : j≤d)
    (side : S.pos i a < S.pos i b)
    (no : ∀ l,i<l → l≤j → T.val b l ≤ T.val a l) :
    S.pos j a < S.pos j b := by
  have ne : a≠b := by intro e;rw [e] at side;omega
  have := Sweep.noneq (S:=S) na nb ne h
  apply Nat.lt_of_not_le;intro q
  obtain ⟨p,s,t⟩ := Sweep.flip na nb ij h side (by omega)
  exact Nat.not_le.mpr (T.advance p nb) (no _ s t)

def twins (S : Sweep N d) (x y : Nat → Nat) (r : Nat) :=
  col S x r = col S y r ∧
  x r < y (r+1) ∧ S.color (x r) (y (r+1)) = col S x r ∧
  y r < x (r+1) ∧ S.color (y r) (x (r+1)) = col S x r

theorem turn_both (T : Labels S n) (X : Chain S n x) (Y : Chain S n y)
    (h : r<n) (e : col S x r=col S y r)
    (before : S.pos (col S x r-1) (x r) < S.pos (col S x r-1) (y r))
    (after : S.pos (col S x r) (x r) < S.pos (col S x r) (y r))
    (out : S.pos (col S x r) (y (r+1)) ≤ S.pos (col S x r) (x (r+1))) :
    twins S x y r := by
  have p := (X.limits h).1
  have u := (X.limits h).2
  have high := X.after h (Nat.le_refl _) u
  have low := Y.before h (by omega : col S x r-1 < col S y r)
  have out' : S.pos (col S x r-1) (y (r+1)) ≤ S.pos (col S x r-1) (x (r+1)) := by
    apply Nat.le_of_not_lt
    intro no
    have m := (hold_left T X h).2
    have f := (hold_left T Y h).2
    have v := keep T (X.mem (r+1) h) (Y.mem (r+1) h) (Nat.sub_le _ 1) u no (by
      intro l i j
      rw [show l=col S x r by omega,m,e,f];omega)
    omega
  obtain ⟨g,t,z⟩ := Sweep.flip (X.mem r (by omega)) (Y.mem (r+1) h) (Nat.sub_le _ 1) u
    (Nat.lt_trans before low) (Nat.lt_of_le_of_lt out high)
  obtain ⟨g',t',z'⟩ := Sweep.flip (Y.mem r (by omega)) (X.mem (r+1) h) (Nat.sub_le _ 1) u
    (Nat.lt_of_lt_of_le low out') (Nat.lt_trans high after)
  exact ⟨e,g,by omega,g',by omega⟩

end CupBridge

namespace CupBridge
variable {N n d : Nat} {S : Sweep N d} {x y : Nat → Nat} {i r j a b c e u : Nat}

def Dom (S : Sweep N d) (n : Nat) (x y : Nat → Nat) := ∀ r,r<n → col S x r ≤ col S y r

theorem dom_phase (X : Chain S n x) (Y : Chain S n y) :
    Dom S n x y ↔ ∀ i,1≤i → i<d → phase S y i n ≤ phase S x i n := by
  constructor
  · intro p i _ _
    apply Nat.le_of_not_lt
    intro l
    have k := Nat.lt_of_lt_of_le l (phase_le S y i n)
    have q := (X.entry k).mpr (Nat.le_trans (p _ k) ((Y.entry k).mp l))
    omega
  intro p r h
  have a := Y.limits h
  by_cases z : col S y r=d
  · have := X.limits h;omega
  exact (X.entry h).mp (Nat.lt_of_lt_of_le
    ((Y.entry h).mpr (Nat.le_refl _)) (p _ a.1 (by omega)))

def prev (S : Sweep N d) (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | r+1 => col S x r

theorem stage (T : Labels S n) (X : Chain S n x) (Y : Chain S n y)
    (h : r<n) (e : col S x r ≤ col S y r)
    (ini : S.pos (prev S x r) (x r) < S.pos (prev S x r) (y r))
    (bad : ¬twins S x y r) :
    S.pos (col S x r) (x (r+1)) < S.pos (col S x r) (y (r+1)) := by
  have Xn := X.mem r (Nat.le_of_lt h)
  have Yn := Y.mem r (Nat.le_of_lt h)
  have p := X.limits h
  have q := Y.limits h
  have lo : prev S x r ≤ col S x r := by
    cases r with
    | zero => exact Nat.zero_le _
    | succ r => exact X.rise r h
  have keepA : ∀ l,prev S x r < l → l≤col S x r → T.val (y r) l ≤ T.val (x r) l := by
    intro l low high
    have yl := T.mono Yn (by omega : 1≤l) (Nat.le_trans high e) q.2
    have eq := (hold_left T Y h).1
    apply Nat.le_trans (Nat.le_trans yl (Nat.le_of_eq eq))
    cases r with
    | zero => exact Nat.zero_le _
    | succ r =>
      have w := Nat.lt_of_succ_lt h
      exact Nat.le_trans (Nat.le_of_eq (hold_left T X w).2.symm)
        (T.mono Xn (X.limits w).1 (Nat.le_of_lt low) (Nat.le_trans high p.2))
  have after := keep T Xn Yn lo p.2 ini keepA
  by_cases t : col S x r = col S y r
  · have before : S.pos (col S x r-1) (x r) < S.pos (col S x r-1) (y r) := by
      by_cases eq : prev S x r = col S x r
      · apply Classical.byContradiction;intro ng
        have ne : y r ≠ x r := by intro k;rw [k] at ini;omega
        have ineq := Sweep.noneq (S:=S) Yn Xn ne (by omega : col S x r-1≤d)
        obtain ⟨ab,l,b⟩ := Sweep.flip Yn Xn (Nat.sub_le _ 1) p.2 (by omega) after
        have k : S.color (y r) (x r)=col S x r := by omega
        have w := T.advance ab Xn
        rw [k] at w
        have s := (hold_left T X h).1
        have s' := (hold_left T Y h).1
        rw [←t] at s'
        omega
      exact keep T Xn Yn (by omega) (by omega) ini (fun i a b=>keepA i a (by omega))
    exact Nat.lt_of_not_le (fun out => bad (turn_both T X Y h t before after out))
  exact Nat.lt_trans (X.after h (Nat.le_refl _) p.2) (Nat.lt_trans after
       (Y.before h (by omega : col S x r<col S y r)))

end CupBridge

namespace CupBridge
variable {N n d : Nat} {S : Sweep N d} {x y : Nat → Nat} {i r j a b c e u : Nat}

theorem twin_step (T : Labels S n) (X : Chain S n x) (Y : Chain S n y)
    (init : x 0 < y 0) (last : x n ≤ y n) (h : Dom S n x y) :
    ∃ r,r<n ∧ twins S x y r := by
  apply Classical.byContradiction;intro no
  have q : ∀ i,i≤n → S.pos (prev S x i) (x i) < S.pos (prev S x i) (y i) := by
    intro i le
    induction i with
    | zero => exact S.forward init (Y.mem _ le) (S.range init (Y.mem _ le)).1
    | succ i ih => exact stage T X Y le (h i le) (ih (by omega)) (fun e=>no ⟨i,le,e⟩)
  have w := q _ (Nat.le_refl _)
  have lt : x n < y n := by
    by_cases e : x n = y n
    · rw [e] at w;omega
    omega
  have Xn := X.mem n (Nat.le_refl _)
  have Yn := Y.mem n (Nat.le_refl _)
  have pos : prev S x n ≤ d := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact (X.limits (Nat.lt_succ_self _)).2
  have f := keep T Xn Yn pos (Nat.le_refl d) w (by
    intro l a b
    apply Nat.le_trans (T.bound Yn (by omega : 1≤l) b)
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      have u := Nat.lt_succ_self n
      exact Nat.le_trans (Nat.le_of_eq (hold_left T X u).2.symm)
         (T.mono Xn (X.limits u).1 (Nat.le_of_lt a) b))
  have z := S.reverse lt Yn (S.range lt Yn).2 (Nat.le_refl _)
  omega

theorem twins.swap (X : Chain S n x) (Y : Chain S n y)
    (p : r<n) (h : twins S x y r) :
    Chain S n (cut x y r) ∧ Chain S n (cut y x r) := by
  have ⟨a,b,c,g,k⟩ := h
  constructor
  · exact Join.chain X Y ⟨p,b,fun s e => by rw [c,←e];exact X.rise s (by omega),
      fun i => by rw [c,a];exact Y.rise r i⟩
  exact Join.chain Y X ⟨p,g,fun s e => by rw [k,a,←e];exact Y.rise s (by omega),
      fun i => by rw [k];exact X.rise r i⟩

theorem exchange (T : Labels S n) (X : Chain S n x) (Y : Chain S n y)
    (init : x 0 < y 0) (last : x n ≤ y n)
    (h : ∀ i,1≤i → i<d → phase S y i n ≤ phase S x i n) :
    ∃ r,r<n ∧ twins S x y r ∧
    Chain S n (cut x y r) ∧ Chain S n (cut y x r) ∧
    cut x y r 0=x 0 ∧ cut y x r 0=y 0 ∧ cut x y r n=y n ∧ cut y x r n=x n := by
  obtain ⟨r,p,f⟩ := twin_step T X Y init last ((dom_phase X Y).mpr h)
  obtain ⟨a,b⟩ := f.swap X Y p
  exact ⟨r,p,f,a,b,by simp [cut],by simp [cut],by simp [cut,Nat.not_le.mpr p],
     by simp [cut,Nat.not_le.mpr p]⟩

#print axioms exchange

end CupBridge

namespace CupBridge
variable {N n d : Nat} {S : Sweep N d} {x y : Nat → Nat} {i r j a b c e u : Nat}

abbrev Word := Nat → Nat

/-- At a vertex record its name and the colors of its two incident steps. -/
def frame (S : Sweep N d) (n r : Nat) (x : Word) :=
  (x r, prev S x r, if r<n then col S x r else d)

theorem twins.other (h : twins S x y r) : twins S y x r := by
  obtain ⟨eq,a,b,c,e⟩ := h
  exact ⟨eq.symm,c,Eq.trans e eq,a,Eq.trans b eq⟩

theorem twins.colors (h : twins S x y r) (u : Nat) :
    col S (cut x y r) u = if u ≤ r then col S x u else col S y u := by
  by_cases k : u<r
  · simp [col,cut,show u≤r by omega,show u+1≤r by omega]
  by_cases g : u=r
  · subst u
    simpa [col,cut,show ¬r+1≤r by omega] using h.2.2.1
  simp [col,cut,show ¬u≤r by omega,show ¬u+1≤r by omega]

theorem twins.prior (h : twins S x y r) (u : Nat) :
    prev S (cut x y r) u = if u ≤ r then prev S x u else prev S y u := by
  cases u with
  | zero => simp [prev]
  | succ u =>
    by_cases g : u=r
    · subst u;simp [prev,h.colors,h.1]
    by_cases a : u<r
    · simp [prev,h.colors,Nat.le_of_lt a,show u+1≤r by omega]
    simp [prev,h.colors,show ¬u≤r by omega,show ¬u+1≤r by omega]

theorem twins.record (h : twins S x y r) (u n : Nat) :
    frame S n u (cut x y r) = if u ≤ r then frame S n u x else frame S n u y := by
  by_cases e : u≤r
  · simp [frame,h.prior,h.colors,e,show cut x y r u=x u from if_pos e]
  simp [frame,h.prior,h.colors,e,show cut x y r u=y u from if_neg e]

abbrev Bunch (S : Sweep N d) (n : Nat) (L : List Word) :=
    ∀ x∈L, Chain S n x

def orderedFamily (S : Sweep N d) (n : Nat) (L : List Word) :=
    ∀ x∈L,∀ y∈L,x 0 < y 0 → x n < y n →
      ∃ j,1≤j ∧ j<d ∧ phase S x j n < phase S y j n

def score (n : Nat) (L : List Word) := (L.map (fun x=>x 0*x n)).sum

theorem two_heads {L : List Word} (p : x∈L) (q : y∈L) (diff : x 0 < y 0) :
    ∃ M,L.Perm (x::y::M) := by
  obtain ⟨l,u,e⟩ := List.append_of_mem p
  have k : L.Perm (x::(l++u)) := by rw [e];exact List.perm_middle
  have t : y∈l++u := (List.mem_cons.mp (k.mem_iff.mp q)).resolve_left
    (fun b=>by rw [b] at diff;omega)
  obtain ⟨v,z,w⟩ := List.append_of_mem t
  exact ⟨v++z,k.trans (.cons _ (by rw [w];exact List.perm_middle))⟩

end CupBridge

namespace CupBridge
variable {N n d : Nat} {S : Sweep N d} {x y : Nat → Nat} {i r j a b c e u : Nat}

variable {L M : List Word}

theorem cheaper {L M : List Word} (p : L.Perm (x::y::M))
    (s : x 0 < y 0) (e : x n < y n) (h : r<n) :
    score n (cut x y r :: cut y x r :: M) < score n L := by
  unfold score
  rw [(p.map _).sum_nat]
  simp only [List.map_cons,List.sum_cons,cut,if_pos (Nat.zero_le r),if_neg (Nat.not_le.mpr h)]
  obtain ⟨v,k⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt s)
  obtain ⟨z,u⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt e)
  have a : 0 < v*z := Nat.mul_pos (by omega) (by omega)
  rw [k,u,Nat.add_mul,Nat.add_mul,Nat.mul_add,Nat.mul_add]
  omega

theorem order_routes {L : List Word} (T : Labels S n) (A : Bunch S n L) :
    ∃ R,Bunch S n R ∧ orderedFamily S n R ∧
      ∀ i,(L.map (frame S n i)).Perm (R.map (frame S n i)) := by
  by_cases z : orderedFamily S n L
  · exact ⟨L,A,z,fun _=>List.Perm.refl _⟩
  have bad : ∃ x∈L,∃ y∈L,x 0 < y 0 ∧ x n < y n ∧
      (∀ j,1≤j → j<d → phase S y j n ≤ phase S x j n) := by
    apply Classical.byContradiction;intro f
    apply z;intro x p y q a b
    exact Classical.byContradiction (fun u => f ⟨x,p,y,q,a,b,fun j c t=>
      Nat.le_of_not_lt (fun k=> u ⟨j,c,t,k⟩)⟩)
  obtain ⟨x,p,y,q,a,b,c⟩ := bad
  obtain ⟨M,e⟩ := two_heads p q a
  obtain ⟨r,h,tw,w,v,_⟩ := exchange T (A _ p) (A _ q) a (Nat.le_of_lt b) c
  have new : Bunch S n (cut x y r :: cut y x r :: M) := by
    intro u um
    rcases List.mem_cons.mp um with l|l
    · rw [l];exact w
    rcases List.mem_cons.mp l with k|k
    · rw [k];exact v
    exact A _ (e.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ k)))
  have change := cheaper e a b h
  obtain ⟨R,t,g,f⟩ := order_routes T new
  refine ⟨R,t,g,fun i => (e.map _).trans (List.Perm.trans ?_ (f i))⟩
  simp only [List.map_cons,tw.record,tw.other.record]
  by_cases l : i≤r
  · simp [l]
  simp only [if_neg l]
  exact List.Perm.swap _ _ _
termination_by score n L

#print axioms order_routes

end CupBridge

