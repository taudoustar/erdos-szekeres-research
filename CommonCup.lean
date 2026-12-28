import Std
/-
  The union of complements of inclusion-maximal cups.
  See 极大凸子集的公共顶点.md ``3–4 and `8.
  Main theorem: CommonCup.commonCup. Indices are 0,...,n−1.
  This file proves the chain upper bound from the ordered four-point
  axioms. No planar reduction or lower-bound construction is assumed
  in the statement or claimed as a formal result here.
  Lean 4.24.0, Std only.
-/


namespace CommonCup

abbrev Sign := Nat → Nat → Nat → Prop

/-- The two consequences of the one-change condition used below.
    The diameter parameter also lets us apply this to short arcs. -/
def Four (z : Sign) (d : Nat) :=
  ∀ {a b c e : Nat}, a < b → b < c → c < e → e ≤ a+d →
    (z a b c → z b c e → z a b e ∧ z a c e) ∧
    (¬z a b c → z a b e → z b c e)

def Bend (z : Sign) (n j : Nat) :=
  0 < j ∧ j+1 < n ∧ ¬z (j-1) j (j+1)

variable {z : Sign} {n d a y c p : Nat}

/-- Inserting any other point in the interval of a bad triple
    produces a bad triple of smaller diameter. -/
theorem insertBad (hz : Four z d) (ay : a < y) (yc : y < c)
    (w : c ≤ a+d) (h : ¬z a y c)
    {t : Nat} (at₁ : a < t) (tc : t < c) (ne : t ≠ y) :
    (t < y ∧ (¬z a t y ∨ ¬z t y c)) ∨
    (y < t ∧ (¬z a y t ∨ ¬z y t c)) := by
  rcases Nat.lt_or_gt_of_ne ne with ty | yt
  · refine Or.inl ⟨ty, ?_⟩
    by_cases h₀ : z a t y
    · exact Or.inr fun h₁ => h ((hz at₁ ty yc w).1 h₀ h₁).2
    · exact Or.inl h₀
  · refine Or.inr ⟨yt, ?_⟩
    by_cases h₀ : z a y t
    · exact Or.inr fun h₁ => h ((hz ay yt tc w).1 h₀ h₁).1
    · exact Or.inl h₀

structure Bad (z : Sign) (n : Nat) (A : Nat → Prop) (a y c : Nat) : Prop where
  ay : a < y
  yc : y < c
  inside : c < n
  left : A a
  mid : A y
  right : A c
  neg : ¬z a y c

def Run (A : Nat → Prop) (a y c : Nat) :=
  ∀ t, a < t → t < c → A t → t = y

/-- A bad triple can always be reduced to one on consecutive retained points. -/
theorem shorten {a y c : Nat} (hz : Four z d) {A : Nat → Prop}
    (h : Bad z n A a y c) (w : c ≤ a+d) :
    ∃ u v r, a ≤ u ∧ r ≤ c ∧ Bad z n A u v r ∧ Run A u v r := by
  have ay := h.ay
  have yc := h.yc
  by_cases hr : Run A a y c
  · exact ⟨a,y,c,Nat.le_refl _,Nat.le_refl _,h,hr⟩
  · simp only [Run, Classical.not_forall] at hr
    obtain ⟨t, aft, bef, mem, ne⟩ := hr
    have cn := h.inside
    rcases insertBad hz ay yc w h.neg aft bef ne with
      ⟨ty,neg|neg⟩ | ⟨yt,neg|neg⟩
    · obtain ⟨u,v,r,l,b,g⟩ := shorten hz
        (show Bad z n A a t y from ⟨aft,ty,by omega,h.left,mem,h.mid,neg⟩) (by omega)
      exact ⟨u,v,r,l,by omega,g⟩
    · obtain ⟨u,v,r,l,b,g⟩ := shorten hz
        (show Bad z n A t y c from ⟨ty,yc,cn,mem,h.mid,h.right,neg⟩) (by omega)
      exact ⟨u,v,r,by omega,b,g⟩
    · obtain ⟨u,v,r,l,b,g⟩ := shorten hz
        (show Bad z n A a y t from ⟨ay,yt,by omega,h.left,h.mid,mem,neg⟩) (by omega)
      exact ⟨u,v,r,l,by omega,g⟩
    · obtain ⟨u,v,r,l,b,g⟩ := shorten hz
        (show Bad z n A y t c from ⟨yt,bef,cn,h.mid,mem,h.right,neg⟩) (by omega)
      exact ⟨u,v,r,by omega,b,g⟩
termination_by c-a
decreasing_by all_goals omega

theorem falls (hz : Four z d) (ay : a < y) (yc : y < c)
    (cn : c < n) (w : c ≤ a+d) (h : ¬z a y c) :
    ∃ j, a < j ∧ j < c ∧ Bend z n j := by
  obtain ⟨u,v,r,l,b,g,m⟩ := shorten hz
    (show Bad z n (fun _ => True) a y c from ⟨ay,yc,cn,trivial,trivial,trivial,h⟩) w
  have uv := g.ay
  have vr := g.yc
  have e := m (u+1) (by omega) (by omega) trivial
  have e' := m (r-1) (by omega) (by omega) trivial
  refine ⟨v,by omega,by omega,by omega,by omega,?_⟩
  rw [show v-1 = u by omega, show v+1 = r by omega]
  exact g.neg

theorem rightmost {B : Nat → Prop} {j : Nat} (b : B j) (jp : j < p) :
    ∃ k, j ≤ k ∧ k < p ∧ B k ∧ ∀ i, k < i → i < p → ¬B i := by
  by_cases ht : ∃ t, j < t ∧ t < p ∧ B t
  · obtain ⟨t,jt,tp,bt⟩ := ht
    obtain ⟨k,tk,g⟩ := rightmost bt tp
    exact ⟨k,by omega,g⟩
  · exact ⟨j,Nat.le_refl _,jp,b,fun i ji ip bi => ht ⟨i,ji,ip,bi⟩⟩
termination_by p-j
decreasing_by omega

theorem leftmost {B : Nat → Prop} {j : Nat} (b : B j) (pj : p < j) :
    ∃ k, p < k ∧ k ≤ j ∧ B k ∧ ∀ i, p < i → i < k → ¬B i := by
  by_cases ht : ∃ t, p < t ∧ t < j ∧ B t
  · obtain ⟨t,pt,tj,bt⟩ := ht
    obtain ⟨k,pk,kt,g⟩ := leftmost bt pt
    exact ⟨k,pk,by omega,g⟩
  · exact ⟨j,pj,Nat.le_refl _,b,fun i pi ij bi => ht ⟨i,pi,ij,bi⟩⟩
termination_by j
decreasing_by omega

end CommonCup


namespace CommonCup

/-- f i counts deletions before i, up to an additive constant. -/
def Counter (f : Nat → Nat) :=
  ∀ i, f i ≤ f (i+1) ∧ f (i+1) ≤ f i + 1

def Keep (f : Nat → Nat) (i : Nat) := f (i+1) = f i
def Back (f : Nat → Nat) (p i : Nat) := Keep f i ∨ i = p

def Clear (z : Sign) (n : Nat) (f : Nat → Nat) :=
  ∀ {a y c : Nat}, a < y → y < c → c < n →
    Keep f a → Keep f y → Keep f c → z a y c

variable {f : Nat → Nat} {z : Sign} {a y c n p s j : Nat}

theorem Counter.mono (hf : Counter f) {x y : Nat} (h : x ≤ y) : f x ≤ f y := by
  induction y with
  | zero => have : x = 0 := by omega
            rw [this]
            exact Nat.le_refl _
  | succ t ih =>
    by_cases b : x ≤ t
    · exact Nat.le_trans (ih b) (hf t).1
    · rw [show x = t.succ by omega]
      exact Nat.le_refl _

theorem Counter.out (hf : Counter f) {i : Nat} (b : ¬Keep f i) :
    f (i+1) = f i + 1 := by
  unfold Keep at b
  have := hf i
  omega

theorem Counter.full (hf : Counter f) {x y : Nat} (h : x ≤ y)
    (all : ∀ i, x ≤ i → i < y → ¬Keep f i) :
    f y + x = f x + y := by
  induction y with
  | zero =>
    rw [show x = 0 by omega]
  | succ t ih =>
    by_cases b : x ≤ t
    · have i := ih b (fun k l r => all k l (by omega))
      have m := hf.out (all t b (by omega))
      omega
    · rw [show x = t.succ by omega]

theorem Clear.hit (cl : Clear z n f) (hf : Counter f)
    (h : Bend z n j) : f (j-1)+1 ≤ f (j+2) := by
  rcases h with ⟨jp,jn,neg⟩
  have h₁ := hf (j-1)
  have h₂ := hf j
  have h₃ := hf (j+1)
  rw [show j-1+1 = j by omega] at h₁
  rw [show j+1+1 = j+2 by omega] at h₃
  by_cases b : f (j-1)+1 ≤ f (j+2)
  · exact b
  · exact False.elim (neg (cl (by omega) (by omega) jn
      (by unfold Keep; rw [show j-1+1 = j by omega]; omega)
      (by unfold Keep; omega) (by unfold Keep; rw [show j+1+1 = j+2 by omega]; omega)))

structure Witness (z : Sign) (n : Nat) (f : Nat → Nat) (p a y c : Nat) : Prop where
  ctr : Counter f
  cl : Clear z n f
  miss : ¬Keep f p
  bad : Bad z n (Back f p) a y c
  run : Run (Back f p) a y c

theorem Witness.which (h : Witness z n f p a y c) :
    p = a ∨ p = y ∨ p = c := by
  rcases h.bad with ⟨ay,yc,cn,ha|e,hy|e,hc|e,neg⟩
  · exact False.elim (neg (h.cl ay yc cn ha hy hc))
  all_goals omega

theorem Witness.lgap (h : Witness z n f p a y c) :
    f y + (a+1) = f (a+1) + y :=
  h.ctr.full h.bad.ay fun i ai iy kept =>
    (Nat.ne_of_lt iy) (h.run i ai (Nat.lt_trans iy h.bad.yc) (.inl kept))

theorem Witness.rgap (h : Witness z n f p a y c) :
    f c + (y+1) = f (y+1) + c :=
  h.ctr.full h.bad.yc fun i yi ic kept =>
    (Nat.ne_of_gt yi) (h.run i (Nat.lt_trans h.bad.ay yi) ic (.inl kept))

theorem Witness.width (h : Witness z n f p a y c) :
    c + f a ≤ a + 1 + f (c+1) := by
  have l := h.lgap
  have r := h.rgap
  have af := (h.ctr a).1
  have yf := (h.ctr y).1
  have cf := (h.ctr c).1
  have pf := h.ctr.out h.miss
  rcases h.which with e|e|e <;> subst p <;> omega

theorem Witness.leftBill (h : Witness z n f p a y c)
    (aj : a < j) (jp : j < p) :
    p + f j ≤ j + f (p+1) ∧
      (p + f j = j + f (p+1) → p = c ∧ j ≤ y) := by
  have yc := h.bad.yc
  have pf := h.ctr.out h.miss
  have r := h.rgap
  have yf := (h.ctr y).1
  rcases h.which with e|e|e
  · omega
  · subst p
    have k := h.ctr.full (x := j) (y := y) (by omega)
      (fun i ji iy kept => (Nat.ne_of_lt iy)
        (h.run i (by omega) (by omega) (.inl kept)))
    omega
  · subst p
    by_cases b : j ≤ y
    · have k := h.ctr.full b (fun i ji iy kept => (Nat.ne_of_lt iy)
        (h.run i (by omega) (by omega) (.inl kept)))
      omega
    · have k := h.ctr.full (x := j) (y := c) (by omega)
        (fun i ji ic kept => (show i ≠ y by omega)
          (h.run i (by omega) ic (.inl kept)))
      omega

theorem Witness.rightBill (h : Witness z n f p a y c)
    (pj : p < j) (jc : j < c) : j + f p ≤ p + f (j+1) := by
  have ay := h.bad.ay
  have pf := h.ctr.out h.miss
  have l := h.lgap
  have yf := (h.ctr y).1
  rcases h.which with e|e|e
  · subst p
    by_cases b : y < j
    · have k := h.ctr.full (x := y+1) (y := j+1) (by omega)
        (fun i yi ij kept => (show i ≠ y by omega)
          (h.run i (by omega) (by omega) (.inl kept)))
      omega
    · have k := h.ctr.full (x := a+1) (y := j) (by omega)
        (fun i ai ij kept => (show i ≠ y by omega)
          (h.run i ai (by omega) (.inl kept)))
      have := (h.ctr j).1
      omega
  · subst p
    have k := h.ctr.full (x := y+1) (y := j+1) (by omega)
      (fun i yi ij kept => (show i ≠ y by omega)
        (h.run i (by omega) (by omega) (.inl kept)))
    omega
  · omega

end CommonCup


namespace CommonCup
variable {z : Sign} {n d a y c p j l q : Nat} {f : Nat → Nat}

/-- The equality case at a bend one step to the right of l.
    This is the only place the second implication of Four is needed. -/
theorem noTouch (hz : Four z d) (w : Witness z n f p a y c)
    (bd : Bend z n l) (jl : j = l+1) (aj : a < j) (jp : j < p)
    (last : ∀ i, j < i → i < p → ¬Bend z n i)
    (width : p ≤ l+d) (cost : f j = f (l-1))
    (eq : p+f j = j+f (p+1)) : False := by
  obtain ⟨rfl',jy⟩ := (w.leftBill aj jp).2 eq
  subst p
  have hl := bd.1
  have cn := w.bad.inside
  have yc := w.bad.yc
  have h₀ := w.ctr (l-1)
  rw [show l-1+1 = l by omega] at h₀
  have hl₁ := w.ctr l
  subst j
  have kl : Keep f l := by unfold Keep; omega
  have k₀ : Keep f (l-1) := by
    unfold Keep
    rw [show l-1+1 = l by omega]
    omega
  have ky : Keep f y := w.bad.mid.resolve_right (by omega)
  have ly : l+1 < y := by
    by_cases h : y = l+1
    · subst y
      have hit := Clear.hit w.cl w.ctr bd
      unfold Keep at ky
      rw [show l+1+1 = l+2 by omega] at ky
      omega
    · omega
  have al : a = l := by
    by_cases b : a < l
    · have := w.run l b (by omega) (.inl kl)
      omega
    · omega
  subst a
  have pos := w.cl (by omega : l-1 < l) (by omega : l < y)
    (by omega) k₀ kl ky
  have h₁ := (hz (by omega : l-1 < l) (by omega : l < l+1) ly
    (by omega)).2 bd.2.2 pos
  have h₂ : z (l+1) y c := by
    by_cases b : z (l+1) y c
    · exact b
    · obtain ⟨i,li,ic,t⟩ := falls hz ly yc cn (by omega) b
      exact False.elim (last i li ic t)
  exact w.bad.neg ((hz (by omega : l < l+1) ly yc width).1 h₁ h₂).2

/-- With at most q deletions from l-1 through p the only possible
    overshoot requires a bend at l+2. -/
theorem leftEdge (hz : Four z d) (w : Witness z n f p a y c)
    (bd : Bend z n l) (lj : l ≤ j) (jl : j ≤ l+2) (aj : a < j) (jp : j < p)
    (last : ∀ i, j < i → i < p → ¬Bend z n i)
    (qd : q+1 ≤ d) (far : l+q < p) (bill : f (p+1) ≤ f (l-1)+q) :
    j = l+2 ∧ p = l+q+1 := by
  have hit := Clear.hit w.cl w.ctr bd
  have lb := (w.leftBill aj jp).1
  have h₁ := w.ctr.mono (by omega : l-1 ≤ j)
  by_cases bj : j = l+2
  · subst j
    omega
  · exact False.elim (noTouch hz w bd (by omega) aj jp last (by omega)
      (by omega) (by omega))

theorem rightEdge (w : Witness z n f p a y c)
    (pj : p < j) (jc : j < c) (far : p+q ≤ j) (bd : Bend z n (j+2))
    (bill : f (j+4) ≤ f p + q) : False := by
  have h := Clear.hit w.cl w.ctr bd
  rw [show j+2-1 = j+1 by omega,show j+2+2 = j+4 by omega] at h
  have lb := w.rightBill pj jc
  omega

end CommonCup


namespace CommonCup
variable {z : Sign} {n d a y c p j l q : Nat} {f : Nat → Nat} {L : List Nat}

structure Row (z : Sign) (n : Nat) (L : List Nat) : Prop where
  marks : ∀ i ∈ L, Bend z n i
  gap : ∀ i ∈ L, ∀ j ∈ L, i < j → i+3 ≤ j
  assigned : ∀ j, Bend z n j → ∃ l ∈ L, l ≤ j ∧ j ≤ l+2

def Shift (z : Sign) (n : Nat) (L : List Nat) (l : Nat) :=
  Bend z n (l+2) ∧ ∀ k ∈ L, l < k → l+5 ≤ k

open Classical in
noncomputable def center (z : Sign) (n : Nat) (L : List Nat) (l : Nat) :=
  if Shift z n L l then l+1 else l

def Near (q p m : Nat) := p ≤ m+q ∧ m ≤ p+q
def Paid (f : Nat → Nat) (L : List Nat) (n q : Nat) :=
  ∀ l ∈ L, ∀ x y, y ≤ n →
    (∀ i ∈ L, i ≠ l → i+2 ≤ x ∨ y+1 ≤ i) →
    f y ≤ f x + q

theorem ctrBounds : l ≤ center z n L l ∧ center z n L l ≤ l+1 := by
  unfold center
  split <;> omega

theorem bypass (miss : ∀ i ∈ L, ¬Near q p (center z n L i))
    (b : 2 ≤ q) (hl : l ∈ L) :
    p < l ∧ p+q ≤ l ∨ l+q < p := by
  have bad := miss l hl
  have co := ctrBounds (z := z) (n := n) (L := L) (l := l)
  unfold Near at bad
  omega

theorem hitLeft (hz : Four z d) (row : Row z n L)
    (pay : Paid f L n q) (b : 2 ≤ q) (qd : q+1 ≤ d)
    (w : Witness z n f p a y c)
    (miss : ∀ i ∈ L, ¬Near q p (center z n L i))
    (aj : a < j) (jp : j < p) (bj : Bend z n j)
    (last : ∀ i, j < i → i < p → ¬Bend z n i) : False := by
  obtain ⟨l,hl,lj,jl⟩ := row.assigned j bj
  have far : l+q < p := by have := bypass miss b hl; omega
  have cn := w.bad.inside
  have yc := w.bad.yc
  have pc := w.which
  have bill : f (p+1) ≤ f (l-1)+q := by
    refine pay l hl _ _ (by omega) ?_
    intro i hi neq
    by_cases u : i < l
    · have := row.gap i hi l hl u
      omega
    · have il := row.gap l hl i hi (by omega)
      have cut : p ≤ i := by
        by_cases r : i < p
        · exact False.elim (last i (by omega) r (row.marks i hi))
        · omega
      have := bypass miss b hi
      omega
  obtain ⟨je,pe⟩ := leftEdge hz w (row.marks l hl) lj jl aj jp last qd far bill
  have sh : Shift z n L l := by
    refine ⟨je ▸ bj, ?_⟩
    intro i hi li
    have g := row.gap l hl i hi li
    have cut : p ≤ i := by
      by_cases r : i < p
      · exact False.elim (last i (by omega) r (row.marks i hi))
      · omega
    have := bypass miss b hi
    omega
  have m := miss l hl
  unfold Near center at m
  rw [if_pos sh] at m
  omega

theorem hitRight (row : Row z n L)
    (pay : Paid f L n q) (b : 2 ≤ q)
    (w : Witness z n f p a y c)
    (miss : ∀ i ∈ L, ¬Near q p (center z n L i))
    (pj : p < j) (jc : j < c) (bj : Bend z n j)
    (first : ∀ i, p < i → i < j → ¬Bend z n i) : False := by
  obtain ⟨l,hl,lj,jl⟩ := row.assigned j bj
  have pl : p < l := by have := bypass miss b hl; omega
  have lj' : l = j := by
    by_cases r : l < j
    · exact False.elim (first l pl r (row.marks l hl))
    · omega
  subst l
  have far : p+q ≤ j := by have := bypass miss b hl; omega
  have separate : ∀ i ∈ L, i < j → i+2 ≤ p := by
    intro i hi ij
    have ip : i ≤ p := by
      by_cases r : p < i
      · exact False.elim (first i r ij (row.marks i hi))
      · omega
    have := bypass miss b hi
    omega
  by_cases sh : Shift z n L j
  · refine rightEdge w pj jc far sh.1 ?_
    have jn := sh.1.2.1
    refine pay j hl _ _ (by omega) ?_
    intro i hi neq
    rcases Nat.lt_or_gt_of_ne neq with ij|ji
    · exact .inl (separate i hi ij)
    · exact .inr (sh.2 i hi ji)
  · have m := miss j hl
    unfold Near center at m
    rw [if_neg sh] at m
    have bill : f (j+1) ≤ f p + q := by
      have jn := bj.2.1
      refine pay j hl _ _ (by omega) ?_
      intro i hi neq
      rcases Nat.lt_or_gt_of_ne neq with ij|ji
      · exact .inl (separate i hi ij)
      · have := row.gap j hl i hi ji
        omega
    have lb := w.rightBill pj jc
    omega

/-- The local argument in the shifted interval bound. The only counting
    premise is the budget on intervals disjoint from all but one mark. -/
theorem catchPoint (hz : Four z d) (row : Row z n L)
    (pay : Paid f L n q) (b : 2 ≤ q) (qd : q+1 ≤ d)
    (w : Witness z n f p a y c) (arc : c ≤ a+d) :
    ∃ i ∈ L, Near q p (center z n L i) := by
  apply Classical.byContradiction
  intro h
  have miss : ∀ i ∈ L, ¬Near q p (center z n L i) := fun i hi m => h ⟨i,hi,m⟩
  obtain ⟨j,aj,jc,bj⟩ := falls hz w.bad.ay w.bad.yc w.bad.inside arc w.bad.neg
  by_cases u : j < p
  · obtain ⟨k,jk,kp,bk,last⟩ := rightmost bj u
    exact hitLeft hz row pay b qd w miss (by omega) kp bk last
  by_cases v : p < j
  · obtain ⟨k,pk,kj,bk,first⟩ := leftmost bj v
    exact hitRight row pay b w miss pk (by omega) bk first
  obtain ⟨l,hl,lj,jl⟩ := row.assigned j bj
  have := bypass miss b hl
  omega

end CommonCup


namespace CommonCup
variable {z : Sign} {n d a y c p j l q s : Nat} {f : Nat → Nat} {L : List Nat}

def Spaced (L : List Nat) := L.Pairwise (fun a b => a+3 ≤ b)

structure From (z : Sign) (n k : Nat) (L : List Nat) : Prop where
  marks : ∀ i ∈ L, Bend z n i
  starts : ∀ i ∈ L, k ≤ i
  gap : Spaced L
  covers : ∀ j, k ≤ j → Bend z n j → ∃ l ∈ L, l ≤ j ∧ j ≤ l+2

theorem greedy (z : Sign) (n k : Nat) : ∃ L, From z n k L := by
  by_cases stop : n ≤ k
  · refine ⟨[], ?_, ?_, List.Pairwise.nil, ?_⟩
    · simp
    · simp
    · intro j kj h
      have := h.2.1
      omega
  by_cases b : Bend z n k
  · obtain ⟨L,r⟩ := greedy z n (k+3)
    refine ⟨k::L, ?_, ?_, List.Pairwise.cons r.starts r.gap, ?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with e|h
      · exact e ▸ b
      · exact r.marks i h
    · intro i hi
      rcases List.mem_cons.mp hi with e|h
      · omega
      · have := r.starts i h
        omega
    · intro j kj h
      by_cases u : j ≤ k+2
      · exact ⟨k,by simp,kj,u⟩
      · obtain ⟨i,hi,t⟩ := r.covers j (by omega) h
        exact ⟨i,List.mem_cons_of_mem _ hi,t⟩
  · obtain ⟨L,r⟩ := greedy z n (k+1)
    refine ⟨L, r.marks, ?_, r.gap, ?_⟩
    · intro i hi
      have := r.starts i hi
      omega
    · intro j kj h
      have : j ≠ k := fun e => b (e ▸ h)
      exact r.covers j (by omega) h
termination_by n-k
decreasing_by all_goals omega

theorem Spaced.dist (g : Spaced L)
    (i : Nat) (hi : i ∈ L) (j : Nat) (hj : j ∈ L) (ij : i < j) : i+3 ≤ j := by
  induction L with
  | nil => simp at hi
  | cons u L ih =>
    obtain ⟨left,tail⟩ := List.pairwise_cons.mp g
    rcases List.mem_cons.mp hi with rfl|hi' <;>
      rcases List.mem_cons.mp hj with rfl|hj'
    · omega
    · exact left _ hj'
    · have := left _ hi'
      omega
    · exact ih tail hi' hj'

theorem chooseRow (z : Sign) (n : Nat) :
    ∃ L, Row z n L ∧ Spaced L := by
  obtain ⟨L,r⟩ := greedy z n 0
  exact ⟨L,⟨r.marks,r.gap.dist,fun j => r.covers j (Nat.zero_le j)⟩,r.gap⟩

end CommonCup


namespace CommonCup

variable {z : Sign} {n x y p i q s : Nat} {f : Nat → Nat} {L : List Nat}

theorem charge (L : List Nat) (n a : Nat) (f : Nat → Nat)
    (inc : ∀ {i j}, i ≤ j → f i ≤ f j) (space : Spaced L)
    (base : a ≤ n) (valid : ∀ i ∈ L, a+1 ≤ i ∧ i+2 ≤ n)
    (gain : ∀ i ∈ L, f (i-1)+1 ≤ f (i+2)) :
    f a + L.length ≤ f n := by
  induction L generalizing a with
  | nil => exact inc base
  | cons i L ih =>
    have b := valid i (by simp)
    obtain ⟨left,right⟩ := List.pairwise_cons.mp space
    have first := inc (show a ≤ i-1 by omega)
    have pay := gain i (by simp)
    have next := ih (i+2) right b.2 (fun j h => ⟨left j h,
      (valid j (List.mem_cons_of_mem _ h)).2⟩)
      (fun j h => gain j (List.mem_cons_of_mem _ h))
    simp only [List.length_cons]
    omega

theorem allPaid (row : Row z n L) (space : Spaced L)
    (inc : ∀ {i j}, i ≤ j → f i ≤ f j)
    (gain : ∀ i ∈ L, f (i-1)+1 ≤ f (i+2)) :
    f 0 + L.length ≤ f n := by
  refine charge L n 0 f inc space (Nat.zero_le n) ?_ gain
  intro i hi
  obtain ⟨ip,in₁,_⟩ := row.marks i hi
  omega

theorem exceptOne (row : Row z n L) (space : Spaced L)
    (inc : ∀ {i j}, i ≤ j → f i ≤ f j) (k : Nat)
    (gain : ∀ i ∈ L, i ≠ k → f (i-1)+1 ≤ f (i+2)) :
    f 0 + L.length ≤ f n + 1 := by
  let g := fun t => f t + (if k < t then 1 else 0)
  have inc' : ∀ {i j}, i ≤ j → g i ≤ g j := by
    intro i j ij
    have := inc ij
    unfold g
    split <;> split <;> omega
  have tot := allPaid row space inc' (by
    intro i hi
    have := inc (show i-1 ≤ i+2 by omega)
    by_cases a : i = k
    · unfold g
      split <;> split <;> omega
    · have := gain i hi a
      unfold g
      split <;> split <;> omega)
  unfold g at tot
  split at tot <;> split at tot <;> omega

/-- Remove the cost of [x,y) from a prefix counter. -/
def outside (f : Nat → Nat) (x y t : Nat) :=
  min (f x) (f t) + (f t - f y)

theorem Counter.strip (hf : Counter f) (x y : Nat) :
    ∀ {i j}, i ≤ j → outside f x y i ≤ outside f x y j := by
  intro i j h
  have := hf.mono h
  unfold outside
  omega

theorem keepCost (hf : Counter f) (cl : Clear z n f) (b : Bend z n i)
    (sep : i+2 ≤ x ∨ y+1 ≤ i) :
    outside f x y (i-1)+1 ≤ outside f x y (i+2) := by
  have h := Clear.hit cl hf b
  unfold outside
  rcases sep with l|r
  · have := hf.mono l
    omega
  · have := hf.mono (show y ≤ i-1 by omega)
    omega

theorem budget (hf : Counter f) (cl : Clear z n f) (row : Row z n L)
    (space : Spaced L) (size : f n ≤ f 0 + s) (qsize : s+1 ≤ L.length+q) :
    Paid f L n q := by
  intro l _ x y yn sep
  by_cases xn : x ≤ n
  · have one := exceptOne row space (hf.strip x y) l
      (fun i hi ne => keepCost hf cl (row.marks i hi) (sep i hi ne))
    have h₁ := hf.mono (Nat.zero_le x)
    have h₂ := hf.mono (Nat.zero_le y)
    have h₃ := hf.mono xn
    have h₄ := hf.mono yn
    unfold outside at one
    omega
  · have := hf.mono (show y ≤ x by omega)
    omega

theorem tight (hf : Counter f) (cl : Clear z n f) (row : Row z n L)
    (space : Spaced L) (size : f n ≤ f 0 + L.length) (pn : p < n)
    (miss : ¬Keep f p) : ∃ i ∈ L, Near 1 p i := by
  apply Classical.byContradiction
  intro h
  have sep : ∀ i ∈ L, i+2 ≤ p ∨ p+1+1 ≤ i := by
    intro i hi
    have ne : ¬Near 1 p i := fun ni => h ⟨i,hi,ni⟩
    unfold Near at ne
    omega
  have one := allPaid row space (hf.strip p (p+1))
    (fun i hi => keepCost hf cl (row.marks i hi) (sep i hi))
  have h₁ := hf.mono (Nat.zero_le p)
  have h₂ := hf.out miss
  have h₃ := hf.mono (show p+1 ≤ n by omega)
  unfold outside at one
  omega

end CommonCup


namespace CommonCup
variable {s b q p : Nat} {L X : List Nat}
theorem sublen {X Y : List Nat} (h : X.Nodup) (sub : X ⊆ Y) :
    X.length ≤ Y.length := by
  induction X generalizing Y with
  | nil => simp
  | cons x X ih =>
    have m := sub (a:=x) (by simp)
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    have q : X ⊆ Y.erase x := by
      intro u hu
      have t : u ≠ x := fun a => ne (a ▸ hu)
      exact (List.mem_erase_of_ne t).mpr (sub (List.mem_cons_of_mem _ hu))
    have r := ih nd q
    rw [List.length_erase_of_mem m] at r
    rw [List.length_cons]
    cases Y with
    | nil => simp at m
    | cons y Y => simp at r; simp; omega

def intervals (L : List Nat) (h : Nat → Nat) (q : Nat) :=
  L.flatMap fun i => (List.range (2*q+1)).map fun j => h i + j - q

theorem lengthIntervals (L : List Nat) (h : Nat → Nat) (q : Nat) :
    (intervals L h q).length = L.length * (2*q+1) := by
  induction L with
  | nil => simp [intervals]
  | cons i L ih =>
    unfold intervals at *
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_range,
      List.length_cons, ih]
    rw [Nat.succ_mul L.length]
    omega

theorem countIntervals (uniq : X.Nodup) (h : Nat → Nat)
    (cover : ∀ p ∈ X, ∃ i ∈ L, Near q p (h i)) :
    X.length ≤ L.length * (2*q+1) := by
  rw [← lengthIntervals L h q]
  apply sublen uniq
  intro p hp
  obtain ⟨i,hi,t⟩ := cover p hp
  unfold Near at t
  apply List.mem_flatMap.mpr
  refine ⟨i,hi,List.mem_map.mpr ⟨p+q-h i,List.mem_range.mpr (by omega),?_⟩⟩
  omega

theorem triangular (h : b+q = s+1) : b*(2*q+1) ≤ (s+1)*(s+2)/2 := by
  apply (Nat.le_div_iff_mul_le (show 0 < 2 by omega)).2
  rw [show s+2 = b+q+1 by omega, ← h]
  rw [Nat.mul_two, Nat.two_mul]
  by_cases order : b ≤ q
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le order
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_comm]
    omega
  · obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le (show q+1 ≤ b by omega)
    subst b
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_comm]
    omega

end CommonCup


namespace CommonCup

def FiniteFour (z : Sign) (n : Nat) :=
  ∀ {a b c e : Nat}, a < b → b < c → c < e → e < n →
    (z a b c → z b c e → z a b e ∧ z a c e) ∧
    (¬z a b c → z a b e → z b c e)

def pad (z : Sign) (n : Nat) : Sign :=
  fun a b c => c ≥ n ∨ z a b c

variable {z : Sign} {n s d a y c p : Nat} {f : Nat → Nat} {L X : List Nat}

theorem extend (h : FiniteFour z n) (d : Nat) : Four (pad z n) d := by
  intro a b c e ab bc ce _
  by_cases m : e < n
  · have en : ¬e ≥ n := by omega
    have cn : ¬c ≥ n := by omega
    simp only [pad, en, cn, false_or]
    exact h ab bc ce m
  · have en : e ≥ n := by omega
    simp [pad, en]

structure MaxCup (z : Sign) (n s : Nat) (f : Nat → Nat) : Prop where
  ctr : Counter f
  size : f n ≤ f 0 + s
  valid : Clear z n f
  closed : ∀ p, p < n → ¬Keep f p → ∃ a y c, Bad z n (Back f p) a y c

def Omitted (z : Sign) (n s p : Nat) :=
  p < n ∧ ∃ f, MaxCup z n s f ∧ ¬Keep f p

theorem padCup (h : MaxCup z n s f) : MaxCup (pad z n) n s f := by
  refine ⟨h.ctr,h.size,?_,?_⟩
  · intro a y c ay yc cn ha hy hc
    exact Or.inr (h.valid ay yc cn ha hy hc)
  · intro p pn miss
    obtain ⟨a,y,c,b⟩ := h.closed p pn miss
    exact ⟨a,y,c,b.ay,b.yc,b.inside,b.left,b.mid,b.right,
      fun neg => b.neg (neg.resolve_left (Nat.not_le.mpr b.inside))⟩

theorem atMost (h : MaxCup z n s f) (row : Row z n L)
    (space : Spaced L) : L.length ≤ s := by
  have a := allPaid row space h.ctr.mono (fun i hi =>
    Clear.hit h.valid h.ctr (row.marks i hi))
  have := h.size
  omega

theorem omittedCover (h : Four z d) (dn : n+s+2 ≤ d)
    (row : Row z n L) (space : Spaced L)
    (b : L.length < s) (u : Omitted z n s p) :
    ∃ i ∈ L, Near (s+1-L.length) p (center z n L i) := by
  obtain ⟨pn,f,good,miss⟩ := u
  obtain ⟨x,r,t,bad⟩ := good.closed p pn miss
  have tn := bad.inside
  obtain ⟨a,y,c,_,ct,small,run⟩ := shorten h bad (by omega)
  have w : Witness z n f p a y c :=
    ⟨good.ctr,good.valid,miss,small,run⟩
  exact catchPoint h row (budget good.ctr good.valid row space good.size
    (q := s+1-L.length) (by omega)) (by omega) (by omega) w (by omega)

theorem byRow (h : Four z d) (dn : n+s+2 ≤ d)
    (row : Row z n L) (space : Spaced L)
    (uniq : X.Nodup) (hu : ∀ p ∈ X, Omitted z n s p) :
    X.length ≤ (s+1)*(s+2)/2 := by
  by_cases b : L.length ≤ s
  · by_cases eq : L.length = s
    · refine Nat.le_trans (countIntervals uniq (q := 1) (L := L)
        (fun i => i) ?_) (triangular (by omega))
      intro p hp
      obtain ⟨pn,f,good,miss⟩ := hu p hp
      exact tight good.ctr good.valid row space (eq.symm ▸ good.size) pn miss
    · refine Nat.le_trans (countIntervals uniq (q := s+1-L.length) (L := L)
        (center z n L) ?_) (triangular (by omega))
      intro p hp
      exact omittedCover h dn row space (by omega) (hu p hp)
  · cases X with
    | nil => simp
    | cons p X =>
      obtain ⟨_,_,good,_⟩ := hu p (by simp)
      exact False.elim (b (atMost good row space))

/-- Every list of distinct points that are omitted by some maximal cup
    with at most s deletions has length at most binom(s+2,2).
    The cup and the actual number of deletions may vary with the point. -/
theorem commonCup (h : FiniteFour z n) (uniq : X.Nodup)
    (hu : ∀ p ∈ X, Omitted z n s p) : X.length ≤ (s+1)*(s+2)/2 := by
  obtain ⟨L,row,space⟩ := chooseRow (pad z n) n
  refine byRow (extend h (n+s+2)) (Nat.le_refl _) row space uniq ?_
  intro p hp
  obtain ⟨pn,f,good,miss⟩ := hu p hp
  exact ⟨pn,f,padCup good,miss⟩

#print axioms commonCup

end CommonCup

