import Std
/-!
# Cup prefixes and consecutive gaps of the lower hull
Lean 4.24, Std only. See 相邻凸包间隙.md.

Board.from_hull formalizes the prefix replacement (6).
Board.labels proves both integer-label inequalities for each pair of ordered
points, given their hull/gap indices. The assumptions are listed in Board,
Longest, L, T, R. Inputs include the common-endpoint convexity bound and
the bound on cups from the first vertex. The geometric projection and the
subsequent counting of codes are separate arguments in the written notes.
-/

namespace AdjacentGaps

/-- First and last neighbors are retained so that both ends can be changed. -/
inductive Path (s : Nat → Nat → Int) (x : Nat) : Nat → Nat → Nat → Nat → Prop where
  | edge {y} : x < y → Path s x y x y 1
  | snoc {a u v w n} : Path s x a u v n → v < w → s u v < s v w →
      Path s x a v w (n+1)

namespace Path
variable {s : Nat → Nat → Int} {x a u v y n w z b t r : Nat}

theorem points (p : Path s x a u y n) :
    x < a ∧ a ≤ y ∧ x ≤ u ∧ u < y ∧ 1 ≤ n := by
  induction p with
  | edge => omega
  | snoc => omega

theorem discard (p : Path s x a u y n) :
    (n = 1 ∧ u = x ∧ a = y) ∨ (∃ v d, Path s x a v u d ∧ s v u < s u y ∧ n = d+1) := by
  cases p with
  | edge => left; exact ⟨rfl,rfl,rfl⟩
  | snoc q _ e => right; exact ⟨_,_,q,e,rfl⟩

theorem front (p : Path s x a u y n) (lt : z < x) (less : s z x < s x a) :
    Path s z x u y (n+1) := by
  induction p with
  | edge f => exact (Path.edge lt).snoc f less
  | snoc _ h e ih => exact ih.snoc h e

theorem append (p : Path s x a u y n) (q : Path s y b v w r)
    (cond : s u y < s y b) : Path s x a v w (n+r) := by
  induction q with
  | edge f => exact p.snoc f cond
  | snoc _ h e ih => exact ih.snoc h e

/-- Swap only the starting point of a path of length at least two. -/
theorem swap (p : Path s x a u y n) (lt : z < x) (two : 2 ≤ n)
    (keep : ∀ f g, x < f → f ≤ u → f < g → g ≤ y → s x f < s f g → s z f < s f g) :
    Path s z a u y n := by
  induction p with
  | edge => omega
  | @snoc w v y d q h e ih =>
    have qp := q.points
    rcases q.discard with ⟨rfl,rfl,rfl⟩ | ⟨j,m,f,_,dm⟩
    · exact (Path.edge (by omega)).snoc h (keep a y (by omega) (by omega) h (by omega) e)
    · have fp := f.points
      have K := ih (by omega) (fun i j h1 h2 h3 h4 h5 => keep i j h1 (by omega) h3 (by omega) h5)
      exact K.snoc h e
end Path

def down (s : Nat → Nat → Int) (x y : Nat) : Int := -s x y

/-- A certificate of the endpoint maxima, with singleton length zero. -/
structure Longest (s : Nat → Nat → Int) (U : Nat → Nat → Nat) (last : Nat) : Prop where
  diag : ∀ i, i ≤ last → U i i = 0
  get : ∀ {x y}, x < y → y ≤ last → ∃ a v, Path s x a v y (U x y)
  best : ∀ {x y a v n}, y ≤ last → Path s x a v y n → n ≤ U x y

end AdjacentGaps

namespace AdjacentGaps

/-- Ordered points 0,...,H m with hull vertices H 0,...,H m.
The slope comparisons, support property, upper bound on cups through H 0,
and common-endpoint convexity bound are geometric inputs. -/
structure Board where
  s : Nat → Nat → Int
  U : Nat → Nat → Nat
  D : Nat → Nat → Nat
  H : Nat → Nat
  m : Nat
  k : Nat
  size : m < k
  first : H 1 = H 0 + 1
  step : ∀ {i j}, i < j → j ≤ m → H i < H j
  cups : Longest s U (H m)
  caps : Longest (down s) D (H m)
  sum : ∀ {x y}, x ≤ y → y ≤ H m → U x y + D x y ≤ k
  bound : ∀ {y}, H 0 ≤ y → y ≤ H m → U (H 0) y ≤ m
  support : ∀ {x i y}, i ≤ m → x < H i → H i < y → y ≤ H m → s x (H i) < s (H i) y
  between : ∀ {x y z}, x < y → y < z → z ≤ H m →
    (s x y < s x z ∧ s x z < s y z) ∨ (s y z < s x z ∧ s x z < s x y)

namespace Board
variable (P : Board)

def B (y : Nat) := P.U (P.H 0) y
def gap (i y : Nat) := 1 ≤ i ∧ i < P.m ∧ P.H i < y ∧ y < P.H (i+1)
def row (i x : Nat) := (i ≤ P.m ∧ x = P.H i) ∨ P.gap i x

/-- The three additional local conditions of the theorem. -/
def L := ∀ {i y z}, P.gap i y → y < z → z ≤ P.H (i+1) →
  P.s (P.H (i-1)) y < P.s y z
def T := ∀ {i x y z}, P.gap i x → P.gap i y → x < y → y < z →
  z ≤ P.H (min (i+2) P.m) → P.s y z < P.s x y → P.s y z < P.s (P.H i) y
def R := ∀ {i x y}, P.gap i x → P.gap i y → x < y →
  P.s y (P.H (P.B y)) < P.s x y

variable {P} {x y z a v i j r : Nat}

theorem mono (P : Board) (lo : i ≤ j) (hi : j ≤ P.m) : P.H i ≤ P.H j := by
  rcases Nat.eq_or_lt_of_le lo with h | h
  · subst j
    exact Nat.le_refl _
  · exact Nat.le_of_lt (P.step h hi)

theorem via (P : Board) (a : x ≤ P.H i) (b : P.H i ≤ y) (e : i ≤ P.m)
    (t : y ≤ P.H P.m) : P.U x (P.H i) + P.U (P.H i) y ≤ P.U x y := by
  rcases Nat.eq_or_lt_of_le a with h | h
  · subst x
    rw [P.cups.diag _ (by omega),Nat.zero_add]
    exact Nat.le_refl _
  rcases Nat.eq_or_lt_of_le b with f | f
  · subst y
    rw [P.cups.diag _ t,Nat.add_zero]
    exact Nat.le_refl _
  obtain ⟨_,_,p⟩ := P.cups.get h (by omega)
  obtain ⟨_,_,q⟩ := P.cups.get f t
  have := p.points
  have := q.points
  exact P.cups.best t (p.append q (P.support e (by omega) (by omega) (by omega)))

theorem segment (P : Board) (a : i ≤ j) (b : j ≤ P.m) :
    j ≤ i + P.U (P.H i) (P.H j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases t : i ≤ j
    · have jp : j ≤ P.m := by omega
      have step : P.H j < P.H (j+1) := P.step (Nat.lt_succ_self j) b
      have m := P.mono b (Nat.le_refl P.m)
      have := P.cups.best m (Path.edge step)
      have := P.via (P.mono t jp) (Nat.le_of_lt step) jp m
      have := ih t jp
      omega
    · omega

theorem hb (P : Board) (w : i ≤ P.m) : P.B (P.H i) = i := by
  have := P.via (P.mono (Nat.zero_le i) w) (P.mono w (Nat.le_refl P.m)) w (Nat.le_refl _)
  have := P.segment (Nat.zero_le i) w
  have := P.segment w (Nat.le_refl P.m)
  have := P.bound (P.mono (Nat.zero_le P.m) (Nat.le_refl _)) (Nat.le_refl _)
  unfold B
  omega

theorem extent (g : P.gap i y) : P.H 0 < y ∧ y < P.H P.m ∧ i+1 ≤ P.B y ∧ P.B y ≤ P.m := by
  obtain ⟨e,h,u,v⟩ := g
  have := P.step (i:=0) (j:=i) (by omega) (by omega)
  have := P.mono (i:=i+1) (by omega) (Nat.le_refl _)
  have t := P.via (P.mono (Nat.zero_le i) (by omega)) (Nat.le_of_lt u) (by omega) (by omega)
  have := P.cups.best (by omega) (Path.edge u)
  have b := P.bound (y:=y) (by omega) (by omega)
  have l := P.hb (i:=i) (by omega)
  unfold B at *
  omega

theorem safe (l : P.L) (g : P.gap i y) (lt : y < z) (ez : z ≤ P.H P.m) :
    P.s (P.H (i-1)) y < P.s y z := by
  by_cases f : z ≤ P.H (i+1)
  · exact l g lt f
  have := l g g.2.2.2 (Nat.le_refl _)
  have := P.support (i:=i+1) (Nat.succ_le_of_lt g.2.1) g.2.2.2 (by omega) ez
  rcases P.between g.2.2.2 (Nat.lt_of_not_ge f) ez with h | h <;> omega

theorem gain (l : P.L) (g : P.gap i x) (h : x < y)
    (e : y ≤ P.H P.m) : i + P.U x y ≤ P.B y := by
  obtain ⟨a,v,q⟩ := P.cups.get h e
  have q0 := q.points
  have := g.1
  have := g.2.1
  have := g.2.2.1
  have step := P.step (i:=i-1) (j:=i) (by omega) (by omega)
  have d : P.H (i-1) < x := by omega
  have c := P.cups.best e (q.front d (safe l g (by omega) (by omega)))
  have := P.via (P.mono (Nat.zero_le (i-1)) (by omega)) (y:=y) (by omega) (by omega) e
  have := P.hb (i:=i-1) (by omega)
  unfold B at *
  omega

end Board
end AdjacentGaps

namespace AdjacentGaps.Board
variable {P : Board} {i x y z a u v n j : Nat}

def Limit (P : Board) (i : Nat) := ∀ ⦃x⦄, P.gap i x → i+2 ≤ P.m →
  P.s (P.H i) x < P.s x (P.H (i+2)) → P.B x ≤ i+1

/-- Reaching y in the current gap for the first time. The new path starts at
the previous hull vertex and preserves every legal continuation at y. -/
def Replaced (P : Board) (i u y n : Nat) := ∃ b v r, Path P.s (P.H i) b v y r ∧
  n ≤ i+r ∧ ∀ z, y < z → z ≤ P.H P.m → P.s u y < P.s y z → P.s v y < P.s y z

theorem prior (p : Path P.s (P.H 0) a u y n) (e : y ≤ P.H P.m) :
    n ≤ P.B u + 1 := by
  have h := p.points
  rcases p.discard with ⟨t,_,_⟩ | ⟨v,d,q,_,t⟩
  · omega
  · have := P.cups.best (by omega) q
    unfold B
    omega

theorem early (l : P.L) (g : P.gap (i+1) y) (p : Path P.s (P.H 0) a u y n)
    (e : P.s u y ≤ P.s (P.H i) y) :
    n ≤ i+2 ∧ P.Replaced i u y n := by
  have facts := extent g
  have ie := g.2.1
  have lt := g.2.2.2
  have m := P.mono (i:=i+2) (by omega) (Nat.le_refl _)
  have L : ∀ z, y < z → z ≤ P.H P.m → P.s (P.H i) y < P.s y z :=
    fun _ yz ez => safe l g yz ez
  have b := P.hb (i:=i+2) (by omega)
  have t := P.cups.best m (p.snoc lt (Int.lt_of_le_of_lt e (L _ lt m)))
  unfold B at b
  have lty : P.H i < y := Nat.lt_trans (P.step (by omega) (by omega)) g.2.2.1
  exact ⟨by omega,_,_,_,Path.edge lty,by omega,fun z f d _ => L z f d⟩

theorem entry (l : P.L) (prev : P.Limit i) (g : P.gap (i+1) y)
    (p : Path P.s (P.H 0) a u y n) (start : u ≤ P.H (i+1)) :
    n ≤ i+2 ∧ P.Replaced i u y n := by
  have ie := g.2.1
  have ⟨ey,ey',_⟩ := extent g
  have ep := p.points
  have hi : i+2 ≤ P.m := by omega
  have step := P.step (i:=i) (j:=i+1) (by omega) (by omega)
  have pre := prior p (by omega)
  rcases Nat.eq_or_lt_of_le start with f | f
  · subst u
    have := P.hb (i:=i+1) (by omega)
    have h := P.support (by omega) step g.2.2.1 (by omega)
    exact ⟨by omega,_,_,_,(Path.edge step).snoc g.2.2.1 h,by omega,fun _ _ _ r => r⟩
  by_cases h : P.s u y ≤ P.s (P.H i) y
  · exact early l g p h
  have low : P.H i < u := by
    rcases Nat.lt_trichotomy (P.H i) u with s | s | s
    · exact s
    · subst u
      exact False.elim (h (Int.le_refl _))
    · have := P.support (by omega) s (Nat.lt_trans step g.2.2.1) (by omega)
      rcases P.between s (Nat.lt_trans step g.2.2.1) (by omega) with r | r <;> omega
  have uv : u < y := ep.2.2.2.1
  have l1 : P.s (P.H i) u < P.s (P.H i) y := by
    rcases P.between low uv (by omega) with r | r <;> omega
  have l2 : P.s (P.H i) y < P.s y (P.H (i+2)) := l g g.2.2.2 (Nat.le_refl _)
  have l3 : P.s (P.H i) u < P.s u (P.H (i+2)) := by
    have m := P.mono hi (Nat.le_refl _)
    have b := g.2.2.2
    have hy : y < P.H (i+2) := b
    rcases P.between (Nat.lt_trans low uv) hy m with r | r <;>
      rcases P.between low (Nat.lt_trans uv hy) m with w | w <;> omega
  have nz : i ≠ 0 := by
    intro iz
    subst i
    change u < P.H 1 at f
    have z := P.first
    omega
  have := prev ⟨by omega,by omega,low,f⟩ hi l3
  exact ⟨by omega,_,_,_,(Path.edge low).snoc uv (by omega),by omega,fun _ _ _ w => w⟩
end AdjacentGaps.Board

namespace AdjacentGaps.Board
variable {P : Board} {i j x y z a u n : Nat}

theorem limit (l : P.L) (t : P.T) (i : Nat) : P.Limit i := by
  induction i with
  | zero =>
    intro x g
    have := g.1
    omega
  | succ i ih =>
    intro y g h py
    have ey := extent g
    obtain ⟨a,u,p⟩ := P.cups.get ey.1 (Nat.le_of_lt ey.2.1)
    have hp := p.points
    by_cases z : u ≤ P.H (i+1)
    · exact (entry l ih g p z).1
    have un : P.gap (i+1) u := ⟨by omega,g.2.1,by omega,
      Nat.lt_trans hp.2.2.2.1 g.2.2.2⟩
    have lt : y < P.H (i+1+2) :=
      Nat.lt_trans g.2.2.2 (P.step (by omega) h)
    have m := P.mono h (Nat.le_refl _)
    have next : P.s u y < P.s y (P.H (i+1+2)) := by
      have bd : P.H (i+1+2) ≤ P.H (min (i+1+2) P.m) := by
        rw [Nat.min_eq_left h]
        exact Nat.le_refl _
      have := t un g hp.2.2.2.1 lt bd
      rcases P.between hp.2.2.2.1 lt m with e | e <;> omega
    have := P.cups.best m (p.snoc lt next)
    have := P.hb h
    unfold B at *
    omega

theorem replace (l : P.L) (t : P.T) (p : Path P.s (P.H 0) a u y n)
    (g : P.gap (i+1) y) : P.Replaced i u y n := by
  induction p with
  | edge r =>
    have m := g.2.1
    exact (entry l (limit l t i) g (Path.edge r) (P.mono (by omega) (by omega))).2
  | @snoc v u y n q lt turn ih =>
    by_cases z : u ≤ P.H (i+1)
    · exact (entry l (limit l t i) g (q.snoc lt turn) z).2
    have un : P.gap (i+1) u := ⟨by omega,g.2.1,by omega,Nat.lt_trans lt g.2.2.2⟩
    obtain ⟨_,_,_,p,b,e⟩ := ih un
    exact ⟨_,_,_,p.snoc lt (e y lt (Nat.le_of_lt (extent g).2.1) turn),
           by omega, fun _ _ _ nz => nz⟩

theorem from_hull (l : P.L) (t : P.T) (g : P.gap j y) (d : i < j) :
    P.B y = i + P.U (P.H i) y := by
  cases j with
  | zero => omega
  | succ j =>
    have jn := g.2.1
    have ey := extent g
    obtain ⟨a,u,p⟩ := P.cups.get ey.1 (Nat.le_of_lt ey.2.1)
    obtain ⟨_,_,_,q,h,_⟩ := replace l t p g
    have e := P.cups.best (Nat.le_of_lt ey.2.1) q
    have s := P.segment (i:=i) (j:=j) (by omega) (by omega)
    have a1 : P.H i ≤ P.H j := P.mono (by omega) (by omega)
    have a2 : P.H j < y := Nat.lt_trans (P.step (by omega) (by omega)) g.2.2.1
    have := P.via a1 (Nat.le_of_lt a2) (by omega) (Nat.le_of_lt ey.2.1)
    have := P.via (P.mono (Nat.zero_le i) (by omega)) (y:=y) (by omega) (by omega)
                  (Nat.le_of_lt ey.2.1)
    have := P.hb (i:=i) (by omega)
    unfold B at *
    omega
end AdjacentGaps.Board

namespace AdjacentGaps.Board
variable {P : Board} {i j x y z a u n : Nat}

theorem end_bound (v : P.row i x) :
    i ≤ P.m ∧ P.H i ≤ x ∧ x ≤ P.H P.m ∧ ∀ e, i < e → e ≤ P.m → x < P.H e := by
  rcases v with ⟨m,rfl⟩ | g
  · exact ⟨m,Nat.le_refl _,P.mono m (Nat.le_refl _),fun _ a b => P.step a b⟩
  · have f := extent g
    exact ⟨Nat.le_of_lt g.2.1,Nat.le_of_lt g.2.2.1,Nat.le_of_lt f.2.1,
           fun _ a b => Nat.lt_of_lt_of_le g.2.2.2 (P.mono a b)⟩

theorem lower (l : P.L) (v : P.row i x) (xy : x ≤ y) (ym : y ≤ P.H P.m) :
    i + P.U x y ≤ P.B y := by
  rcases v with ⟨m,rfl⟩ | g
  · have := P.via (P.mono (Nat.zero_le i) m) xy m ym
    have := P.hb m
    unfold B at *
    omega
  rcases Nat.eq_or_lt_of_le xy with e | e
  · subst y
    have := extent g
    have := P.cups.diag x ym
    omega
  exact gain l g e ym

theorem to_hull (v : P.row i x) (xj : x ≤ P.H j) (m : j ≤ P.m) :
    j ≤ i + P.U x (P.H j) := by
  rcases v with ⟨hi,rfl⟩ | g
  · have ij : i ≤ j := by
      apply Classical.byContradiction
      intro hn
      have t := Nat.gt_of_not_le hn
      have := P.step t hi
      omega
    exact P.segment ij m
  have h := (end_bound (Or.inr g : P.row i x))
  have ij : i < j := by
    apply Classical.byContradiction
    intro hn
    have t := Nat.le_of_not_gt hn
    have := P.mono t h.1
    have := g.2.2.1
    omega
  have f := P.mono (i:=i+1) (by omega) m
  have b := P.mono m (Nat.le_refl _)
  have := P.via (Nat.le_of_lt g.2.2.2) f (by omega) b
  have := P.segment (i:=i+1) (by omega) m
  have := P.cups.best (by omega) (Path.edge g.2.2.2)
  omega

theorem distant (l : P.L) (t : P.T) (v : P.row i x) (g : P.gap j y) (ij : i+2 ≤ j) :
    P.B y ≤ i + P.U x y := by
  have e := end_bound v
  have := g.2.1
  have xp : x < P.H (i+1) := e.2.2.2 _ (by omega) (by omega)
  have py : P.H (i+1) < y := Nat.lt_trans (P.step (by omega) (by omega)) g.2.2.1
  have em := extent g
  have := P.cups.best (by omega) (Path.edge xp)
  have := P.via (Nat.le_of_lt xp) (Nat.le_of_lt py) (by omega) (Nat.le_of_lt (extent g).2.1)
  have := from_hull (i:=i+1) l t g (by omega)
  omega

theorem extend_right (r : P.R) (v : P.row i x) (g : P.gap j y)
    (q : Path (down P.s) x a u y n) (gu : P.gap j u) :
    n + 1 + P.B y ≤ P.k + i := by
  have ep := q.points
  have b := extent g
  have yb : y < P.H (P.B y) := Nat.lt_of_lt_of_le g.2.2.2 (P.mono b.2.2.1 b.2.2.2)
  have cap : down P.s u y < down P.s y (P.H (P.B y)) := by
    have := r gu g ep.2.2.2.1
    unfold down
    omega
  have e := P.mono b.2.2.2 (Nat.le_refl _)
  have := P.caps.best e (q.snoc yb cap)
  have := to_hull v (by omega) b.2.2.2
  have := P.sum (x:=x) (by omega) e
  omega
end AdjacentGaps.Board

namespace AdjacentGaps.Board
variable {P : Board} {i j x y z a u n : Nat}

theorem swap_left (t : P.T) (v : P.row i x) (g : P.gap (i+1) y)
    (q : Path (down P.s) x a u y n) (two : 2 ≤ n) (out : u ≤ P.H (i+1)) :
    n ≤ P.D (P.H i) y := by
  have ey := extent g
  rcases v with ⟨_,rfl⟩ | gx
  · exact P.caps.best (Nat.le_of_lt ey.2.1) q
  have ne : u ≠ P.H (i+1) := by
    intro he
    subst u
    rcases q.discard with ⟨e,_⟩ | ⟨w,_,p,cap,_⟩
    · omega
    · have f := p.points
      have := P.support (Nat.le_of_lt g.2.1) f.2.2.2.1 g.2.2.1 (Nat.le_of_lt ey.2.1)
      unfold down at cap
      omega
  apply P.caps.best (Nat.le_of_lt ey.2.1) (a:=a) (v:=u)
  apply q.swap gx.2.2.1 two
  intro f z xf fu fz zy neg
  have := gx.2.2.1
  have gf : P.gap i f := ⟨gx.1,gx.2.1,by omega,by omega⟩
  have hi : i+2 ≤ P.m := Nat.succ_le_of_lt g.2.1
  have h : z ≤ P.H (min (i+2) P.m) := by
    rw [Nat.min_eq_left hi]
    exact Nat.le_trans zy (Nat.le_of_lt g.2.2.2)
  unfold down at neg ⊢
  have := t gx gf xf fz h (by omega)
  omega

theorem upper_gap (l : P.L) (t : P.T) (r : P.R) (v : P.row i x)
    (g : P.gap j y) (xy : x ≤ y) : P.D x y + P.B y ≤ P.k + i := by
  have ey := extent g
  have yn := Nat.le_of_lt ey.2.1
  have := P.size
  have := P.sum xy yn
  have e := end_bound v
  by_cases far : i+2 ≤ j
  · have := distant l t v g far
    omega
  by_cases few : P.D x y ≤ 1
  · omega
  have lt : x < y := by
    rcases Nat.eq_or_lt_of_le xy with h | h
    · subst x
      have := P.caps.diag y yn
      omega
    · exact h
  obtain ⟨a,u,q⟩ := P.caps.get lt yn
  have ep := q.points
  by_cases after : P.H j < u
  · have gu : P.gap j u := ⟨g.1,g.2.1,after,
        Nat.lt_trans ep.2.2.2.1 g.2.2.2⟩
    have := extend_right r v g q gu
    omega
  have il : i < j := by
    by_cases lj : j ≤ i
    · have := P.mono lj e.1
      rcases q.discard with ⟨w,_⟩ | ⟨_,_,p,_,_⟩
      · omega
      · have := p.points
        omega
    · omega
  have b := from_hull l t g il
  have := P.sum (x:=P.H i) (by omega) yn
  have je : j = i+1 := by omega
  subst j
  have := swap_left t v g q (by omega) (by omega)
  omega

/-- For any two points tagged by their hull index or their gap to its right,
the explicit potentials A(x)=i, B(y)=U(H 0,y) satisfy the integer-label bounds. -/
theorem labels (l : P.L) (t : P.T) (r : P.R) (v : P.row i x)
    (w : P.row j y) (xy : x ≤ y) :
    i + P.U x y ≤ P.B y ∧ P.D x y + P.B y ≤ P.k + i := by
  have e := end_bound w
  refine ⟨lower l v xy e.2.2.1,?_⟩
  rcases w with ⟨m,rfl⟩ | g
  · have := P.hb m
    have := to_hull v xy m
    have := P.sum xy e.2.2.1
    omega
  exact upper_gap l t r v g xy

#print axioms from_hull
#print axioms labels
end AdjacentGaps.Board

