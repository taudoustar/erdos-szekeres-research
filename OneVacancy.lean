import PrefixETV
/-
One missing label in the three-layer Erdos-Tuza-Valtr problem.
Lean 4.24.0, standard library only. All chain lengths in the code count edges.
See 前段只缺一点.md for hypotheses, geometric interpretation and sharpness.
Theorems Gap.World.marked_bound and Gap.World.one_gap are at the end.
-/

/- 1. Global ranks and forced edges -/
open PrefixETV
noncomputable section
namespace Gap

/-- Indices [0,L) form the initial interval. Lengths in the code count edges. -/
structure World where
  z : Sign
  N : Nat
  L : Nat
  h : Nat
  d : Nat
  ln : L ≤ N
  ph : 2 ≤ h
  pd : 2 ≤ d
  hat : Short (PrefixETV.flip z) 0 N d
  cup : Short z 0 N h
  cut : Short z 0 L (h-1)
  sep : Separate z N h d
  trans : ∀ ⦃a b c e⦄, a < b → b < c → c < e → e < N →
    z a b c = true → z b c e = true → z a b e = true

namespace World
variable (W : World) {a b c e x y r i j k : Nat}

abbrev C := col W.z W.N W.d
abbrev t := tag W.z W.N W.d (W.h+1) 0
def U (a b : Nat) := mx (fun r => ∃ x y, Walk W.z x y a b r) W.h
def Later (a : Nat) := W.L ≤ a ∧ a < W.N

theorem cb (ab : a < b) (bn : b < W.N) : 1 ≤ W.C a b ∧ W.C a b ≤ W.d :=
  col_bounds ab bn (by have := W.pd; omega)

theorem ub (ab : a < b) : 1 ≤ W.U a b ∧ W.U a b ≤ W.h :=
  ⟨le_mx (by have := W.ph; omega) ⟨a,b,.one ab⟩,mx_le _ _⟩

theorem uget (ab : a < b) : ∃ x y, Walk W.z x y a b (W.U a b) :=
  mx_get (W.ub ab).1

theorem ule (w : Walk W.z x y a b r) (bn : b < W.N) : r ≤ W.U a b :=
  le_mx (W.cup w (Nat.zero_le _) bn) ⟨x,y,w⟩

theorem rise (ab : a < b) (bc : b < c) (cn : c < W.N)
    (turn : W.z a b c = true) : W.U a b < W.U b c := by
  obtain ⟨_,_,w⟩ := W.uget ab
  exact W.ule (w.more bc turn) cn

theorem pos (ab : a < b) (bc : b < c) (cn : c < W.N)
    (le : W.C a b ≤ W.C b c) : W.z a b c = true :=
  mono_turn W.hat (Nat.zero_le _) ab bc cn le

theorem neg (ab : a < b) (bc : b < c) (cn : c < W.N)
    (le : W.U b c ≤ W.U a b) : PrefixETV.flip W.z a b c = true := by
  unfold PrefixETV.flip
  cases tt : W.z a b c with
  | false => rfl
  | true => exact False.elim (Nat.not_lt_of_ge le (W.rise ab bc cn tt))

theorem replace_last (w : Walk W.z x y a b r) (bc : b < c) (cn : c < W.N)
    (turn : W.z a b c = true) : r ≤ W.U a c := by
  cases w with
  | one ab => exact (W.ub (Nat.lt_trans ab bc)).1
  | more w ab t =>
    exact W.ule (w.more (Nat.lt_trans ab bc)
      (W.trans w.order.2.2.1 ab bc cn t turn)) cn

theorem skip (ab : a < b) (bc : b < c) (cn : c < W.N)
    (turn : W.z a b c = true) : W.U a b ≤ W.U a c := by
  obtain ⟨_,_,w⟩ := W.uget ab
  exact W.replace_last w bc cn turn

theorem tags (x : Nat) : Good W.d (W.h+1) (W.t x) := valid_tag (by omega)

theorem early (xl : x < W.L) : Good W.d W.h (W.t x) := by
  have ph := W.ph
  refine ⟨?_, (W.tags x).2⟩
  intro i pi id
  have t0 := (W.tags x).1 i pi id
  by_cases high : W.h < W.t x i
  · obtain ⟨a,b,c,w,_,_⟩ := get_last (show W.t x i = W.h+1 by omega) (by omega)
    have := W.cut w (Nat.zero_le _) xl
    omega
  · omega

theorem bounds (ab : a < b) (bn : b < W.N) :
    W.t a (W.C a b) ≤ W.U a b ∧ W.U a b < W.t b (W.C a b) := by
  constructor
  · obtain ⟨_,_,w,_⟩ := extend_last (h:=W.h+1) W.hat (Nat.le_refl _)
      (Nat.zero_le _) ab bn rfl (Nat.le_refl _)
    exact W.ule w bn
  · obtain ⟨x,y,w⟩ := W.uget ab
    exact Nat.lt_succ_of_le (le_mx (by have := (W.ub ab).2; omega)
      ⟨x,y,a,w,Nat.zero_le _,Nat.le_refl _⟩)

theorem diff (ab : a < b) (bn : b < W.N) : Diff W.d (W.t a) (W.t b) :=
  ⟨W.C a b,(W.cb ab bn).1,(W.cb ab bn).2,
    Nat.ne_of_lt (Nat.lt_of_le_of_lt (W.bounds ab bn).1 (W.bounds ab bn).2)⟩

def At (x : Nat) (f : Row) :=
  x < W.L ∧ ∀ i, 1 ≤ i → i ≤ W.d → W.t x i = f i

def Has (f : Row) := ∃ x, W.At x f

open Classical in
def pt (f : Row) : Nat := if q : W.Has f then Classical.choose q else 0

variable {W} {f g : Row}
theorem Has.atPt (q : W.Has f) : W.At (W.pt f) f := by
  unfold pt
  rw [dif_pos q]
  exact Classical.choose_spec q

theorem Has.lt (q : W.Has f) : W.pt f < W.L := q.atPt.1
theorem Has.bn (q : W.Has f) : W.pt f < W.N := Nat.lt_of_lt_of_le q.lt W.ln
theorem Has.before (q : W.Has f) (a0 : W.L ≤ a) : W.pt f < a :=
  Nat.lt_of_lt_of_le q.lt a0

theorem Has.val (q : W.Has f) (pi : 1 ≤ i) (id : i ≤ W.d) :
    W.t (W.pt f) i = f i := q.atPt.2 i pi id

theorem Has.move (q : W.Has f) (eq : ∀ i, 1 ≤ i → i ≤ W.d → f i = g i) : W.Has g :=
  ⟨_,q.lt,fun i pi id => (q.val pi id).trans (eq i pi id)⟩

theorem Has.eqPt (q : W.Has f) (v : W.Has g)
    (eq : ∀ i, 1 ≤ i → i ≤ W.d → f i = g i) : W.pt f = W.pt g := by
  rcases Nat.lt_trichotomy (W.pt f) (W.pt g) with u | u | u
  · obtain ⟨i,pi,id,ne⟩ := W.diff u v.bn
    exact False.elim (ne (by rw [q.val pi id,v.val pi id,eq i pi id]))
  · exact u
  · obtain ⟨i,pi,id,ne⟩ := W.diff u q.bn
    exact False.elim (ne (by rw [q.val pi id,v.val pi id,eq i pi id]))

theorem Has.ltPt (q : W.Has f) (v : W.Has g)
    (pi : 1 ≤ i) (id : i ≤ W.d) (inc : f i < g i)
    (le : ∀ j, 1 ≤ j → j ≤ W.d → f j ≤ g j) : W.pt f < W.pt g := by
  rcases Nat.lt_trichotomy (W.pt f) (W.pt g) with u | u | u
  · exact u
  · have e := q.val pi id
    rw [u,v.val pi id] at e
    omega
  · obtain ⟨pj,jd⟩ := W.cb u q.bn
    have b := W.bounds u q.bn
    rw [q.val pj jd,v.val pj jd] at b
    have := le _ pj jd
    omega

theorem Has.edge (q : W.Has f) (v : W.Has g) (ab : W.pt f < W.pt g) :
    1 ≤ W.C (W.pt f) (W.pt g) ∧ W.C (W.pt f) (W.pt g) ≤ W.d ∧
    f (W.C (W.pt f) (W.pt g)) ≤ W.U (W.pt f) (W.pt g) ∧
    W.U (W.pt f) (W.pt g) < g (W.C (W.pt f) (W.pt g)) := by
  obtain ⟨pj,jd⟩ := W.cb ab v.bn
  have b := W.bounds ab v.bn
  rw [q.val pj jd,v.val pj jd] at b
  exact ⟨pj,jd,b⟩

theorem Has.axis (q : W.Has f) (v : W.Has g)
    (pi : 1 ≤ i) (id : i ≤ W.d) (inc : f i < g i)
    (eq : ∀ j, 1 ≤ j → j ≤ W.d → j ≠ i → f j = g j) :
    W.pt f < W.pt g ∧ W.C (W.pt f) (W.pt g) = i ∧
    f i ≤ W.U (W.pt f) (W.pt g) ∧ W.U (W.pt f) (W.pt g) < g i := by
  have u := q.ltPt v pi id inc (by
    intro j pj jd
    by_cases e : j = i
    · subst j; omega
    · exact Nat.le_of_eq (eq j pj jd e))
  obtain ⟨p,s,l,r⟩ := q.edge v u
  have c : W.C (W.pt f) (W.pt g) = i := by
    apply Classical.byContradiction
    intro ne
    have := eq _ p s ne
    omega
  rw [c] at l r
  exact ⟨u,c,l,r⟩

end World
end Gap
end

/- 2. Cup and cap concatenation -/
open PrefixETV
noncomputable section
namespace Gap.World
variable {W : World} {a b c e x y r i j k : Nat} {f g : Row}

/-- Cup and cap segments, including the zero-edge case. The last parameter
bounds C from above for cups, U from below for caps. -/
def Up (W : World) (a b r k : Nat) :=
  (a = b ∧ r = 0) ∨ ∃ x y, Walk W.z a x y b r ∧ W.C y b ≤ k

def Down (W : World) (a b r k : Nat) :=
  (a = b ∧ r = 0) ∨ ∃ x y, Walk (PrefixETV.flip W.z) a x y b r ∧ k ≤ W.U y b

theorem up_zero (a k : Nat) : W.Up a a 0 k := .inl ⟨rfl,rfl⟩
theorem down_zero (a k : Nat) : W.Down a a 0 k := .inl ⟨rfl,rfl⟩

theorem Up.walk (w : W.Up a b r k) (pr : 1 ≤ r) : ∃ x y, Walk W.z a x y b r := by
  rcases w with h|⟨x,y,w,_⟩
  · omega
  · exact ⟨_,_,w⟩

theorem Down.walk (w : W.Down a b r k) (pr : 1 ≤ r) :
    ∃ x y, Walk (PrefixETV.flip W.z) a x y b r := by
  rcases w with h|⟨x,y,w,_⟩
  · omega
  · exact ⟨_,_,w⟩

theorem Up.add (w : W.Up a b r k) (bc : b < c) (cn : c < W.N)
    (le : k ≤ W.C b c) : ∃ x, Walk W.z a x b c (r+1) := by
  rcases w with ⟨rfl,rfl⟩|⟨x,y,w,h⟩
  · exact ⟨_,.one bc⟩
  · exact ⟨x,w.more bc (W.pos w.order.2.2.1 bc cn (Nat.le_trans h le))⟩

theorem Down.add (w : W.Down a b r k) (bc : b < c) (cn : c < W.N)
    (le : W.U b c ≤ k) : ∃ x, Walk (PrefixETV.flip W.z) a x b c (r+1) := by
  rcases w with ⟨rfl,rfl⟩|⟨x,y,w,h⟩
  · exact ⟨_,.one bc⟩
  · exact ⟨x,w.more bc (W.neg w.order.2.2.1 bc cn (Nat.le_trans le h))⟩

theorem Up.next (w : W.Up a b r k) (bc : b < c) (cn : c < W.N)
    (le : k ≤ W.C b c) (ub : W.C b c ≤ j) : W.Up a c (r+1) j := by
  obtain ⟨x,p⟩ := w.add bc cn le
  exact .inr ⟨_,_,p,ub⟩

theorem Down.next (w : W.Down a b r k) (bc : b < c) (cn : c < W.N)
    (le : W.U b c ≤ k) (lb : j ≤ W.U b c) : W.Down a c (r+1) j := by
  obtain ⟨x,p⟩ := w.add bc cn le
  exact .inr ⟨_,_,p,lb⟩

theorem Up.clash (w : W.Up a b W.h i) (v : W.Down a b W.d j) (bn : b < W.N) :
    False := by
  obtain ⟨_,_,u⟩ := w.walk (by have := W.ph; omega)
  obtain ⟨_,_,t⟩ := v.walk (by have := W.pd; omega)
  exact W.sep u t bn

theorem Up.endLow (w : W.Up a b W.h i) (v : W.Down a c (W.d-1) j)
    (cb : c < b) (bn : b < W.N) : j < W.U c b := by
  have pd := W.pd
  by_cases big : j < W.U c b
  · exact big
  · have s := v.next cb bn (by omega) (Nat.zero_le _)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ W.d)] at s
    exact False.elim (w.clash s bn)

/-- A d-point cap in the entire suffix, specified by both ends. -/
structure Long (W : World) (a b : Nat) : Prop where
  la : W.L ≤ a
  bn : b < W.N
  path : ∃ x y, Walk (PrefixETV.flip W.z) a x y b (W.d-1)

def Start (W : World) (a : Nat) := ∃ b, W.Long a b

theorem Long.lt (p : W.Long a b) : a < b := by
  obtain ⟨_,_,w⟩ := p.path
  have := w.order
  omega

theorem Long.start (p : W.Long a b) : W.Start a := ⟨b,p⟩
theorem Long.first (p : W.Long a b) : W.Later a :=
  ⟨p.la,Nat.lt_trans p.lt p.bn⟩
theorem Long.last (p : W.Long a b) : W.Later b :=
  ⟨Nat.le_trans p.la (Nat.le_of_lt p.lt),p.bn⟩

theorem Start.later (s : W.Start a) : W.Later a := by
  obtain ⟨_,p⟩ := s
  exact p.first

theorem Start.low (s : W.Start a) (high : W.t a W.d = W.h+1) :
    W.t a (W.d-1) ≤ W.h := by
  obtain ⟨b,p⟩ := s
  obtain ⟨x,y,w⟩ := p.path
  have ax := w.order.1
  have xn := Nat.lt_of_le_of_lt w.order.2.1 p.bn
  have l : W.d-1 ≤ W.C a x := le_mx (by omega) ⟨_,_,w,p.bn⟩
  have u := (W.bounds ax xn).1
  have v := (W.ub ax).2
  have top := (W.cb ax xn).2
  have ne : W.C a x ≠ W.d := by
    intro eq
    rw [eq] at u
    omega
  rw [show W.C a x = W.d-1 by omega] at u
  omega

theorem Long.push (p : W.Long a b) (ca : c < a) (h : W.h ≤ W.U c a) :
    ∃ x y, Walk (PrefixETV.flip W.z) c x y b W.d := by
  obtain ⟨x,y,w⟩ := p.path
  have ax := w.order.1
  have xn := Nat.lt_of_le_of_lt w.order.2.1 p.bn
  have q := w.front ca (W.neg ca ax xn (Nat.le_trans (W.ub ax).2 h))
  rw [Nat.sub_add_cancel (by have := W.pd; omega : 1 ≤ W.d)] at q
  exact ⟨_,_,q⟩

theorem Long.must (p : W.Long a b) (ca : c < a) (u : W.Up c b W.h i) :
    W.U c a < W.h := by
  by_cases small : W.U c a < W.h
  · exact small
  obtain ⟨_,_,s⟩ := p.push ca (by omega)
  obtain ⟨_,_,w⟩ := u.walk (by have := W.ph; omega)
  exact False.elim (W.sep w s p.bn)

theorem Long.red (p : W.Long a b) (ca : c < a) (h : W.h ≤ W.U c a) :
    W.C c a = W.d := by
  obtain ⟨x,y,w⟩ := p.path
  have ax := w.order.1
  have xn := Nat.lt_of_le_of_lt w.order.2.1 p.bn
  have q := w.front ca (W.neg ca ax xn (Nat.le_trans (W.ub ax).2 h))
  rw [Nat.sub_add_cancel (by have := W.pd; omega : 1 ≤ W.d)] at q
  exact Nat.le_antisymm (W.cb ca p.first.2).2 (le_mx (Nat.le_refl _) ⟨_,_,q,p.bn⟩)

theorem big_tag (ab : a < b) (bn : b < W.N) (h : W.h ≤ W.U a b) :
    W.t b W.d = W.h+1 := by
  obtain ⟨p,q⟩ := W.cb ab bn
  have u := (W.bounds ab bn).2
  have v := (W.tags b).2 _ _ p q (Nat.le_refl _)
  have := (W.tags b).1 W.d (by omega) (Nat.le_refl _)
  omega

theorem at_start (W : World) (ab : a < b) (bn : b < W.N)
    (ta : W.t a W.d = W.h+1) (tb : W.t b (W.d-1) ≤ W.h) :
    W.t a 1 < W.h ∧ W.U a b < W.h := by
  have pd := W.pd
  have co := W.cb ab bn
  have u := W.bounds ab bn
  have v := (W.ub ab).2
  have ne : W.C a b ≠ W.d := by
    intro h
    rw [h] at u
    omega
  have c := (W.tags b).2 _ (W.d-1) co.1 (by omega) (by omega)
  have l := (W.tags a).2 1 _ (by decide) co.1 co.2
  omega

end Gap.World
end

/- 3. The labels used by the proof -/
open PrefixETV
noncomputable section
namespace Gap.World
variable {W : World} {a b c e x y r i j k : Nat} {f g : Row}

/-- Three initial values (the third is repeated). -/
def flat (p q r : Nat) : Row := fun i => if i = 1 then p else if i = 2 then q else r

def step (W : World) (k j : Nat) : Row := fun i =>
  if i = 1 then 1 else if i = 2 then k else if i ≤ j then W.h-1 else W.h

abbrev H (W : World) (i : Nat) := flat i W.h W.h
abbrev B (W : World) (i : Nat) := flat i (W.h-1) (W.h-1)
abbrev D (W : World) (i : Nat) := flat i (W.h-1) W.h
abbrev Z (W : World) (i : Nat) := flat i (W.h-2) (W.h-1)
abbrev S (W : World) (j : Nat) := W.step (W.h-1) j
abbrev J (W : World) (j : Nat) := W.step (W.h-2) j

abbrev P (W : World) := W.pt (W.D 1)
abbrev Q (W : World) := W.pt (W.B 1)
abbrev A (W : World) := W.pt (W.H (W.h-1))
abbrev F (W : World) := W.pt (W.H 1)
abbrev T (W : World) := W.pt (W.H W.h)

inductive Key (W : World) : Row → Prop where
  | high {i} (p : 1 ≤ i) (q : i ≤ W.h) : W.Key (W.H i)
  | low {i} (p : 1 ≤ i) (q : i < W.h) : W.Key (W.B i)
  | mid {i} (p : 1 ≤ i) (q : i < W.h) : W.Key (W.D i)
  | stair {i} (p : 2 ≤ i) (q : i ≤ W.d) : W.Key (W.S i)
  | deep {i} (p : 1 ≤ i) (q : i ≤ W.h-2) : W.Key (W.Z i)
  | alt {i} (h : 3 ≤ W.h) (p : 2 ≤ i) (q : i ≤ W.d) : W.Key (W.J i)

/-- Among the indicated O(h+d) rows at most one label may be absent. -/
def Near (W : World) : Prop :=
  ∀ ⦃f g⦄, W.Key f → ¬ W.Has f → W.Key g → Diff W.d f g → W.Has g

def High (W : World) : Prop := ∀ i, 1 ≤ i → i ≤ W.h → W.Has (W.H i)
def Lower (W : World) : Prop := ∀ i, 1 ≤ i → i < W.h → W.Has (W.B i)
def Side (W : World) (k : Nat) : Prop := ∀ i, 2 ≤ i → i ≤ W.d → W.Has (W.step k i)

structure Main (W : World) : Prop where
  low : W.Lower
  mid : ∀ i, 1 ≤ i → i < W.h → W.Has (W.D i)
  side : W.Side (W.h-1)

structure Aux (W : World) : Prop where
  ph : 3 ≤ W.h
  deep : ∀ i, 1 ≤ i → i ≤ W.h-2 → W.Has (W.Z i)
  alt : W.Side (W.h-2)

theorem good_flat {p q s : Nat} (a : 1 ≤ p) (b : p ≤ q) (c : q ≤ s)
    (d : s ≤ W.h) : Good W.d W.h (flat p q s) := by
  constructor
  · intro i _ _
    unfold flat
    repeat' first | omega | split
  · intro i j _ _ _
    unfold flat
    repeat' first | omega | split

theorem good_step (a : 1 ≤ k) (b : k ≤ W.h-1) (j : Nat) :
    Good W.d W.h (W.step k j) := by
  constructor
  · intro i _ _
    unfold step
    repeat' first | omega | split
  · intro i v _ _ _
    unfold step
    repeat' first | omega | split

theorem Key.good (p : W.Key f) : Good W.d W.h f := by
  have := W.ph
  cases p with
  | high | low | mid | deep => exact good_flat (by omega) (by omega) (by omega) (by omega)
  | stair | alt => exact good_step (by omega) (by omega) _

theorem near_of_len (W : World) (len : box W.d W.h ≤ W.L+1) : W.Near := by
  intro f g kf mf kg fg
  apply Classical.byContradiction
  intro mg
  let l := List.range' 0 (W.L-0)
  have nod : (l.map W.t).Pairwise (Diff W.d) := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.pairwise_lt_range' 1)
    intro a b _ hb ab
    exact W.diff ab (Nat.lt_of_lt_of_le (in_range hb).2 W.ln)
  have away : ∀ u, ¬ W.Has u → ∀ v ∈ l.map W.t, Diff W.d u v := by
    intro u miss v mem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    apply Classical.byContradiction
    intro no
    exact miss ⟨a,(in_range ha).2,fun i pi id =>
      Classical.byContradiction fun ne => no ⟨i,pi,id,Ne.symm ne⟩⟩
  have count := count_grid W.d W.h (f :: g :: l.map W.t) (by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact kf.good
    rcases List.mem_cons.mp hv with rfl | hv
    · exact kg.good
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    exact W.early (in_range ha).2)
    (List.pairwise_cons.mpr ⟨by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact fg
      · exact away f mf v hv,
      List.pairwise_cons.mpr ⟨away g mg,nod⟩⟩)
  simp [l] at count
  omega

theorem Near.other (s : W.Near) (kf : W.Key f) (mf : ¬ W.Has f) (kg : W.Key g)
    (dif : f 2 ≠ g 2) : W.Has g := s kf mf kg ⟨2,by decide,W.pd,dif⟩

theorem Near.main (s : W.Near) (h : ¬ W.High) : W.Main := by
  unfold High at h
  simp only [Classical.not_forall] at h
  obtain ⟨i,pi,hi,no⟩ := h
  have high := Key.high (W:=W) pi hi
  have := W.ph
  constructor
  · intro j pj hj
    exact s.other high no (.low pj hj) (by simp [H,B,flat]; omega)
  · intro j pj hj
    exact s.other high no (.mid pj hj) (by simp [H,D,flat]; omega)
  · intro j pj jd
    exact s.other high no (.stair pj jd) (by simp [H,flat,step]; omega)

theorem Near.aux (s : W.Near) (kf : W.Key f) (mf : ¬ W.Has f)
    (v : f 2 ≥ W.h-1) (h : 3 ≤ W.h) : W.Aux := by
  refine ⟨h,?_,?_⟩
  · intro j pj jh
    exact s.other kf mf (.deep pj jh) (by simp [Z,flat]; omega)
  · intro j pj jd
    exact s.other kf mf (.alt h pj jd) (by simp [step]; omega)

theorem Near.other_high (s : W.Near) (p : 1 ≤ i) (q : i ≤ W.h)
    (mf : ¬ W.Has (W.H i)) (pj : 1 ≤ j) (qj : j ≤ W.h) (ne : i ≠ j) :
    W.Has (W.H j) :=
  s (.high p q) mf (.high pj qj) ⟨1,by decide,by have := W.pd; omega,by simpa [H,flat]⟩

theorem Main.p (m : W.Main) : W.Has (W.D 1) := m.mid 1 (by decide) (by have := W.ph; omega)
theorem Main.q (m : W.Main) : W.Has (W.B 1) := m.low 1 (by decide) (by have := W.ph; omega)
theorem High.first (t : W.High) : W.Has (W.H 1) := t 1 (by decide) (by have := W.ph; omega)
theorem High.pen (t : W.High) : W.Has (W.H (W.h-1)) := t _ (by have := W.ph; omega) (by omega)
theorem High.top (t : W.High) : W.Has (W.H W.h) := t _ (by have := W.ph; omega) (by omega)

end Gap.World
end

/- 4. Rows and descending paths -/
open PrefixETV
noncomputable section
namespace Gap.World
variable {W : World} {a b c e x y r i j k : Nat} {f g : Row}

theorem along {q s t : Nat} (ph : 1 ≤ t)
    (get : ∀ v, 1 ≤ v → v ≤ t → W.Has (flat v q s)) :
    W.Up (W.pt (flat 1 q s)) (W.pt (flat t q s)) (t-1) 1 := by
  have pd := W.pd
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases b : t = 0
    · subst t
      exact up_zero _ _
    have old := ih (by omega) (fun v x y => get v x (by omega))
    have a0 := get t (by omega) (by omega)
    have a1 := get (t+1) (by omega) (by omega)
    obtain ⟨ab,eq,_⟩ := a0.axis a1 (by decide : 1 ≤ 1) (by omega)
      (by simp [flat]) (by intro j _ _ ne; simp [flat,ne])
    have u := old.next ab a1.bn (Nat.le_of_eq eq.symm) (Nat.le_of_eq eq)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)] at u

theorem Side.run (s : W.Side k) (l : r ≤ W.d-2) :
    W.Down (W.pt (W.step k W.d)) (W.pt (W.step k (W.d-r))) r (W.h-1) := by
  have ph := W.ph
  have pd := W.pd
  induction r with
  | zero => exact down_zero _ _
  | succ r ih =>
    have u := ih (by omega)
    have src := s (W.d-r) (by omega) (by omega)
    have dst := s (W.d-(r+1)) (by omega) (by omega)
    obtain ⟨ab,_,f,g⟩ := src.axis dst (i:=W.d-r) (by omega) (by omega)
      (by unfold step; repeat' first | omega | split)
      (by intro j _ _ ne; unfold step; repeat' first | rfl | omega | split)
    rw [show W.step k (W.d-r) (W.d-r) = W.h-1 by
      unfold step; repeat' first | omega | split] at f
    rw [show W.step k (W.d-(r+1)) (W.d-r) = W.h by
      unfold step; repeat' first | omega | split] at g
    exact u.next ab dst.bn (by omega) f

theorem Side.down (s : W.Side k) :
    W.Down (W.pt (flat 1 k (W.h-1))) (W.pt (W.step k 2)) (W.d-2) (W.h-1) := by
  have pd := W.pd
  have src := s W.d pd (Nat.le_refl _)
  have eq : ∀ i, 1 ≤ i → i ≤ W.d → W.step k W.d i = flat 1 k (W.h-1) i := by
    intro i _ v
    simp [step,flat,v]
  have u := s.run (Nat.le_refl _)
  rw [show W.d-(W.d-2) = 2 by omega,src.eqPt (src.move eq) eq] at u
  exact u

theorem Side.pLabel (s : W.Side (W.h-1)) : W.Has (W.D 1) := by
  apply (s 2 (by decide) W.pd).move
  intro i _ _
  unfold step D flat
  repeat' first | rfl | omega | split

theorem Side.mainDown (s : W.Side (W.h-1)) : W.Down W.Q W.P (W.d-2) (W.h-1) := by
  have eq := (s 2 (by decide) W.pd).eqPt s.pLabel (by
    intro i _ _
    unfold step D flat
    repeat' first | rfl | omega | split)
  have v := s.down
  rw [eq] at v
  exact v

theorem Side.toFirst (s : W.Side (W.h-1)) (hf : W.Has (W.H 1)) :
    W.P < W.F ∧ W.U W.P W.F = W.h-1 ∧ W.Down W.Q W.F (W.d-1) (W.h-1) := by
  have ph := W.ph
  have pd := W.pd
  obtain ⟨ab,_,r,t⟩ := s.pLabel.axis hf (by decide : 1 ≤ 2) pd
    (by simp [D,H,flat]; omega) (by intro j _ _ ne; simp [D,H,flat,ne])
  change W.h-1 ≤ W.U W.P W.F at r
  change W.U W.P W.F < W.h at t
  have v := s.mainDown.next ab hf.bn (Nat.le_sub_one_of_lt t) r
  rw [show W.d-2+1 = W.d-1 by omega] at v
  exact ⟨ab,by omega,v⟩

theorem Aux.toFirst (s : W.Aux) (hf : W.Has (W.H 1)) :
    W.Down (W.pt (W.Z 1)) W.F (W.d-1) (W.h-2) := by
  have ph := s.ph
  have pd := W.pd
  have src := s.alt 2 (by decide) pd
  obtain ⟨ab,_,r,t⟩ := src.axis hf (by decide : 1 ≤ 2) pd
    (by simp [H,flat,step]; omega)
    (by intro j _ _ _; unfold H flat step; repeat' first | rfl | omega | split)
  simp only [step,H,flat,show (2:Nat) ≠ 1 by decide, ↓reduceIte] at r t
  rw [show W.d-1 = W.d-2+1 by omega]
  apply s.alt.down.next ab hf.bn
  · exact Nat.le_sub_one_of_lt t
  · exact r

theorem Aux.toP (s : W.Aux) (hp : W.Has (W.D 1)) :
    W.Down (W.pt (W.Z 1)) W.P (W.d-1) (W.h-2) := by
  have ph := s.ph
  have pd := W.pd
  have src := s.alt 2 (by decide) pd
  obtain ⟨ab,_,r,t⟩ := src.axis hp (by decide : 1 ≤ 2) pd
    (by simp [D,flat,step]; omega)
    (by intro j _ _ _; unfold D flat step; repeat' first | rfl | omega | split)
  simp only [step,D,flat,show (2:Nat) ≠ 1 by decide, ↓reduceIte] at r t
  rw [show W.d-1 = W.d-2+1 by omega]
  apply s.alt.down.next ab hp.bn
  · exact Nat.le_of_lt t
  · exact r

theorem High.cup (t : W.High) (ya : W.Later a) :
    W.Up W.F a W.h W.d := by
  have ph := W.ph
  have v := along (q:=W.h) (s:=W.h) (by omega : 1 ≤ W.h) t
  have u := t.top.before ya.1
  have c := W.cb u ya.2
  have p := v.next u ya.2 c.1 c.2
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ W.h)] at p

theorem Has.topHeight (v : W.Has (W.H W.h)) (ya : W.Later a) : W.t a W.d = W.h+1 := by
  have u := v.before ya.1
  have c := W.cb u ya.2
  have r := (W.bounds u ya.2).1
  rw [v.val c.1 c.2] at r
  simp [H,flat] at r
  exact big_tag u ya.2 r

theorem Has.finalCol (v : W.Has (W.H i)) (ya : W.Later a)
    (low : W.t a (W.d-1) ≤ W.h) (small : W.t a 1 ≤ i ∨ 2 ≤ W.C (W.pt (W.H i)) a) :
    W.C (W.pt (W.H i)) a = W.d := by
  have u := v.before ya.1
  obtain ⟨p,q⟩ := W.cb u ya.2
  have b := W.bounds u ya.2
  rw [v.val p q] at b
  by_cases is : W.C (W.pt (W.H i)) a = 1
  · rw [is] at b
    change i ≤ _ ∧ _ at b
    omega
  by_cases d : W.C (W.pt (W.H i)) a = W.d
  · exact d
  have r := (W.tags a).2 _ (W.d-1) p (by omega) (by omega)
  simp only [H,flat] at b is r d
  repeat' first | omega | split at b

theorem Has.bigFromHigh (v : W.Has (W.H i)) (ya : W.Later a)
    (two : 2 ≤ W.C (W.pt (W.H i)) a) : W.h ≤ W.U (W.pt (W.H i)) a := by
  have u := v.before ya.1
  have c := W.cb u ya.2
  have b := (W.bounds u ya.2).1
  rw [v.val c.1 c.2] at b
  simp only [H,flat] at b two ⊢
  repeat' first | omega | split at b

end Gap.World
end

/- 5. Connecting the rows -/
open PrefixETV
noncomputable section
namespace Gap.World
variable {W : World} {a b c e x y r i j k : Nat} {f g : Row}

theorem Lower.lineUp (l : W.Lower) :
    W.Up W.Q (W.pt (W.B (W.h-1))) (W.h-2) 1 := by
  have ph := W.ph
  exact along (q:=W.h-1) (s:=W.h-1) (t:=W.h-1) (by omega)
    (fun u pu uh => l u pu (by omega))

theorem Lower.toHigh (l : W.Lower) (ki : W.h-1 ≤ i) (hi : W.Has (W.H i)) :
    W.Up W.Q (W.pt (W.H i)) (W.h-1) W.d := by
  have ph := W.ph
  have pd := W.pd
  have src := l _ (by omega : 1 ≤ W.h-1) (by omega)
  have ab := src.ltPt hi (by decide : 1 ≤ 2) pd (by simp [B,H,flat]; omega)
    (by intro j _ _; unfold H B flat; repeat' first | omega | split)
  have c := W.cb ab hi.bn
  have v := l.lineUp.next ab hi.bn c.1 c.2
  rwa [show W.h-2+1 = W.h-1 by omega] at v

theorem Lower.toStart (l : W.Lower) (ki : W.h-1 ≤ i) (hi : W.Has (W.H i))
    (ya : W.Later a) (ca : W.C (W.pt (W.H i)) a = W.d) : W.Up W.Q a W.h W.d := by
  have u := (l.toHigh ki hi).next (hi.before ya.1) ya.2
    (Nat.le_of_eq ca.symm) (Nat.le_of_eq ca)
  rwa [Nat.sub_add_cancel (by have := W.ph; omega : 1 ≤ W.h)] at u

theorem Main.toOrd (m : W.Main) (ki : W.h-1 ≤ i) (hi : W.Has (W.H i))
    (ya : W.Later a) (ca : 2 ≤ W.C (W.pt (W.H i)) a) : W.Up W.P a W.h W.d := by
  have ph := W.ph
  have pd := W.pd
  have src := m.mid _ (by omega : 1 ≤ W.h-1) (by omega)
  have ab := src.ltPt hi (by decide : 1 ≤ 2) pd (by simp [D,H,flat]; omega)
    (by intro j _ _; unfold H D flat; repeat' first | omega | split)
  have c := W.cb ab hi.bn
  have bound : W.C (W.pt (W.D (W.h-1))) (W.pt (W.H i)) ≤ 2 := by
    obtain ⟨p,q,r,t⟩ := src.edge hi ab
    by_cases h : 2 < W.C (W.pt (W.D (W.h-1))) (W.pt (W.H i))
    · have same : W.D (W.h-1) (W.C (W.pt (W.D (W.h-1))) (W.pt (W.H i))) =
          W.H i (W.C (W.pt (W.D (W.h-1))) (W.pt (W.H i))) := by
        generalize W.C (W.pt (W.D (W.h-1))) (W.pt (W.H i)) = j at h ⊢
        unfold D H flat
        repeat' first | omega | split
      omega
    · omega
  have v := along (q:=W.h-1) (s:=W.h) (t:=W.h-1) (W:=W) (by omega)
    (fun u pu uh => m.mid u pu (by omega))
  have ba := hi.before ya.1
  have ext := (v.next ab hi.bn c.1 bound).next ba ya.2 ca (W.cb ba ya.2).2
  rwa [show W.h-1-1+1+1 = W.h by omega] at ext

theorem bToA (_pi : 1 ≤ i) (ih : i < W.h) (v : W.Has (W.B i))
    (pen : W.Has (W.H (W.h-1))) : W.pt (W.B i) < W.A := by
  have ph := W.ph
  exact v.ltPt pen (by decide : 1 ≤ 2) W.pd (by simp [B,H,flat]; omega)
    (by intro j _ _; unfold H B flat; repeat' first | omega | split)

theorem bToAColor (v : W.Has (W.B (W.h-1))) (pen : W.Has (W.H (W.h-1))) :
    2 ≤ W.C (W.pt (W.B (W.h-1))) W.A := by
  have ph := W.ph
  have u := bToA (by omega) (by omega) v pen
  obtain ⟨p,_,r,t⟩ := v.edge pen u
  unfold A
  by_cases eq : W.C (W.pt (W.B (W.h-1))) (W.pt (W.H (W.h-1))) = 1
  · rw [eq] at r t
    simp [B,H,flat] at r t
    omega
  · omega

theorem Aux.cup (s : W.Aux) (p : W.h-2 ≤ i) (q : i < W.h) (v : W.Has (W.B i))
    (pen : W.Has (W.H (W.h-1))) (two : 2 ≤ W.C (W.pt (W.B i)) W.A)
    (ya : W.Later a) (ca : W.C W.A a = W.d) : W.Up (W.pt (W.Z 1)) a W.h W.d := by
  have ph := s.ph
  have pd := W.pd
  have src := s.deep (W.h-2) (by omega) (by omega)
  have u := src.ltPt v (by decide : 1 ≤ 2) pd (by simp [Z,B,flat]; omega)
    (by intro j _ _; unfold Z B flat; repeat' first | omega | split)
  have c := W.cb u v.bn
  have bound : W.C (W.pt (W.Z (W.h-2))) (W.pt (W.B i)) ≤ 2 := by
    obtain ⟨_,_,r,t⟩ := src.edge v u
    generalize W.C (W.pt (W.Z (W.h-2))) (W.pt (W.B i)) = j at r t ⊢
    by_cases j2 : 2 < j
    · have e : W.Z (W.h-2) j = W.B i j := by
        unfold Z B flat; repeat' first | omega | split
      omega
    · omega
  have row := along (W:=W) (q:=W.h-2) (s:=W.h-1) (t:=W.h-2) (by omega) s.deep
  have t := bToA (by omega) q v pen
  have f := (row.next u v.bn c.1 bound).next t pen.bn two (W.cb t pen.bn).2
  have g := f.next (pen.before ya.1) ya.2 (Nat.le_of_eq ca.symm) (Nat.le_of_eq ca)
  rwa [show W.h-2-1+1+1+1 = W.h by omega] at g

theorem Aux.cupLast (s : W.Aux) (v : W.Has (W.B (W.h-1)))
    (pen : W.Has (W.H (W.h-1))) (ya : W.Later a) (ca : W.C W.A a = W.d) :
    W.Up (W.pt (W.Z 1)) a W.h W.d :=
  s.cup (by omega) (by have := s.ph; omega) v pen (bToAColor v pen) ya ca

theorem High.detour (t : W.High) (h : 3 ≤ W.h)
    (l : ∀ u, 1 ≤ u → u ≤ W.h-2 → W.Has (W.B u))
    (c : W.C (W.pt (W.B (W.h-2))) W.A = 1) (ya : W.Later a) : W.Up W.Q a W.h W.d := by
  have ph := W.ph
  have pd := W.pd
  have row := along (W:=W) (q:=W.h-1) (s:=W.h-1) (t:=W.h-2) (by omega) l
  have ab := bToA (by omega) (by omega) (l _ (by omega : 1 ≤ W.h-2) (by omega)) t.pen
  obtain ⟨bc,eq,_⟩ := t.pen.axis t.top (by decide : 1 ≤ 1) (by omega)
    (by simp [H,flat];omega) (by intro j _ _ ne; simp [H,flat,ne])
  have ba := t.top.before ya.1
  have col := W.cb ba ya.2
  have u := row.next ab t.pen.bn (Nat.le_of_eq c.symm) (Nat.le_of_eq c)
  have v := u.next bc t.top.bn (Nat.le_of_eq eq.symm) (Nat.le_of_eq eq)
  have ext := v.next ba ya.2 col.1 col.2
  rwa [show W.h-2-1+1+1+1 = W.h by omega] at ext

end Gap.World
end

/- 6. Intact first row and a lower bound on U(P,a) -/
open PrefixETV
noncomputable section
namespace Gap.World
variable {W : World} {a b c e x y r i j k : Nat} {f g : Row}

/-- If H is intact, any start must have first entry at least h. -/
theorem High.force (t : W.High) (s : W.Near) (p : W.Start a) : W.h ≤ W.t a 1 := by
  have ph := W.ph
  have pd := W.pd
  have ya := p.later
  have low := p.low (t.top.topHeight ya)
  obtain ⟨b,w⟩ := p
  have fa := t.first.before ya.1
  have must : W.U W.F a < W.h := w.must fa (t.cup w.last)
  have ca := W.cb fa ya.2
  have one : W.C W.F a = 1 := by
    by_cases cc : 2 ≤ W.C W.F a
    · exact False.elim (Nat.not_lt_of_ge (t.first.bigFromHigh ya cc) must)
    · change 1 ≤ W.C W.F a ∧ _ at ca
      omega
  by_cases small : W.t a 1 < W.h
  · have u : W.U W.F a < W.t a 1 := by
      have b := (W.bounds fa ya.2).2
      change W.U W.F a < W.t a (W.C W.F a) at b
      rwa [one] at b
    have pos : 1 ≤ W.U W.F a := (W.ub fa).1
    have h : 3 ≤ W.h := by omega
    have lastA : W.C W.A a = W.d := t.pen.finalCol ya low (.inl (by omega))
    have lastT : W.C W.T a = W.d := t.top.finalCol ya low (.inl (by omega))
    have badQ : W.Side (W.h-1) → W.Up W.Q a W.h W.d → False := by
      intro side up
      have clash := up.endLow (side.toFirst t.first).2.2 fa ya.2
      change W.h-1 < W.U W.F a at clash
      omega
    have badZ : ∀ aux : W.Aux, W.Up (W.pt (W.Z 1)) a W.h W.d → False := by
      intro aux up
      have clash := up.endLow (aux.toFirst t.first) fa ya.2
      change W.h-2 < W.U W.F a at clash
      omega
    exfalso
    by_cases v : W.Has (W.B (W.h-1))
    · have aux : ¬ W.Aux := fun x => badZ x (x.cupLast v t.pen ya lastA)
      have row : W.Lower := by
        intro i pi qi
        apply Classical.byContradiction
        intro no
        exact aux (s.aux (.low pi qi) no (by simp [B,flat]) h)
      have side : W.Side (W.h-1) := by
        intro j pj jd
        apply Classical.byContradiction
        intro no
        exact aux (s.aux (.stair pj jd) no (by simp [S,step]) h)
      exact badQ side (row.toStart (by omega) t.top ya lastT)
    · have key := Key.low (W:=W) (i:=W.h-1) (by omega) (by omega)
      have aux := s.aux key v (by simp [B,flat]) h
      have row : ∀ i, 1 ≤ i → i ≤ W.h-2 → W.Has (W.B i) := by
        intro i pi qi
        exact s key v (.low pi (by omega))
          ⟨1,by decide,by omega,by simp [B,flat]; omega⟩
      have lab := row (W.h-2) (by omega) (by omega)
      by_cases c : 2 ≤ W.C (W.pt (W.B (W.h-2))) W.A
      · exact badZ aux (aux.cup (by omega) (by omega) lab t.pen c ya lastA)
      · have side : W.Side (W.h-1) := by
          intro j pj jd
          exact s key v (.stair pj jd)
            ⟨1,by decide,by omega,by simp [B,step,flat];omega⟩
        have co : 1 ≤ W.C (W.pt (W.B (W.h-2))) W.A :=
          (W.cb (bToA (by omega) (by omega) lab t.pen) t.pen.bn).1
        exact badQ side (t.detour h row (by omega) ya)
  · omega

theorem High.noPair (t : W.High) (s : W.Near) (p : W.Start a) (q : W.Start b)
    (ab : a < b) : False := by
  have x := W.at_start ab q.later.2 (t.top.topHeight p.later) (q.low (t.top.topHeight q.later))
  have := t.force s p
  omega

/-- Avoiding a saturated first row: the start of a long cap cannot stay ordinary
if a later ordinary start exists. -/
theorem Main.belowFirst (m : W.Main) (hf : W.Has (W.H 1))
    (ya : W.Later a) (up : W.Up W.Q a W.h W.d) : W.h-1 ≤ W.U W.P a := by
  have pd := W.pd
  obtain ⟨pf,upf,_⟩ := m.side.toFirst hf
  have turn : W.z W.P W.F a = true := by
    cases tt : W.z W.P W.F a with
    | true => rfl
    | false =>
      obtain ⟨_,v⟩ := m.side.mainDown.add pf hf.bn (Nat.le_of_eq upf)
      have hat := v.more (hf.before ya.1) (by simp [PrefixETV.flip,tt,F])
      rw [show W.d-2+1+1 = W.d by omega] at hat
      obtain ⟨_,_,cup⟩ := up.walk (by have := W.ph; omega)
      exact False.elim (W.sep cup hat ya.2)
  exact Nat.le_trans (Nat.le_of_eq upf.symm) (W.skip pf (hf.before ya.1) ya.2 turn)

theorem Main.below (m : W.Main) (s : W.Near) (ya : W.Later a)
    (up : W.Up W.Q a W.h W.d) (low : W.t a (W.d-1) ≤ W.h) (one : W.t a 1 < W.h) :
    W.h-1 ≤ W.U W.P a := by
  by_cases hf : W.Has (W.H 1)
  · exact m.belowFirst hf ya up
  have ph := W.ph
  have u := m.p.before ya.1
  have pos : 1 ≤ W.U W.P a := (W.ub u).1
  by_cases lowU : W.U W.P a < W.h-1
  · have h : 3 ≤ W.h := by omega
    have pen := s.other_high (i:=1) (j:=W.h-1) (by decide) (by omega) hf
      (by omega) (by omega) (by omega)
    have ca := pen.finalCol ya low (.inl (by omega))
    have aux := s.aux (.high (by decide) (by omega)) hf (by simp [H,flat]) h
    have lab := m.low (W.h-1) (by omega) (by omega)
    have clash := (aux.cupLast lab pen ya ca).endLow (aux.toP m.p) u ya.2
    change W.h-2 < W.U W.P a at clash
    omega
  · omega

end Gap.World
end

/- 7. Choosing a point to set aside -/
open PrefixETV
noncomputable section
namespace Gap.World
variable {W : World} {a b c e x y r i j k : Nat} {f g : Row}

theorem least {P : Nat → Prop} (p : P a) : ∃ b, P b ∧ ∀ c, c < b → ¬ P c := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases q : ∃ c, c < a ∧ P c
    · obtain ⟨c,h,t⟩ := q
      exact ih c h t
    · exact ⟨a,p,fun c h t => q ⟨c,h,t⟩⟩

structure Special (W : World) (e : Nat) : Prop where
  row : ∀ j, 1 ≤ j → j < W.h → W.Has (W.H j)
  one : W.C W.A e = 1

structure Frame (W : World) (e i : Nat) : Prop where
  s : W.Near
  m : W.Main
  ye : W.Later e
  hi : W.Has (W.H i)
  endRow : W.h-1 ≤ i
  before : ∀ ⦃a⦄, W.Later a → a < e → 2 ≤ W.C (W.pt (W.H i)) a
  after : e+1 < W.N → W.Special e

theorem Near.frame (s : W.Near) (n : ¬ W.High) (nonempty : W.L < W.N) :
    ∃ e i, W.Frame e i := by
  have ph := W.ph
  have pd := W.pd
  have last : W.Later (W.N-1) := by unfold Later; omega
  have m := s.main n
  by_cases h : W.Has (W.H W.h)
  · refine ⟨W.N-1,W.h,s,m,last,h,by omega,?_,fun u => False.elim (by omega)⟩
    intro a ya al
    have u := h.before ya.1
    have c := W.cb u ya.2
    by_cases one : W.C (W.pt (W.H W.h)) a = 1
    · have b := W.bounds u ya.2
      rw [one,h.val (by decide) (by omega)] at b
      change W.h ≤ W.U (W.pt (W.H W.h)) a ∧ _ at b
      have c2 := W.cb al last.2
      have v := W.bounds al last.2
      have t := (W.tags a).2 1 _ (by decide) c2.1 c2.2
      have p := (W.ub al).2
      omega
    · omega
  have row : ∀ j, 1 ≤ j → j < W.h → W.Has (W.H j) := by
    intro j pj jh
    exact s.other_high (by omega) (by omega) h pj (by omega) (by omega)
  have pen := row (W.h-1) (by omega) (by omega)
  by_cases q : ∃ a, W.Later a ∧ W.C W.A a = 1
  · obtain ⟨a,p⟩ := q
    obtain ⟨e,⟨ye,one⟩,min⟩ := least (P:=fun a => W.Later a ∧ W.C W.A a = 1) p
    refine ⟨e,W.h-1,s,m,ye,pen,by omega,?_,fun _ => ⟨row,one⟩⟩
    intro b yb be
    have u : 1 ≤ W.C W.A b := (W.cb (pen.before yb.1) yb.2).1
    have ne : W.C W.A b ≠ 1 := fun eq => min b be ⟨yb,eq⟩
    change 2 ≤ W.C W.A b
    omega
  · refine ⟨W.N-1,W.h-1,s,m,last,pen,by omega,?_,fun u => False.elim (by omega)⟩
    intro b yb _
    have u : 1 ≤ W.C W.A b := (W.cb (pen.before yb.1) yb.2).1
    have ne : W.C W.A b ≠ 1 := fun eq => q ⟨b,yb,eq⟩
    change 2 ≤ W.C W.A b
    omega

theorem Frame.height (v : W.Frame e i) (ya : W.Later a) (ae : a < e) :
    W.t a W.d = W.h+1 :=
  big_tag (v.hi.before ya.1) ya.2 (v.hi.bigFromHigh ya (v.before ya ae))

theorem Frame.ordinary (v : W.Frame e i) (ya : W.Later a) (ae : a < e) :
    W.Up W.P a W.h W.d :=
  v.m.toOrd v.endRow v.hi ya (v.before ya ae)

theorem Frame.source (v : W.Frame e i) (p : W.Start a) (ae : a < e) :
    W.Up W.Q a W.h W.d :=
  v.m.low.toStart v.endRow v.hi p.later
    (v.hi.finalCol p.later (p.low (v.height p.later ae)) (.inr (v.before p.later ae)))

theorem Frame.lastStart (v : W.Frame e i) (p : W.Long a b) (be : b < e)
    (q : W.Start c) (ac : a < c) (ce : c < e) : False := by
  have ph := W.ph
  have pd := W.pd
  have ae := Nat.lt_trans p.lt be
  have high := v.height p.first ae
  have low := q.low (v.height q.later ce)
  have u := W.at_start ac q.later.2 high low
  have eq := v.m.below v.s p.first (v.source p.start ae) (p.start.low high) u.1
  have l : W.U W.P a < W.h := p.must (v.m.p.before p.la) (v.ordinary p.last be)
  have d := v.m.side.mainDown.next (v.m.p.before p.la) p.first.2 (Nat.le_sub_one_of_lt l) eq
  rw [show W.d-2+1 = W.d-1 by omega] at d
  have clash := (v.source q ce).endLow d ac q.later.2
  omega

theorem Special.first (v : W.Special e) : W.Has (W.H 1) :=
  v.row 1 (by decide) (by have := W.ph; omega)

theorem Special.cup (v : W.Special e) (ye : W.Later e) (ea : e < a) (an : a < W.N) :
    W.Up W.F a W.h W.d ∧ W.h ≤ W.U e a := by
  have ph := W.ph
  have pen := v.row (W.h-1) (by omega) (by omega)
  have row := along (q:=W.h) (s:=W.h) (t:=W.h-1) (W:=W)
    (by omega) (fun u pu uh => v.row u pu (by omega))
  have up := row.next (pen.before ye.1) ye.2 (Nat.le_of_eq v.one.symm) (Nat.le_of_eq v.one)
  obtain ⟨x,w⟩ := up.add ea an (W.cb ea an).1
  rw [show W.h-1-1+1+1 = W.h by omega] at w
  exact ⟨.inr ⟨_,_,w,(W.cb ea an).2⟩,W.ule w an⟩

theorem Frame.cross (v : W.Frame e i) (p : W.Long a b) (eb : e < b) : a = e := by
  have ph := W.ph
  have pd := W.pd
  have sp := v.after (by have := p.bn; omega)
  have hf := sp.first
  have small : W.U W.F a < W.h :=
    p.must (hf.before p.la) (sp.cup v.ye eb p.bn).1
  have forb : ¬ W.Up W.Q a W.h W.d := by
    intro u
    have r := u.endLow (v.m.side.toFirst hf).2.2 (hf.before p.la) p.first.2
    change W.h-1 < W.U W.F a at r
    omega
  rcases Nat.lt_trichotomy a e with ae | ae | ea
  · exact False.elim (forb (v.source p.start ae))
  · exact ae
  have red := p.red ea (sp.cup v.ye ea p.first.2).2
  have b0 := (v.m.low (W.h-1) (by omega) (by omega)).before v.ye.1
  have cb := W.cb b0 v.ye.2
  have up := v.m.low.lineUp.next b0 v.ye.2 cb.1 cb.2
  have endUp := up.next ea p.first.2 (Nat.le_of_eq red.symm) (Nat.le_of_eq red)
  rw [show W.h-2+1+1 = W.h by omega] at endUp
  exact False.elim (forb endUp)

theorem Frame.second (v : W.Frame e i) (p : W.Long a b) (be : b < e)
    (more : e+1 < W.N) : W.h ≤ W.t a 2 := by
  have ph := W.ph
  have pd := W.pd
  have hf := (v.after more).first
  have ae := Nat.lt_trans p.lt be
  have lo := v.m.belowFirst hf p.first (v.source p.start ae)
  have pa : W.P < a := v.m.p.before p.la
  have hi : W.U W.P a < W.h := p.must pa (v.ordinary p.last be)
  have c := W.cb pa p.first.2
  have b := W.bounds pa p.first.2
  have two : W.C W.P a ≤ 2 := by
    have val : W.t W.P (W.C W.P a) = W.D 1 (W.C W.P a) := v.m.p.val c.1 c.2
    rw [val] at b
    by_cases l : 2 < W.C W.P a
    · have t : W.D 1 (W.C W.P a) = W.h := by
        generalize W.C W.P a = j at l ⊢
        unfold D flat
        repeat' first | omega | split
      omega
    · omega
  have t := (W.tags a).2 _ 2 c.1 two pd
  omega

end Gap.World
end

/- 8. Cap ranks after deletion -/
open PrefixETV
noncomputable section
namespace Gap.World
variable {W : World} {a b c e x y r i j k : Nat} {f g : Row}

/-- All d-caps avoiding e end before e, their start is the last start before e,
and, if e is internal, this start has second entry at least h. -/
structure Core (W : World) (e : Nat) : Prop where
  ye : W.Later e
  left : ∀ ⦃a b⦄, W.Long a b → a ≠ e → b ≠ e → b < e
  last : ∀ ⦃a b c⦄, W.Long a b → b < e → W.Start c → a < c → c < e → False
  second : ∀ ⦃a b⦄, W.Long a b → b < e → e+1 < W.N → W.h ≤ W.t a 2

theorem Near.core (s : W.Near) (nonempty : W.L < W.N) : ∃ e, W.Core e := by
  by_cases h : W.High
  · refine ⟨W.N-1,by unfold Later; omega,?_,?_,?_⟩
    · intro a b p _ ne
      have := p.bn
      omega
    · intro a b c p _ q ac _
      exact h.noPair s p.start q ac
    · intros; omega
  · obtain ⟨e,i,v⟩ := s.frame h nonempty
    refine ⟨e,v.ye,?_,fun _ _ _ p => v.lastStart p,fun _ _ p => v.second p⟩
    intro a b p ne ng
    by_cases eb : e < b
    · exact False.elim (ne (v.cross p eb))
    · omega

def Kept (W : World) (e a : Nat) := W.Later a ∧ a ≠ e
def block (W : World) (e : Nat) : Sign :=
  fun a b c => if a = e ∨ b = e ∨ c = e then true else W.z a b c

theorem block_neg (p : PrefixETV.flip (W.block e) a b c = true) :
    a ≠ e ∧ b ≠ e ∧ c ≠ e ∧ PrefixETV.flip W.z a b c = true := by
  unfold PrefixETV.flip block at p
  split at p
  · simp at p
  · rename_i h
    exact ⟨fun u => h (.inl u),fun u => h (.inr (.inl u)),fun u => h (.inr (.inr u)),p⟩

theorem raw {n : Nat} (p : Walk (PrefixETV.flip (W.block e)) a b c y n) :
    Walk (PrefixETV.flip W.z) a b c y n := by
  induction p with
  | one u => exact .one u
  | more _ u t ih => exact .more ih u (block_neg t).2.2.2

theorem rawPrefix {n : Nat} (p : Walk (PrefixETV.flip (W.block e)) a b c y n)
    (ne : b ≠ e) (pi : 1 ≤ i) (l : i ≤ n) :
    ∃ x v, Walk (PrefixETV.flip W.z) a b x v i ∧ v ≤ y ∧ v ≠ e := by
  induction p with
  | one u =>
    have eq : i = 1 := by omega
    subst i
    exact ⟨_,_,.one u,Nat.le_refl _,ne⟩
  | @more x q r f old u turn ih =>
    by_cases hi : i = r+1
    · subst i
      exact ⟨_,_,raw (.more old u turn),Nat.le_refl _,(block_neg turn).2.2.1⟩
    · obtain ⟨x,v,w,z,r⟩ := ih (by omega)
      exact ⟨_,_,w,by omega,r⟩

theorem blockShort (W : World) (e : Nat) : Short (PrefixETV.flip (W.block e)) 0 W.N W.d :=
  by
    intro a b c y n p _ q
    exact W.hat (raw p) (Nat.zero_le _) q

/-- Use the true restricted cap color. Only the lower d-1 levels are needed. -/
abbrev C0 (W : World) (e : Nat) := col (W.block e) W.N W.d

theorem Kept.before (_pa : W.Kept e a) (pb : W.Kept e b) (ab : a < b) :
    1 ≤ W.C0 e a b ∧ W.C0 e a b ≤ W.C a b := by
  have pd := W.pd
  have c : 1 ≤ W.C0 e a b := (col_bounds ab pb.1.2 (by omega : 1 ≤ W.d)).1
  obtain ⟨_,_,w,bn⟩ := mx_get c
  exact ⟨c,le_mx (mx_le _ _) ⟨_,_,raw w,bn⟩⟩

theorem Kept.long (pa : W.Kept e a) (pb : W.Kept e b) (ab : a < b)
    (le : W.d-1 ≤ W.C0 e a b) : ∃ v, W.Long a v ∧ v ≠ e := by
  have pd := W.pd
  obtain ⟨_,_,w,bn⟩ := mx_get (pa.before pb ab).1
  obtain ⟨x,v,s,q,f⟩ := rawPrefix w pb.2 (by omega) le
  exact ⟨_,⟨pa.1.1,by omega,_,_,s⟩,f⟩

theorem Core.unique (s : W.Core e) (pa : W.Kept e a) (pb : W.Kept e b)
    (p : ∃ v, W.Long a v ∧ v ≠ e) (q : ∃ v, W.Long b v ∧ v ≠ e) (ab : a < b) :
    False := by
  obtain ⟨x,u,xe⟩ := p
  obtain ⟨y,v,ye⟩ := q
  exact s.last u (s.left u pa.2 xe) v.start ab (Nat.lt_trans v.lt (s.left v pb.2 ye))

theorem tailOrOne {n : Nat} {z : Sign} (p : Walk z a b c y n) :
    (n = 1 ∧ a = c ∧ b = y) ∨ ∃ x, Walk z b x c y (n-1) := by
  induction p with
  | one _ => exact .inl ⟨rfl,rfl,rfl⟩
  | more old u t ih =>
    right
    rcases ih with ⟨eq,eq1,eq2⟩ | ⟨x,w⟩
    · rw [eq,eq2]
      exact ⟨_,.one u⟩
    · have v := w.more u t
      rw [Nat.sub_add_cancel old.order.2.2.2.1] at v
      exact ⟨_,v⟩

theorem Core.bound (s : W.Core e) (pa : W.Kept e a) (pb : W.Kept e b)
    (ab : a < b) : W.C0 e a b ≤ W.d-1 := by
  have pd := W.pd
  have c := pa.before pb ab
  have h := (W.cb ab pb.1.2).2
  by_cases low : W.C0 e a b < W.d
  · omega
  have eq : W.C0 e a b = W.d := by omega
  obtain ⟨x,y,w,yn⟩ := mx_get c.1
  change Walk _ a b x y (W.C0 e a b) at w
  rw [eq] at w
  have ynone : y ≠ e := by
    have u : ∀ {r f g}, Walk (PrefixETV.flip (W.block e)) a b f g r → 2 ≤ r → g ≠ e := by
      intro r f g p pr
      cases p with
      | one _ => omega
      | more _ _ t => exact (block_neg t).2.2.1
    exact u w pd
  rcases tailOrOne w with no | ⟨z,t⟩
  · omega
  have q : W.Long b y := ⟨pb.1.1,yn,z,x,raw t⟩
  exact False.elim (s.unique pa pb (pa.long pb ab (by omega)) ⟨y,q,ynone⟩ ab)

end Gap.World
end

/- 9. Outgoing labels -/
open PrefixETV
noncomputable section
namespace Gap.World
variable {W : World} {a b c e x y r i j k : Nat} {f g : Row}

def Offer (W : World) (e a i k : Nat) :=
  k = W.h+1 ∨ ∃ x, W.Kept e x ∧ a < x ∧ i ≤ W.C0 e a x ∧ W.U a x = k

theorem minimum (W : World) (e a i : Nat) :
    ∃ k, W.Offer e a i k ∧ ∀ j, W.Offer e a i j → k ≤ j := by
  obtain ⟨k,u,v⟩ := least (P:=W.Offer e a i) (a:=W.h+1) (.inl rfl)
  exact ⟨k,u,fun j h => Nat.le_of_not_lt (fun l => v j l h)⟩

def out (W : World) (e a : Nat) : Row := fun i => Classical.choose (W.minimum e a i)

theorem out_offer (W : World) (e a i : Nat) : W.Offer e a i (W.out e a i) :=
  (Classical.choose_spec (W.minimum e a i)).1

theorem out_le (p : W.Offer e a i k) : W.out e a i ≤ k :=
  (Classical.choose_spec (W.minimum e a i)).2 k p

theorem Kept.above (p : W.Kept e a) (pi : 1 ≤ i) (id : i ≤ W.d) :
    W.t a i ≤ W.out e a i := by
  rcases W.out_offer e a i with t | ⟨x,q,ax,l,eq⟩
  · rw [t]
    exact ((W.tags a).1 i pi id).2
  · rw [← eq]
    have v := Nat.le_trans l (p.before q ax).2
    exact Nat.le_trans ((W.tags a).2 _ _ pi v (W.cb ax q.1.2).2) (W.bounds ax q.1.2).1

theorem Kept.good (p : W.Kept e a) (l : r ≤ W.d) : Good r (W.h+1) (W.out e a) := by
  constructor
  · intro i pi id
    have le : i ≤ W.d := by omega
    exact ⟨Nat.le_trans ((W.tags a).1 i pi le).1 (p.above pi le),out_le (.inl rfl)⟩
  · intro i j _ ij _
    apply out_le
    rcases W.out_offer e a j with t | ⟨x,q,ax,v,u⟩
    · exact .inl t
    · exact .inr ⟨x,q,ax,by omega,u⟩

theorem Kept.edge (p : W.Kept e a) (q : W.Kept e b) (ab : a < b) :
    W.out e a (W.C0 e a b) ≤ W.U a b ∧ W.U a b < W.out e b (W.C0 e a b) := by
  refine ⟨out_le (.inr ⟨b,q,ab,Nat.le_refl _,rfl⟩),?_⟩
  rcases W.out_offer e b (W.C0 e a b) with t | ⟨x,v,bx,u,r⟩
  · rw [t]
    exact Nat.lt_succ_of_le (W.ub ab).2
  · have pos := mono_turn (W.blockShort e) (Nat.zero_le _) ab bx v.1.2 u
    simp [block,p.2,q.2,v.2] at pos
    rw [← r]
    exact W.rise ab bx v.1.2 pos

def Rare (W : World) (e a : Nat) := W.Kept e a ∧ W.out e a (W.d-1) < W.h+1
def Common (W : World) (e a : Nat) := W.Kept e a ∧ W.out e a (W.d-1) = W.h+1

theorem Rare.attains (p : W.Rare e a) : ∃ v, W.Long a v ∧ v ≠ e := by
  rcases W.out_offer e a (W.d-1) with t | ⟨x,q,ax,l,_⟩
  · have := p.2
    omega
  · exact p.1.long q ax l

theorem Rare.left (p : W.Rare e a) (s : W.Core e) : a < e := by
  obtain ⟨x,v,ne⟩ := p.attains
  exact Nat.lt_trans v.lt (s.left v p.1.2 ne)

theorem Rare.stop (p : W.Rare e a) (s : W.Core e) (q : W.Long b c)
    (ab : a < b) (be : b < e) : False := by
  obtain ⟨x,v,ne⟩ := p.attains
  exact s.last v (s.left v p.1.2 ne) q.start ab be

theorem Rare.height (p : W.Rare e a) (s : W.Core e) (more : e+1 < W.N) :
    W.h ≤ W.t a 2 := by
  obtain ⟨x,v,ne⟩ := p.attains
  exact s.second v (s.left v p.1.2 ne) more

theorem Rare.unique (p : W.Rare e a) (q : W.Rare e b) (s : W.Core e) : a = b := by
  rcases Nat.lt_trichotomy a b with l | l | l
  · exact False.elim (s.unique p.1 q.1 p.attains q.attains l)
  · exact l
  · exact False.elim (s.unique q.1 p.1 q.attains p.attains l)

theorem Common.diff (p : W.Common e a) (q : W.Common e b) (s : W.Core e) (ab : a < b) :
    Diff (W.d-2) (W.out e a) (W.out e b) := by
  have u := (p.1.before q.1 ab).1
  have v := s.bound p.1 q.1 ab
  have r := p.1.edge q.1 ab
  have h := (W.ub ab).2
  have ne : W.C0 e a b ≠ W.d-1 := by
    intro eq
    rw [eq,p.2] at r
    omega
  exact ⟨W.C0 e a b,u,by omega,Nat.ne_of_lt (Nat.lt_of_le_of_lt r.1 r.2)⟩

end Gap.World
end

/- 10. A full grid would remain -/
open PrefixETV
noncomputable section
namespace Gap.World
variable {W : World} {a b c e x y r i j k : Nat} {f g : Row}

def Label (W : World) (e x : Nat) (f : Row) :=
  W.Kept e x ∧ ∀ j, 1 ≤ j → j ≤ W.d-1 → W.out e x j = f j

def Full (W : World) (e : Nat) : Prop :=
  ∀ f : Row, Good (W.d-2) (W.h+1) f → f (W.d-1) = W.h+1 → ∃ x, W.Label e x f

theorem Core.count (s : W.Core e) (l : List Nat) (ord : l.Pairwise (· < ·))
    (mem : ∀ x ∈ l, W.Common e x) :
    l.length ≤ box (W.d-2) (W.h+1) ∧
    (box (W.d-2) (W.h+1) ≤ l.length → W.Full e) := by
  have ok : ∀ f ∈ l.map (W.out e), Good (W.d-2) (W.h+1) f := by
    intro f hf
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
    exact (mem x hx).1.good (by omega)
  have nd : (l.map (W.out e)).Pairwise (Diff (W.d-2)) := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ord
    intro a b ha hb ab
    exact (mem a ha).diff (mem b hb) s ab
  have le := count_grid _ _ _ ok nd
  rw [List.length_map] at le
  refine ⟨le,?_⟩
  intro ge f hf fe
  obtain ⟨v,hv,eq⟩ := cover _ _ _ ok nd (by rw [List.length_map]; omega) _ hf
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  refine ⟨x,(mem x hx).1,?_⟩
  intro j pj jd
  by_cases d : j = W.d-1
  · rw [d,fe,(mem x hx).2]
  · exact eq j pj (by omega)

theorem Kept.common (p : W.Kept e a) (q : ¬ W.Rare e a) : W.Common e a := by
  have le : W.out e a (W.d-1) ≤ W.h+1 := out_le (.inl rfl)
  exact ⟨p,Nat.le_antisymm le (Nat.le_of_not_lt (fun u => q ⟨p,u⟩))⟩

theorem Core.big (s : W.Core e) (many : box (W.d-2) (W.h+1)+1 < W.N-W.L) :
    ∃ a, W.Rare e a ∧ W.Full e := by
  let l := List.range' W.L (W.N-W.L)
  have my : ∀ x, W.Later x → x ∈ l := by
    intro x hx
    unfold Later at hx
    exact List.mem_range'.mpr ⟨x-W.L,by omega,by simp only [Nat.one_mul];omega⟩
  have me := my e s.ye
  have nod : l.Nodup := List.nodup_range'
  have pair : l.Pairwise (· < ·) := List.pairwise_lt_range' 1
  have nod0 := nod.erase e
  have ord := pair.erase e
  have len : (l.erase e).length = W.N-W.L-1 := by
    rw [List.length_erase_of_mem me]
    simp [l]
  have kept : ∀ x ∈ l.erase e, W.Kept e x := by
    intro x hx
    exact ⟨in_range (List.mem_of_mem_erase hx),fun eq => nod.not_mem_erase (eq ▸ hx)⟩
  by_cases existsOne : ∃ a, W.Rare e a
  · obtain ⟨a,p⟩ := existsOne
    have ha : a ∈ l.erase e := (List.mem_erase_of_ne p.1.2).mpr (my a p.1.1)
    have len1 := List.length_erase_of_mem ha
    have common : ∀ x ∈ (l.erase e).erase a, W.Common e x := by
      intro x hx
      have k := kept _ (List.mem_of_mem_erase hx)
      exact k.common (fun r => nod0.not_mem_erase ((r.unique p s) ▸ hx))
    exact ⟨a,p,(s.count _ (ord.erase a) common).2 (by omega)⟩
  · have common : ∀ x ∈ l.erase e, W.Common e x := by
      intro x hx
      exact (kept x hx).common (fun r => existsOne ⟨x,r⟩)
    have := (s.count _ ord common).1
    omega

theorem Label.before (p : W.Label e a f) (q : W.Label e b g) (s : W.Core e)
    (pi : 1 ≤ i) (id : i ≤ W.d-1) (inc : f i < g i)
    (le : ∀ j, 1 ≤ j → j ≤ W.d-1 → f j ≤ g j) : a < b := by
  rcases Nat.lt_trichotomy a b with l|l|l
  · exact l
  · subst b
    have eq := p.2 i pi id
    rw [q.2 i pi id] at eq
    omega
  · have u := (q.1.before p.1 l).1
    have v := s.bound q.1 p.1 l
    have r := q.1.edge p.1 l
    rw [q.2 _ u v,p.2 _ u v] at r
    have := le _ u v
    omega

theorem Label.move (p : W.Label e a f) (q : W.Label e b g) (s : W.Core e)
    (pi : 1 ≤ i) (id : i ≤ W.d-1) (v : f i = W.h) (t : g i = W.h+1)
    (eq : ∀ j, 1 ≤ j → j ≤ W.d-1 → j ≠ i → f j = g j) :
    a < b ∧ W.U a b = W.h := by
  have ab := p.before q s pi id (by omega) (by
    intro j pj jd
    by_cases u : j = i
    · subst j
      omega
    exact Nat.le_of_eq (eq j pj jd u))
  have u := (p.1.before q.1 ab).1
  have w := s.bound p.1 q.1 ab
  have r := p.1.edge q.1 ab
  rw [p.2 _ u w,q.2 _ u w] at r
  have c : W.C0 e a b = i := by
    apply Classical.byContradiction
    intro ne
    have := eq _ u w ne
    omega
  rw [c] at r
  exact ⟨ab,by omega⟩

end Gap.World
end

/- 11. Recovering a forbidden cap -/
open PrefixETV
noncomputable section
namespace Gap.World
variable {W : World} {a b c e x y r i j k : Nat} {f g : Row}

/-- With j=h a chain reaches the constant h+1 row. With arbitrary j
the first coordinate is held fixed and the chain stops at k=1. -/
def tip (W : World) (j k : Nat) : Row :=
  fun i => if k < i then W.h+1 else if i = 1 then j else W.h

theorem Full.tip (p : W.Full e) (pj : 1 ≤ j) (jh : j ≤ W.h) (kd : k ≤ W.d-2) :
    ∃ x, W.Label e x (W.tip j k) := by
  have ph := W.ph
  have pd := W.pd
  apply p
  · constructor
    · intro i _ _
      unfold World.tip
      repeat' first | omega | split
    · intro i t _ _ _
      unfold World.tip
      repeat' first | omega | split
  · simp [World.tip,show k < W.d-1 by omega]

theorem Full.chain (p : W.Full e) (s : W.Core e)
    (pj : 1 ≤ j) (jh : j ≤ W.h) (kd : k ≤ W.d-1) (start : W.Label e x (W.tip j k))
    (rk : r ≤ k) (ok : r < k ∨ j = W.h) :
    ∃ v, W.Label e v (W.tip j (k-r)) ∧ W.Down x v r W.h := by
  have pd := W.pd
  induction r with
  | zero => exact ⟨_,start,down_zero _ _⟩
  | succ r ih =>
    obtain ⟨y,atY,old⟩ := ih (by omega) (.inl (by omega))
    obtain ⟨v,atV⟩ := p.tip pj jh (show k-(r+1) ≤ W.d-2 by omega)
    obtain ⟨yv,u⟩ := atY.move atV s (i:=k-r) (by omega) (by omega)
      (by unfold World.tip; repeat' first | omega | split)
      (by unfold World.tip; repeat' first | omega | split)
      (by intro i _ _ _; unfold World.tip; repeat' first | omega | rfl | split)
    exact ⟨v,atV,old.next yv atV.1.1.2 (Nat.le_of_eq u) (Nat.le_of_eq u.symm)⟩

theorem Down.finish (p : W.Down a b (W.d-2) W.h) (ya : W.Later a)
    (bc : b < c) (cn : c < W.N) : W.Long a c := by
  obtain ⟨x,v⟩ := p.add bc cn (W.ub bc).2
  rw [show W.d-2+1 = W.d-1 by have := W.pd; omega] at v
  exact ⟨ya.1,cn,x,b,v⟩

theorem Rare.small (p : W.Rare e a) (pi : 1 ≤ i) (id : i ≤ W.d-1) :
    W.out e a i ≤ W.h := by
  have q := (p.1.good (by omega : W.d-1 ≤ W.d)).2 _ _ pi id (Nat.le_refl _)
  have := p.2
  omega

theorem Rare.before (p : W.Rare e a) (s : W.Core e)
    (q : W.Label e x (W.tip W.h (W.d-2))) : a < x := by
  have pd := W.pd
  have h : W.Label e a (W.out e a) := ⟨p.1,fun _ _ _ => rfl⟩
  apply h.before q s (i:=W.d-1) (by omega) (by omega)
  · have := p.2
    simp [tip,show W.d-2 < W.d-1 by omega,this]
  · intro i pi id
    have := p.small pi id
    unfold tip
    repeat' first | omega | split

theorem Rare.selfLabel (p : W.Rare e a) (s : W.Core e) (more : e+1 < W.N) :
    W.Label e a (W.tip (W.out e a 1) (W.d-1)) := by
  refine ⟨p.1,?_⟩
  intro j pj jd
  by_cases h : j = 1
  · unfold tip
    rw [if_neg (Nat.not_lt_of_ge jd),if_pos h,h]
  have u := p.height s more
  have v := (W.tags a).2 2 j (by decide) (by omega) (by omega)
  have t := p.1.above pj (by omega)
  have le := p.small pj jd
  simp [tip,Nat.not_lt_of_ge jd,h]
  omega

theorem Label.greatest (p : W.Label e a (W.tip W.h 0)) (s : W.Core e)
    (q : W.Kept e b) : b ≤ a := by
  by_cases l : a < b
  · have u := (p.1.before q l).1
    have w := s.bound p.1 q l
    have r := p.1.edge q l
    rw [p.2 _ u w] at r
    have hi := (W.ub l).2
    simp [tip,show 0 < W.C0 e a b by omega] at r
    omega
  · omega

theorem Core.terminal (s : W.Core e) (p : W.Rare e a) (g : W.Full e) (last : W.N ≤ e+1) :
    False := by
  have ph := W.ph
  have pd := W.pd
  obtain ⟨x,q⟩ := g.tip (j:=W.h) (by omega) (by omega) (k:=W.d-2) (Nat.le_refl _)
  obtain ⟨v,r,path⟩ := g.chain s (by omega) (by omega) (by omega) q (Nat.le_refl _) (.inr rfl)
  have earlier : ∀ y, W.Kept e y → y < e := by
    rintro y ⟨⟨_,yn⟩,ne⟩
    omega
  have cap := path.finish q.1.1 (earlier _ r.1) s.ye.2
  exact p.stop s cap (p.before s q) (earlier _ q.1)

theorem Core.internal (s : W.Core e) (p : W.Rare e a) (g : W.Full e) (more : e+1 < W.N) :
    False := by
  have ph := W.ph
  have pd := W.pd
  have j1 : 1 ≤ W.out e a 1 := ((p.1.good (Nat.le_refl _)).1 1 (by decide) (by omega)).1
  have jh := p.small (by decide : 1 ≤ 1) (by omega)
  have q := p.selfLabel s more
  obtain ⟨v,r,path⟩ := g.chain s j1 jh (Nat.le_refl _) q (r:=W.d-2) (by omega) (.inl (by omega))
  obtain ⟨z,t⟩ := g.tip (j:=W.h) (by omega) (by omega) (k:=0) (by omega)
  have vz := r.before t s (i:=1) (by decide) (by omega)
    (by unfold tip; repeat' first | omega | split)
    (by intro j _ _; unfold tip; repeat' first | omega | split)
  have ez := t.greatest s (b:=e+1) ⟨⟨by have := s.ye.1; omega,more⟩,by omega⟩
  have hat := path.finish p.1.1 vz t.1.1.2
  have ze := s.left hat p.1.2 t.1.2
  omega

theorem Core.total (s : W.Core e) : W.N-W.L ≤ box (W.d-2) (W.h+1) + 1 := by
  apply Nat.le_of_not_lt
  intro many
  obtain ⟨a,p,g⟩ := s.big many
  by_cases more : e+1 < W.N
  · exact s.internal p g more
  · exact s.terminal p g (by omega)

theorem marked_bound (s : W.Near) : W.N-W.L ≤ choose (W.d+W.h-2) (W.d-2) + 1 := by
  have pd := W.pd
  by_cases ne : W.L < W.N
  · obtain ⟨e,p⟩ := s.core ne
    have b := p.total
    rwa [box_val _ _ (by omega),show W.d-2+(W.h+1)-1 = W.d+W.h-2 by omega] at b
  · omega

theorem one_gap (W : World) (len : W.L + 1 = choose (W.d+W.h-1) W.d) :
    W.N-W.L ≤ choose (W.d+W.h-2) (W.d-2)+1 ∧
    W.N ≤ choose (W.d+W.h-1) W.d + choose (W.d+W.h-2) (W.d-2) := by
  have pd := W.pd
  have ne := W.near_of_len (by rw [box_val _ _ (by omega),len]; exact Nat.le_refl _)
  have b := marked_bound ne
  exact ⟨b,by omega⟩

#print axioms marked_bound
#print axioms one_gap

end Gap.World
end
