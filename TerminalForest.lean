import Std
/- Terminal forest theorem. Lean 4.24.0, no Mathlib.
Points are indices in [0,N). A positive triple is a cup. Walk retains
both pairs of end vertices and measures the number of edges. Short uses
half-open intervals. The proof of the path rules S, T, L is in
World.take_s, World.take_t, World.take_l and World.all_rules.
World.bridge gives the separation for a source of the oriented overlap
graph. World.edge_bound sums this over components. The final statement
terminal_forest_bound assumes saturation only of the non-terminal points,
without imposing where any of them occur. See 终点森林.md.
-/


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

namespace PrefixETV

abbrev Sign := Nat → Nat → Nat → Bool
def flip (z : Sign) (a b c : Nat) : Bool := !(z a b c)

inductive Walk (z : Sign) : Nat → Nat → Nat → Nat → Nat → Prop where
  | one {a b} (lt : a < b) : Walk z a b a b 1
  | more {a b c e r f} (w : Walk z a b c e r) (lt : e < f)
    (turn : z c e f = true) : Walk z a b e f (r+1)

variable {z : Sign} {a b c e r f g N L d h lo i : Nat}

theorem Walk.order (w : Walk z a b c e r) :
    a < b ∧ b ≤ e ∧ c < e ∧ 1 ≤ r ∧ a ≤ c := by
  induction w with
  | one => omega
  | more _ _ _ ih => omega

theorem Walk.front (w : Walk z a b c e r) (lt : f < a)
    (p : z f a b = true) : Walk z f a c e (r+1) := by
  induction w with
  | one u => exact .more (.one lt) u p
  | more _ u t ih =>
    exact .more ih u t

def Short (z : Sign) (lower upper bound : Nat) :=
  ∀ ⦃a b c e r⦄, Walk z a b c e r → lower ≤ a → e < upper → r ≤ bound

def Separate (z : Sign) (N h d : Nat) :=
  ∀ ⦃a b c e f g⦄, Walk z a b c e h → Walk (flip z) a f g e d → e < N → False

theorem bounded (P : Nat → Prop) (B : Nat) :
    ∃ n, n ≤ B ∧ (n=0 ∨ P n) ∧ ∀ t, t ≤ B → P t → t ≤ n := by
  induction B with
  | zero => exact ⟨0,Nat.le_refl _,Or.inl rfl,fun _ h _ => h⟩
  | succ m ih =>
    by_cases hm : P (m+1)
    · exact ⟨m+1,Nat.le_refl _,Or.inr hm,fun _ h _ => h⟩
    obtain ⟨n,b,u,v⟩ := ih
    refine ⟨n,by omega,u,?_⟩
    intro t le pt
    have ne : t ≠ m+1 := fun eq => hm (eq ▸ pt)
    exact v t (by omega) pt

noncomputable def mx (P : Nat → Prop) (B : Nat) := Classical.choose (bounded P B)
theorem mx_le (P : Nat → Prop) (B : Nat) : mx P B ≤ B :=
  (Classical.choose_spec (bounded P B)).1
theorem mx_get {P : Nat → Prop} {B : Nat} (p : 0 < mx P B) : P (mx P B) :=
  (Classical.choose_spec (bounded P B)).2.1.resolve_left (Nat.ne_of_gt p)
theorem le_mx {P : Nat → Prop} {B : Nat} (le : r ≤ B) (pr : P r) :
    r ≤ mx P B := (Classical.choose_spec (bounded P B)).2.2 r le pr

def Tail (z : Sign) (N a b r : Nat) :=
  ∃ c e, Walk (flip z) a b c e r ∧ e < N
noncomputable def col (z : Sign) (N d a b : Nat) :=
  mx (Tail z N a b) d

theorem col_bounds (ab : a < b) (bn : b < N) (pd : 1 ≤ d) :
    1 ≤ col z N d a b ∧ col z N d a b ≤ d :=
  ⟨le_mx pd ⟨a,b,.one ab,bn⟩, mx_le _ _⟩

theorem mono_turn {t : Nat} (sc : Short (flip z) t N d) (ta : t ≤ a)
    (ab : a < b) (bc : b < c) (cn : c < N)
    (le : col z N d a b ≤ col z N d b c) : z a b c = true := by
  have pd := sc (.one bc) (by omega) cn
  have top := (col_bounds (z:=z) bc cn pd).1
  obtain ⟨x,y,cap,yn⟩ := mx_get top
  cases tt : z a b c with
  | true => rfl
  | false =>
    have newcap := cap.front ab (by simp [flip,tt])
    have ok := sc newcap ta yn
    have hh : col z N d b c + 1 ≤ col z N d a b :=
      le_mx ok ⟨x,y,newcap,yn⟩
    omega

def Last (z : Sign) (N d lo v i r : Nat) :=
  ∃ a b c, Walk z a b c v r ∧ lo ≤ a ∧ col z N d c v ≤ i

noncomputable def tag (z : Sign) (N d h lo v : Nat) : Row :=
  fun i => mx (Last z N d lo v i) (h-1) + 1

theorem valid_tag (ph : 1 ≤ h) : Good d h (tag z N d h lo f) := by
  constructor
  · intro j _ _
    have u := mx_le (Last z N d lo f j) (h-1)
    unfold tag
    omega
  · intro j k _ jk _
    unfold tag
    apply Nat.succ_le_succ
    by_cases p : 0 < mx (Last z N d lo f j) (h-1)
    · obtain ⟨a,b,c,w,al,lj⟩ := mx_get p
      exact le_mx (mx_le _ _) ⟨a,b,c,w,al,Nat.le_trans lj jk⟩
    · omega

theorem get_last (eq : tag z N d h lo f i = r+1) (pos : 1 ≤ r) :
    Last z N d lo f i r := by
  unfold tag at eq
  have rr := Nat.succ.inj eq
  rw [← rr] at pos ⊢
  exact mx_get pos

theorem extend_last {t : Nat} (sc : Short (flip z) t N d) (tl : t ≤ lo)
    (la : lo ≤ a) (ab : a < b) (bn : b < N)
    (eq : tag z N d h lo a i = r) (le : i ≤ col z N d a b) :
    ∃ x y, Walk z x y a b r ∧ lo ≤ x := by
  subst r
  unfold tag
  by_cases pos : 0 < mx (Last z N d lo a i) (h-1)
  · obtain ⟨x,y,c,w,xl,ci⟩ := mx_get pos
    have ca := w.order.2.2.1
    exact ⟨x,y,.more w ab (mono_turn sc (by have := w.order; omega) ca ab bn (Nat.le_trans ci le)),xl⟩
  · rw [show mx (Last z N d lo a i) (h-1) = 0 by omega]
    exact ⟨a,b,.one ab,la⟩

theorem strict_tag {t : Nat} (sc : Short (flip z) t N d)
    (su : Short z lo L (h-1)) (tl : t ≤ lo) (ln : L ≤ N) (la : lo ≤ a)
    (ab : a < b) (bl : b < L) :
    tag z N d h lo a (col z N d a b) < tag z N d h lo b (col z N d a b) := by
  obtain ⟨x,y,w,lx⟩ := extend_last (h:=h) sc tl la ab (by omega) rfl (Nat.le_refl _)
  have u := su w lx bl
  exact Nat.lt_succ_of_le (le_mx u ⟨x,y,a,w,lx,Nat.le_refl _⟩)

def Ranged (lower upper v : Nat) := lower ≤ v ∧ v < upper

theorem in_range {v : Nat} (mem : v ∈ List.range' lo (L-lo)) :
    Ranged lo L v := by
  obtain ⟨i,u,e⟩ := List.mem_range'.mp mem
  simp only [Nat.one_mul] at e
  unfold Ranged
  omega

-- The left endpoint for cap rank may be earlier than the one for cup rank.
theorem colored {t : Nat} (sc : Short (flip z) t N d)
    (su : Short z lo L (h-1)) (tl : t ≤ lo) (ln : L ≤ N) :
    ((List.range' lo (L-lo)).map (tag z N d h lo)).Pairwise (Diff d) := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (List.pairwise_lt_range' 1)
  intro a b ha hb ab
  obtain ⟨la,_⟩ := in_range ha
  obtain ⟨_,bl⟩ := in_range hb
  have pd := sc (.one ab) (Nat.le_trans tl la) (Nat.lt_of_lt_of_le bl ln)
  have hcol := col_bounds (z:=z) ab (Nat.lt_of_lt_of_le bl ln) pd
  exact ⟨col z N d a b,hcol.1,hcol.2,Nat.ne_of_lt
    (strict_tag sc su tl ln la ab bl)⟩

theorem grid_bound (sc : Short (flip z) lo N d)
    (su : Short z lo N (h-1)) (ph : 1 ≤ h) :
    N-lo ≤ box d h := by
  have diff := colored sc su (Nat.le_refl _) (Nat.le_refl _)
  have bygrid := count_grid d h _ (by
    intro v hv
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    exact valid_tag ph) diff
  simpa using bygrid

def Realized (z : Sign) (N d h L : Nat) (loc : Row → Nat) (x : Row) :=
  loc x < L ∧ ∀ j, 1 ≤ j → j ≤ d → tag z N d h 0 (loc x) j = x j

theorem full_grid (sc : Short (flip z) 0 N d)
    (su : Short z 0 L (h-1)) (ln : L ≤ N) (ph : 1 ≤ h)
    (full : L = box d h) :
    ∃ loc, ∀ x, Good d h x → Realized z N d h L loc x := by
  have diff := colored sc su (Nat.le_refl _) ln
  have existsloc : ∀ x, ∃ v, Good d h x →
      v < L ∧ ∀ j, 1 ≤ j → j ≤ d → tag z N d h 0 v j = x j := by
    intro x
    by_cases hx : Good d h x
    · obtain ⟨f,hf,eq⟩ := cover d h _ (by
        intro v hv
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
        exact valid_tag ph) diff (by simpa using full) x hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hf
      exact ⟨v,fun _ => ⟨(in_range hv).2,eq⟩⟩
    · exact ⟨0,fun hg => False.elim (hx hg)⟩
  exact ⟨fun f => Classical.choose (existsloc f),fun f => Classical.choose_spec (existsloc f)⟩

end PrefixETV


namespace PrefixETV

def TransitiveCup (z : Sign) (N : Nat) :=
  ∀ ⦃a b c f⦄, a < b → b < c → c < f → f < N →
    z a b c = true → z b c f = true → z a b f = true ∧ z a c f = true

def HasTriple (z : Sign) (N m i j k : Nat) :=
  ∃ x, x < N ∧ tag z N 3 m 0 x 1 = i ∧ tag z N 3 m 0 x 2 = j ∧ tag z N 3 m 0 x 3 = k

structure World where
  z : Sign
  N : Nat
  m : Nat
  size : 3 ≤ m
  cap : Short (flip z) 0 N 3
  cup : Short z 0 N (m-1)
  apart : Separate z N (m-1) 3
  trans : TransitiveCup z N
  sat : ∀ i j k, 1 ≤ i → i ≤ j → j ≤ k → k < m → HasTriple z N m i j k

namespace World

noncomputable section
variable (P : World) {a b c d f g x y z i j k r s : Nat}

def hue (x y : Nat) := col P.z P.N 3 x y
def EndCup (x y r : Nat) := ∃ a b, Walk P.z a b x y r
def up (x y : Nat) := mx (P.EndCup x y) (P.m-1)
def l (x : Nat) := tag P.z P.N 3 P.m 0 x 1
def mid (x : Nat) := tag P.z P.N 3 P.m 0 x 2
def rgt (x : Nat) := P.mid x + 1
def top (x : Nat) := tag P.z P.N 3 P.m 0 x 3
def Edge (x : Nat) := x < P.N ∧ P.top x = P.m
def Has (x i j k : Nat) := x < P.N ∧ P.l x = i ∧ P.mid x = j ∧ P.top x = k
def hit (x y : Nat) := ∃ a b, Walk P.z x a b y (P.m-1)
def grid (i j k : Nat) :=
  if h : 1 ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k < P.m then
    Classical.choose (P.sat i j k h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 0
def q (b s : Nat) := P.grid 1 (b-1) s
def dock (a s : Nat) := P.grid a s (P.m-1)

theorem at_grid (pi : 1 ≤ i) (ij : i ≤ j) (jk : j ≤ k) (km : k < P.m) :
    P.Has (P.grid i j k) i j k := by
  rw [grid,dif_pos ⟨pi,ij,jk,km⟩]
  exact Classical.choose_spec (P.sat i j k pi ij jk km)

theorem at_q (pb : 2 ≤ b) (bs : b-1 ≤ s) (sm : s < P.m) :
    P.Has (P.q b s) 1 (b-1) s :=
  P.at_grid (by decide) (by omega) bs sm

theorem at_dock (pa : 1 ≤ a) (as' : a ≤ s) (sm : s < P.m) :
    P.Has (P.dock a s) a s (P.m-1) :=
  P.at_grid pa as' (by omega) (by omega)

theorem levels (x : Nat) :
    1 ≤ P.l x ∧ P.l x ≤ P.mid x ∧ P.mid x ≤ P.top x ∧ P.top x ≤ P.m := by
  have mm := P.size
  have v : Good 3 P.m (tag P.z P.N 3 P.m 0 x) := valid_tag (by omega)
  exact ⟨(v.1 1 (by decide) (by decide)).1,v.2 1 2 (by decide) (by decide) (by decide),
    v.2 2 3 (by decide) (by decide) (by decide), (v.1 3 (by decide) (by decide)).2⟩

theorem ends (x : Nat) :
    1 ≤ P.l x ∧ P.l x < P.rgt x ∧ P.rgt x ≤ P.m+1 := by
  have t := P.levels x
  unfold rgt
  omega

theorem bounds (xy : x < y) (yn : y < P.N) :
    1 ≤ P.hue x y ∧ P.hue x y ≤ 3 :=
  col_bounds xy yn (by decide)

theorem up_between (xy : x < y) (yn : y < P.N) :
    tag P.z P.N 3 P.m 0 x (P.hue x y) ≤ P.up x y ∧
    P.up x y < tag P.z P.N 3 P.m 0 y (P.hue x y) := by
  obtain ⟨a,b,w,_⟩ := extend_last (h:=P.m) P.cap (Nat.le_refl _)
    (Nat.zero_le _) xy yn rfl (Nat.le_refl _)
  have hi := P.cup w (Nat.zero_le _) yn
  have low : tag P.z P.N 3 P.m 0 x (P.hue x y) ≤ P.up x y :=
    le_mx hi ⟨a,b,w⟩
  have good := (valid_tag (z:=P.z) (N:=P.N) (d:=3) (h:=P.m) (lo:=0) (f:=x)
    (by have := P.size; omega)).1 _ (P.bounds xy yn).1 (P.bounds xy yn).2
  have maxw : P.EndCup x y (P.up x y) := mx_get (Nat.le_trans good.1 low)
  obtain ⟨p,q,u⟩ := maxw
  exact ⟨low,Nat.lt_succ_of_le (le_mx (mx_le _ _) ⟨p,q,x,u,Nat.zero_le _,Nat.le_refl _⟩)⟩

theorem one (xy : x < y) (yn : y < P.N) (co : P.hue x y = 1) :
    P.l x ≤ P.up x y ∧ P.up x y < P.l y := by
  have a := P.up_between xy yn
  rw [co] at a
  exact a

theorem two (xy : x < y) (yn : y < P.N) (co : P.hue x y = 2) :
    P.mid x ≤ P.up x y ∧ P.up x y < P.mid y := by
  have a := P.up_between xy yn
  rw [co] at a
  exact a

theorem three (xy : x < y) (yn : y < P.N) (co : P.hue x y = 3) :
    P.top x ≤ P.up x y ∧ P.up x y < P.top y := by
  have a := P.up_between xy yn
  rw [co] at a
  exact a

theorem cases_hue (xy : x < y) (yn : y < P.N) :
    (P.hue x y = 1 ∧ P.l x ≤ P.up x y ∧ P.up x y < P.l y) ∨
    (P.hue x y = 2 ∧ P.mid x ≤ P.up x y ∧ P.up x y < P.mid y) ∨
    (P.hue x y = 3 ∧ P.top x ≤ P.up x y ∧ P.up x y < P.top y) := by
  have bnd := P.bounds xy yn
  have cs : P.hue x y = 1 ∨ P.hue x y = 2 ∨ P.hue x y = 3 := by omega
  rcases cs with t|t|t
  · exact .inl ⟨t,P.one xy yn t⟩
  · exact .inr (.inl ⟨t,P.two xy yn t⟩)
  · exact .inr (.inr ⟨t,P.three xy yn t⟩)

theorem earlier (xn : x < P.N) (_yn : y < P.N)
    (h1 : P.l x ≤ P.l y) (h2 : P.mid x ≤ P.mid y) (h3 : P.top x ≤ P.top y)
    (neq : P.l x < P.l y ∨ P.mid x < P.mid y ∨ P.top x < P.top y) :
    x < y := by
  rcases Nat.lt_trichotomy x y with v|v|v
  · exact v
  · subst x
    omega
  · have rev := P.cases_hue v xn
    omega

theorem cup_step (xy : x < y) (yz : y < z) (zn : z < P.N)
    (le : P.hue x y ≤ P.hue y z) : P.z x y z = true :=
  mono_turn P.cap (Nat.zero_le _) xy yz zn le

theorem cap_step (xy : x < y) (yz : y < z) (zn : z < P.N)
    (le : P.up y z ≤ P.up x y) : flip P.z x y z = true := by
  unfold flip
  cases tt : P.z x y z with
  | false => rfl
  | true =>
    have mm := P.size
    have lo : 1 ≤ P.up x y := le_mx (by omega) ⟨x,y,.one xy⟩
    obtain ⟨a,b,w⟩ := mx_get lo
    have u := w.more yz tt
    have good := P.cup u (Nat.zero_le _) zn
    have bad : P.up x y + 1 ≤ P.up y z := le_mx good ⟨a,b,u⟩
    omega

theorem forbid (xy : x < y) (yz : y < z) (zf : z < f) (fn : f < P.N)
    (a : P.up y z ≤ P.up x y) (b : P.up z f ≤ P.up y z)
    (cup : P.hit x f) : False := by
  obtain ⟨j,k,w⟩ := cup
  exact P.apart w (.more (.more (.one xy) yz
    (P.cap_step xy yz (by omega) a)) zf (P.cap_step yz zf fn b)) fn

theorem swap_first (xy : x < y) (yz : y < z) (zn : z < P.N)
    (trip : P.z x y z = true) : P.up x y ≤ P.up x z := by
  have mm := P.size
  have lo : 1 ≤ P.up x y := le_mx (by omega) ⟨x,y,.one xy⟩
  have alt : ∀ ⦃a b r⦄, Walk P.z a b x y r → ∃ u v, Walk P.z u v x z r := by
    intro a b r w
    cases w with
    | one => exact ⟨_,_,.one (by omega)⟩
    | more g _ t =>
      exact ⟨_,_,.more g (by omega) (P.trans g.order.2.2.1 xy yz zn t trip).1⟩
  obtain ⟨a,b,w⟩ := mx_get lo
  obtain ⟨u,v,r⟩ := alt w
  exact le_mx (P.cup r (Nat.zero_le _) zn) ⟨u,v,r⟩

theorem swap_last (xy : x < y) (yz : y < z) (zn : z < P.N)
    (trip : P.z x y z = true) (low : P.hue y z = 1) : P.hue x z = 1 := by
  have all : ∀ w, z < w → w < P.N → P.z x z w = true := by
    intro w zw wn
    have u := P.cup_step yz zw wn (by rw [low]; exact (P.bounds zw wn).1)
    exact (P.trans xy yz zw wn trip u).2
  have v := (P.bounds (Nat.lt_trans xy yz) zn).1
  have alt : ∀ ⦃a b c g r⦄, Walk (flip P.z) a b c g r →
      a = x → b = z → g < P.N → r = 1 := by
    intro a b c g r w
    induction w with
    | one => intros; rfl
    | more old lt turn ih =>
      intro ex ez gn
      subst a b
      have hs := ih rfl rfl (by omega)
      cases old with
      | one =>
        simp [flip,all _ lt gn] at turn
      | more old' _ _ =>
        have a' := old'.order
        omega
  obtain ⟨l,f,w,fn⟩ := mx_get v
  exact alt w rfl rfl fn

end
end World
end PrefixETV

namespace PrefixETV.World
noncomputable section

variable (P : World) {a b x y z i j k t : Nat}

def lane (a b t : Nat) : Nat := if t < a then 1 else if t+1 < b then 2 else 3

def Loc (a b t x : Nat) :=
  x < P.N ∧
  ((t < a ∧ P.l x = t ∧ P.mid x = a-1 ∧ P.top x = b-2) ∨
   (a ≤ t ∧ t+1 < b ∧ P.l x = a ∧ P.mid x = t ∧ P.top x = b-2) ∨
   (b ≤ t+1 ∧ P.l x = a ∧ P.mid x = b-1 ∧ P.top x = t))

theorem ribbon_step (ab : a < b)
    (xx : P.Loc a b t x) (yy : P.Loc a b (t+1) y) :
    x < y ∧ lane a b t ≤ P.hue x y ∧ P.hue x y ≤ lane a b (t+1) := by
  have xn := xx.1
  have yn := yy.1
  have ux := xx.2
  have uy := yy.2
  have lt : x < y := P.earlier xn yn (by omega) (by omega) (by omega) (by omega)
  have cs := P.cases_hue lt yn
  refine ⟨lt,?_,?_⟩
  all_goals
    unfold lane
    split
    · omega
    · split <;> omega

def rib (a b t : Nat) :=
  if t < a then P.grid t (a-1) (b-2)
  else if t+1 < b then P.grid a t (b-2)
  else P.grid a (b-1) t

theorem rib_loc (pa : 2 ≤ a) (ab : a < b) (bm : b ≤ P.m+1)
    (pt : 1 ≤ t) (tm : t < P.m) :
    P.Loc a b t (P.rib a b t) := by
  rw [rib]
  split
  · have u := P.at_grid (i:=t) (j:=a-1) (k:=b-2) pt (by omega) (by omega) (by omega)
    exact ⟨u.1,.inl ⟨by omega,u.2⟩⟩
  · split
    · have u := P.at_grid (i:=a) (j:=t) (k:=b-2) (by omega) (by omega) (by omega) (by omega)
      exact ⟨u.1,.inr (.inl ⟨by omega,by omega,u.2⟩)⟩
    · have u := P.at_grid (i:=a) (j:=b-1) (k:=t) (by omega) (by omega) (by omega) (by omega)
      exact ⟨u.1,.inr (.inr ⟨by omega,u.2⟩)⟩

theorem start_loc (pa : 2 ≤ a) (ab : a < b) (bm : b ≤ P.m+1) :
    P.Loc a b 1 (P.q a (b-2)) := by
  have u := P.at_q (b:=a) (s:=b-2) pa (by omega) (by omega)
  exact ⟨u.1,.inl ⟨pa,u.2⟩⟩

theorem ribbon (pa : 2 ≤ a) (ab : a < b) (bm : b ≤ P.m+1)
    (pt : 2 ≤ t) (tm : t ≤ P.m) (dest : P.Loc a b t y) :
    ∃ u v, Walk P.z (P.q a (b-2)) u v y (t-1) ∧ P.hue v y ≤ lane a b t := by
  induction t generalizing y with
  | zero => omega
  | succ k ih =>
    rw [Nat.add_sub_cancel]
    by_cases p : k = 1
    · subst k
      have u := P.ribbon_step ab (P.start_loc pa ab bm) dest
      exact ⟨_,_,.one u.1,u.2.2⟩
    have middle := P.rib_loc pa ab bm (by omega : 1 ≤ k) (by omega)
    have step := P.ribbon_step ab middle dest
    obtain ⟨u,v,w,le⟩ := ih (by omega) (by omega) middle
    have turn := P.cup_step w.order.2.2.1 step.1 dest.1 (Nat.le_trans le step.2.1)
    have ext := w.more step.1 turn
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at ext
    exact ⟨_,_,ext,step.2.2⟩

theorem principal (xe : P.Edge x) (pa : 2 ≤ P.l x) :
    P.hit (P.q (P.l x) (P.rgt x-2)) x := by
  have mm := P.size
  have u := P.ends x
  have dest : P.Loc (P.l x) (P.rgt x) P.m x :=
    ⟨xe.1,.inr (.inr ⟨u.2.2,rfl,rfl,xe.2⟩)⟩
  obtain ⟨a,b,w,_⟩ := P.ribbon pa u.2.1 u.2.2 (by omega) (Nat.le_refl _) dest
  exact ⟨a,b,w⟩

def jet (a b : Nat) := P.dock a (min (b-1) (P.m-1))

theorem jet_data (pa : 2 ≤ a) (ab : a < b) (am : a < P.m)
    (bm : b ≤ P.m+1) :
    P.Has (P.jet a b) a (min (b-1) (P.m-1)) (P.m-1) ∧
    P.Loc a b (P.m-1) (P.jet a b) := by
  have atj := P.at_dock (a:=a) (s:=min (b-1) (P.m-1)) (by omega) (by omega) (by omega)
  change P.Has (P.jet a b) _ _ _ at atj
  refine ⟨atj,atj.1,?_⟩
  obtain ⟨_,l,md,h⟩ := atj
  omega

theorem jet_extend (pa : 2 ≤ a) (ab : a < b) (am : a < P.m)
    (bm : b ≤ P.m+1) (lt : P.jet a b < y) (yn : y < P.N)
    (rb : P.rgt y ≤ b) (co : 2 ≤ P.hue (P.jet a b) y) :
    P.hit (P.q a (b-2)) y := by
  have mm := P.size
  obtain ⟨ok,loc⟩ := P.jet_data pa ab am bm
  obtain ⟨u,v,w,le⟩ := P.ribbon pa ab bm (by omega) (by omega) loc
  have lev : lane a b (P.m-1) ≤ P.hue (P.jet a b) y := by
    have cs := P.cases_hue lt yn
    have r := ok.2.2.1
    unfold rgt at rb
    unfold lane
    split
    · omega
    · split <;> omega
  have ext := w.more lt (P.cup_step w.order.2.2.1 lt yn (Nat.le_trans le lev))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ P.m-1)] at ext
  exact ⟨_,_,ext⟩

end
end PrefixETV.World

namespace PrefixETV.World
noncomputable section

variable (P : World) {a b c x y z i j k n : Nat}

def overlap (x y : Nat) := P.l x < P.rgt y ∧ P.l y < P.rgt x
def wins (x y : Nat) :=
  x = y ∨ (x < y ∧ P.hue x y = 1) ∨ (y < x ∧ P.hue y x = 2)

theorem comparable (xe : P.Edge x) (ye : P.Edge y) : P.wins x y ∨ P.wins y x := by
  obtain ⟨xn,tx⟩ := xe
  obtain ⟨yn,ty⟩ := ye
  unfold wins
  rcases Nat.lt_trichotomy x y with xy|xy|xy
  · have u := P.cases_hue xy yn
    omega
  · omega
  · have u := P.cases_hue xy xn
    omega

theorem repeat_hue (xe : P.Edge x) (ye : P.Edge y) (ze : P.Edge z)
    (xy : x < y) (yz : y < z) (ov : P.overlap x z) :
    (P.hue x y = 1 → P.hue y z = 1 → P.hue x z = 1) ∧
    (P.hue x y = 2 → P.hue y z = 2 → P.hue x z = 2) := by
  constructor
  · intro h1 h2
    exact P.swap_last xy yz ze.1 (P.cup_step xy yz ze.1 (by omega)) h2
  · intro h1 h2
    have inc := P.swap_first xy yz ze.1 (P.cup_step xy yz ze.1 (by omega))
    have lo := P.two xy ye.1 h1
    have hi := P.cases_hue (Nat.lt_trans xy yz) ze.1
    have tx := xe.2
    have tz := ze.2
    have size := ov.2
    unfold rgt at size
    omega

theorem triangle (xe : P.Edge x) (ye : P.Edge y) (ze : P.Edge z)
    (xy : P.overlap x y) (yz : P.overlap y z) (xz : P.overlap x z)
    (h1 : P.wins x y) (h2 : P.wins y z) : P.wins x z := by
  by_cases e : x=y
  · rw [e]; exact h2
  by_cases f : y=z
  · rw [← f]; exact h1
  by_cases g : x=z
  · exact .inl g
  have tail := P.comparable xe ze
  by_cases h : P.wins x z
  · exact h
  have h3 := tail.resolve_left h
  unfold wins at h1 h2 h3 h
  exfalso
  rcases Nat.lt_or_gt_of_ne e with p|p
  · rcases Nat.lt_or_gt_of_ne f with q|q
    · have r := P.repeat_hue xe ye ze p q xz
      exact (by omega : False)
    · rcases Nat.lt_or_gt_of_ne g with t|t
      · have r := P.repeat_hue xe ze ye t q xy
        exact (by omega : False)
      · have r := P.repeat_hue ze xe ye t p ⟨yz.2,yz.1⟩
        exact (by omega : False)
  · rcases Nat.lt_or_gt_of_ne g with q|q
    · have r := P.repeat_hue ye xe ze p q yz
      exact (by omega : False)
    · rcases Nat.lt_or_gt_of_ne f with t|t
      · have r := P.repeat_hue ye ze xe t q ⟨xy.2,xy.1⟩
        exact (by omega : False)
      · have r := P.repeat_hue ze ye xe t p ⟨xz.2,xz.1⟩
        exact (by omega : False)

theorem least_on (L : List Nat) (f : Nat → Nat) (ne : L ≠ []) :
    ∃ x ∈ L, ∀ y ∈ L, f x ≤ f y := by
  induction L with
  | nil => exact False.elim (ne rfl)
  | cons x L ih =>
    by_cases q : L = []
    · subst L
      exact ⟨x,by simp,by simp⟩
    obtain ⟨z,hz,low⟩ := ih q
    by_cases p : f x ≤ f z
    · refine ⟨x,by simp,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|mem
      · exact Nat.le_refl _
      · exact Nat.le_trans p (low _ mem)
    · refine ⟨z,List.mem_cons_of_mem _ hz,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|mem
      · omega
      · exact low _ mem

theorem source (L : List Nat) (ok : ∀ x ∈ L, P.Edge x) (ne : L ≠ []) :
    ∃ x ∈ L, ∀ y ∈ L, P.overlap x y → P.wins x y := by
  obtain ⟨a,ma,low⟩ := least_on L P.rgt ne
  let L' := L.erase a
  have back : ∀ y ∈ L', y ∈ L := fun _ m => List.mem_of_mem_erase m
  have split : ∀ y ∈ L, y = a ∨ y ∈ L' := by
    intro y my
    by_cases h : y=a
    · exact .inl h
    · exact .inr ((List.mem_erase_of_ne h).mpr my)
  by_cases emp : L' = []
  · refine ⟨a,ma,?_⟩
    intro y my _
    have eq : y = a := (split y my).resolve_right (by simp [emp])
    exact .inl eq.symm
  have shorter : L'.length < L.length := by
    have t : 0 < L.length := List.length_pos_of_mem ma
    unfold L'
    rw [List.length_erase_of_mem ma]
    omega
  obtain ⟨x,mx,win⟩ := source L' (fun y hy => ok y (back y hy)) emp
  have mlx := back x mx
  by_cases test : P.overlap x a ∧ ¬ P.wins x a
  · obtain ⟨cross,lose⟩ := test
    have ax := (P.comparable (ok a ma) (ok x mlx)).resolve_right lose
    refine ⟨a,ma,?_⟩
    intro y my ov
    rcases split y my with rfl|mt
    · exact .inl rfl
    have xy : P.overlap x y := ⟨Nat.lt_of_lt_of_le cross.1 (low _ my),
      Nat.lt_of_lt_of_le ov.2 (low _ mlx)⟩
    exact P.triangle (ok _ ma) (ok _ mlx) (ok _ my) ⟨cross.2,cross.1⟩ xy ov
      ax (win _ mt xy)
  · refine ⟨x,mlx,?_⟩
    intro y my ov
    rcases split y my with rfl|mt
    · exact Classical.byContradiction fun h => test ⟨ov,h⟩
    · exact win _ mt ov
termination_by L.length

end
end PrefixETV.World

namespace PrefixETV

structure Trail where
  v : Nat → Nat
  e : Nat → Nat

namespace Trail
def part (W : Trail) (a : Nat) : Trail :=
  ⟨fun i => W.v (a+i),fun i => W.e (a+i)⟩
def back (W : Trail) (a : Nat) : Trail :=
  ⟨fun i => W.v (a-i),fun i => W.e (a-(i+1))⟩

def Ends (W : Trail) (n : Nat) :=
  ∀ i, i ≤ n → W.v 0 ≤ W.v i ∧ W.v i ≤ W.v n
def Low (W : Trail) (n : Nat) :=
  W.v 0 < W.v n ∧ ∀ i, 1 ≤ i → i ≤ n → W.v n ≤ W.v i
end Trail

theorem first_at {a b : Nat} {p : Nat → Prop} (ab : a ≤ b) (pb : p b) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ p i ∧ ∀ j, a ≤ j → j < i → ¬ p j := by
  classical
  let l := (List.range' a (b+1-a)).filter (fun x => decide (p x))
  have mem : ∀ i, i ∈ l ↔ a ≤ i ∧ i ≤ b ∧ p i := by
    intro i
    simp [l,List.mem_range']
    constructor
    · rintro ⟨⟨k,h,rfl⟩,t⟩
      exact ⟨by omega,by omega,t⟩
    · rintro ⟨u,v,t⟩
      exact ⟨⟨i-a,by omega,by omega⟩,t⟩
  have hb := (mem b).mpr ⟨ab,Nat.le_refl _,pb⟩
  obtain ⟨i,hi,small⟩ := World.least_on l (fun k => k) (by intro eq; simp [eq] at hb)
  obtain ⟨u,v,t⟩ := (mem i).mp hi
  exact ⟨i,u,v,t,fun j l jlt pj => Nat.not_le_of_lt jlt
    (small _ ((mem j).mpr ⟨l,by omega,pj⟩))⟩

theorem last_at {a b : Nat} {p : Nat → Prop} (ab : a ≤ b) (pa : p a) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ p i ∧ ∀ j, i < j → j ≤ b → ¬ p j := by
  have hh : p (b-(b-a)) := by rw [show b-(b-a)=a by omega]; exact pa
  obtain ⟨i,_,bd,pv,first⟩ := first_at (p:=fun j => p (b-j)) (Nat.zero_le (b-a)) hh
  refine ⟨b-i,by omega,by omega,pv,?_⟩
  intro j lt le pj
  exact first (b-j) (Nat.zero_le _) (by omega) (by rw [show b-(b-j)=j by omega];exact pj)

namespace World
noncomputable section

variable (P : World) {W : Trail} {a b c u x f n i j k : Nat}

def connects (a b x : Nat) :=
  P.Edge x ∧ ((P.l x = a ∧ P.rgt x = b) ∨ (P.l x = b ∧ P.rgt x = a))

structure Path (P : World) (W : Trail) (n : Nat) : Prop where
  pos : 1 ≤ n
  adj : ∀ i, i < n → P.connects (W.v i) (W.v (i+1)) (W.e i)
  simple : ∀ ⦃i j⦄, i ≤ n → j ≤ n → W.v i = W.v j → i = j

def Sep (W : Trail) (n f : Nat) :=
  f < P.N ∧ ∀ i, i < n →
    (W.e i < f ∧ P.hue (W.e i) f = 2 ∧ P.up (W.e i) f ≤ W.v n - 2) ∨
    (f < W.e i ∧ P.hue f (W.e i) = 1)

theorem in_limits (p : P.Path W n) (lt : i ≤ n) :
    1 ≤ W.v i ∧ W.v i ≤ P.m+1 := by
  have pn := p.pos
  by_cases u : i = 0
  · subst i
    have z := (p.adj 0 pn).2
    have t := P.ends (W.e 0)
    omega
  · have z := (p.adj (i-1) (by omega)).2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at z
    have t := P.ends (W.e (i-1))
    omega

theorem at_first (p : P.Path W n) (lt : W.v 0 < W.v 1) :
    P.l (W.e 0) = W.v 0 ∧ P.rgt (W.e 0) = W.v 1 := by
  have h := (p.adj 0 p.pos).2
  simp at h
  have t := P.ends (W.e 0)
  omega

theorem end_first (p : P.Path W n) (en : W.Ends n) : W.v 0 < W.v 1 := by
  have h := (en 1 p.pos).1
  exact Nat.lt_of_le_of_ne h (fun ne => by
    have bad := p.simple (Nat.zero_le _) p.pos ne
    omega)

theorem end_last (p : P.Path W n) (en : W.Ends n) (lt : i < n) : W.v i < W.v n := by
  have h := (en i (by omega)).2
  exact Nat.lt_of_le_of_ne h (fun ne => by
    have bad := p.simple (by omega) (Nat.le_refl _) ne
    omega)

theorem initial (p : P.Path W n) (pi : 1 ≤ i) (lt : i ≤ n) : P.Path W i :=
  ⟨pi,fun j hj => p.adj j (by omega),fun {_ _} hi hj => p.simple (Nat.le_trans hi lt) (Nat.le_trans hj lt)⟩

theorem cut (p : P.Path W n) (ab : a < b) (bn : b ≤ n) : P.Path (W.part a) (b-a) := by
  constructor
  · omega
  · intro i lt
    exact p.adj (a+i) (by omega)
  · intro i j hi hj eq
    have bad := p.simple (i:=a+i) (j:=a+j) (by omega) (by omega) eq
    omega

theorem backward (p : P.Path W n) (ab : a < b) (bn : b ≤ n) :
    P.Path (W.back b) (b-a) := by
  constructor
  · omega
  · intro i lt
    have z := p.adj (b-(i+1)) (by omega)
    rw [show b-(i+1)+1 = b-i by omega] at z
    exact ⟨z.1,Or.symm z.2⟩
  · intro i j hi hj eq
    have bad := p.simple (i:=b-i) (j:=b-j) (by omega) (by omega) eq
    omega

theorem edge_unique (p : P.Path W n) (hi : i < n) (hj : j < n) :
    W.e i = W.e j → i = j := by
  intro eq
  have zi := (p.adj i hi).2
  have zj := (p.adj j hj).2
  rw [eq] at zi
  by_cases v : W.v i = W.v j
  · exact p.simple (by omega) (by omega) v
  · have t : W.v i = W.v (j+1) := by omega
    have u : W.v (i+1) = W.v j := by omega
    have w := p.simple (by omega) hj t
    have r := p.simple hi (by omega) u
    omega

theorem leading (p : P.Path W n) :
    ∃ i, i < n ∧ ∀ j, j < n → P.overlap (W.e i) (W.e j) → P.wins (W.e i) (W.e j) := by
  have pn := p.pos
  obtain ⟨x,hx,s⟩ := P.source ((List.range n).map W.e) (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact (p.adj _ (List.mem_range.mp hi)).1) (by
      intro eq
      have h := congrArg List.length eq
      simp at h
      omega)
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact ⟨i,List.mem_range.mp hi,fun j hj => s _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)⟩

end
end World
end PrefixETV

namespace PrefixETV.World
noncomputable section

variable (P : World) {W : Trail} {a b f x n i j k r : Nat}

def SRule (n : Nat) :=
  ∀ ⦃W : Trail⦄ ⦃f⦄, P.Path W n → W.Ends n → P.Sep W n f → f < W.e 0
def TRule (n : Nat) :=
  ∀ ⦃W : Trail⦄ ⦃f r⦄, P.Path W n → W.Ends n → P.Sep W n f →
    2 ≤ W.v 0 → W.v 0-1 ≤ r → r ≤ W.v n-2 →
    ∃ s j, r ≤ s ∧ s ≤ W.v n-2 ∧ j < n ∧ f < W.e j ∧ P.up f (W.e j) ≤ r ∧
      P.hit (P.q (W.v 0) s) (W.e j)
def LRule (n : Nat) :=
  ∀ ⦃W : Trail⦄ ⦃s⦄, P.Path W n → W.Low n → (∀ i, i ≤ n → W.v i ≤ P.m) →
    W.v 1-1 ≤ s → s < P.m →
    P.q (W.v n) s < W.e 0 ∧ P.hue (P.q (W.v n) s) (W.e 0) = 3

def leads (W : Trail) (n f : Nat) :=
  ∀ j, j < n → W.e j ≠ f ∧ (P.overlap f (W.e j) → P.wins f (W.e j))

theorem sep_of_win (_p : P.Path W n) (fe : P.Edge f) (rt : P.rgt f ≤ W.v n)
    (good : ∀ i, i < n → W.e i ≠ f ∧ P.wins f (W.e i)) :
    P.Sep W n f := by
  refine ⟨fe.1,?_⟩
  intro i hi
  obtain ⟨ne,h⟩ := good i hi
  rcases h with eq|⟨lt,co⟩|⟨lt,co⟩
  · exact (ne eq.symm).elim
  · exact .inr ⟨lt,co⟩
  · have u := P.two lt fe.1 co
    unfold rgt at rt
    exact .inl ⟨lt,co,by omega⟩

theorem no_bridge (p : P.Path W n)
    (earlier : ∀ k, k ≤ n → P.SRule k) (fe : P.Edge f)
    (start : W.v 0 ≤ P.l f) (finish : P.rgt f ≤ W.v n)
    (good : P.leads W n f) : False := by
  obtain ⟨b,_,bn,hb,under⟩ :=
    first_at (p:=fun k => P.rgt f ≤ W.v k) (Nat.zero_le _) finish
  have ltr := (P.ends f).2.1
  obtain ⟨a,_,ab,ha,over⟩ :=
    last_at (p:=fun k => W.v k ≤ P.l f) (Nat.zero_le b) start
  have alt : a < b := by
    by_cases h : a=b
    · subst a
      omega
    · omega
  have cv : (W.part a).v (b-a) = W.v b := by
    simp only [Trail.part,show a+(b-a)=b by omega]
  have en : (W.part a).Ends (b-a) := by
    intro i hi
    rw [cv]
    change W.v (a+0) ≤ W.v (a+i) ∧ W.v (a+i) ≤ W.v b
    by_cases q : i=0
    · subst i
      simp only [Nat.add_zero]
      omega
    by_cases u : a+i=b
    · rw [u,Nat.add_zero]
      omega
    have bd := under (a+i) (by omega) (by omega)
    have bd' := over (a+i) (by omega) (by omega)
    rw [Nat.add_zero]
    omega
  have cut := P.cut p alt bn
  have s : P.Sep (W.part a) (b-a) f := by
    apply P.sep_of_win cut fe (by rw [cv]; exact hb)
    intro j hj
    obtain ⟨ne,pre⟩ := good (a+j) (by omega)
    have adj := (p.adj (a+j) (by omega)).2
    have rel := (P.ends (W.e (a+j))).2.1
    have bd := under (a+j) (by omega) (by omega)
    have bd' := over (a+j+1) (by omega) (by omega)
    exact ⟨ne,pre ⟨by omega,by omega⟩⟩
  have before := earlier (b-a) (by omega) cut en s
  have opts := s.2 0 cut.pos
  rcases opts with h|h
  · omega
  · have inc := P.one before (cut.adj 0 cut.pos).1.1 h.2
    have ab0 := (P.at_first cut (P.end_first cut en)).1
    have u : (W.part a).v 0 = W.v a := rfl
    omega

theorem first_leads (p : P.Path W n) (lo : W.Low n)
    (ih : ∀ k, k < n → P.SRule k) :
    ∀ j, j < n → P.overlap (W.e 0) (W.e j) → P.wins (W.e 0) (W.e j) := by
  obtain ⟨i,hi,lead⟩ := P.leading p
  by_cases nz : i=0
  · subst i
    exact lead
  have e := p.adj i hi
  have ltr := (P.ends (W.e i)).2.1
  have a := lo.2 i (by omega) (by omega)
  have b := lo.2 (i+1) (by omega) hi
  have aux : ∀ j, j < n → j ≠ i → W.e j ≠ W.e i ∧
      (P.overlap (W.e i) (W.e j) → P.wins (W.e i) (W.e j)) :=
    fun j hj ne => ⟨fun eq => ne (P.edge_unique p hj hi eq),lead j hj⟩
  rcases e.2 with fwd|rev
  · have lt : i+1 < n := by
      by_cases w : i+1=n
      · rw [w] at fwd
        omega
      · omega
    have s := P.backward p lt (Nat.le_refl _)
    exfalso
    apply P.no_bridge s (fun k hk => ih k (by omega)) e.1
    · change W.v (n-0) ≤ _
      rw [Nat.sub_zero]; omega
    · change _ ≤ W.v (n-(n-(i+1)))
      rw [show n-(n-(i+1)) = i+1 by omega]
      omega
    · intro j hj
      exact aux (n-(j+1)) (by omega) (by omega)
  · exfalso
    have s := P.initial p (by omega : 1 ≤ i) (by omega)
    apply P.no_bridge s (fun k hk => ih k (by omega)) e.1
    · have v := lo.1
      omega
    · omega
    · intro j hj
      exact aux j (by omega) (by omega)

end
end PrefixETV.World

namespace PrefixETV.World
noncomputable section
variable (P : World) {W : Trail} {a b f x n i j k r : Nat}

theorem take_s (smallT : ∀ k, k < n → P.TRule k)
    (smallL : ∀ k, k < n → P.LRule k) : P.SRule n := by
  intro W f p en sep
  rcases sep.2 0 p.pos with earlier|later
  case inr => exact later.1
  obtain ⟨xf,co,hi⟩ := earlier
  have lb := (P.two xf sep.1 co).1
  have fst := P.at_first p (P.end_first p en)
  have hm : W.v 1-1 ≤ P.up (W.e 0) f := by
    unfold rgt at fst
    omega
  have pn := p.pos
  have big := (P.in_limits p (Nat.le_refl _)).2
  have e0 := (p.adj 0 pn).1
  by_cases eq : n = 1
  · subst n
    have := P.end_first p en
    have := (P.in_limits p (Nat.zero_le _)).1
    omega
  have ne : List.range' 1 n ≠ [] := by
    intro bad
    have t := congrArg List.length bad
    simp at t
    omega
  obtain ⟨t,mem,least⟩ := least_on _ W.v ne
  have L : ∀ j, 1 ≤ j → j ≤ n → W.v t ≤ W.v j := by
    intro j pj jn
    apply least
    exact List.mem_range'.mpr ⟨j-1,by omega,by omega⟩
  obtain ⟨q,hq,et⟩ := List.mem_range'.mp mem
  have lt := L 1 (by decide) pn
  have pt : 1 ≤ t := by omega
  have tn : t < n := by
    have a := P.end_last p en (by omega : 1 < n)
    by_cases w : t=n
    · rw [w] at lt
      omega
    · omega
  have less : W.v 0 < W.v t := by
    have le := (en t (by omega)).1
    exact Nat.lt_of_le_of_ne le (by
      intro z
      have u := p.simple (Nat.zero_le _) (by omega) z
      omega)
  have tv : 2 ≤ W.v t := by have := P.in_limits p (Nat.zero_le _); omega
  have tail := P.cut p tn (Nat.le_refl _)
  have last : (W.part t).v (n-t) = W.v n := by
    simp only [Trail.part,show t+(n-t)=n by omega]
  have ten : (W.part t).Ends (n-t) := by
    intro i it
    rw [last]
    exact ⟨L _ (by omega : 1 ≤ t+i) (by omega),(en (t+i) (by omega)).2⟩
  have tsep : P.Sep (W.part t) (n-t) f := by
    refine ⟨sep.1,?_⟩
    intro i he
    rw [last]
    exact sep.2 (t+i) (by omega)
  obtain ⟨s,u,rs,sn,un,fy,uy,cup⟩ := smallT _ (by omega) tail ten tsep tv
    (r:=P.up (W.e 0) f) (by change W.v t-1 ≤ _;omega) (by rw [last]; exact hi)
  have head := P.initial p pt (by omega : t ≤ n)
  rw [last] at sn
  have low : W.Low t := ⟨less,fun j hj jt => L j hj (by omega)⟩
  have vm : ∀ j, j ≤ t → W.v j ≤ P.m := by
    intro j jt
    have := P.end_last p en (by omega : j < n)
    omega
  obtain ⟨q0,q3⟩ := smallL _ tn head low vm (by omega : W.v 1-1 ≤ s) (by omega)
  have val := (P.at_q tv (by omega : W.v t-1 ≤ s) (by omega)).2.2.2
  have u0 := (P.three q0 e0.1 q3).1
  have bad := P.forbid q0 xf fy (tail.adj u un).1.1 (by omega) uy cup
  exact bad.elim

theorem take_t (sRule : ∀ k, k ≤ n → P.SRule k) : P.TRule n := by
  intro W f r p en sep pa ar rb
  have pn := p.pos
  have mm := P.size
  have before := sRule _ (Nat.le_refl _) p en sep
  have ae := P.at_first p (P.end_first p en)
  have am := (P.in_limits p (Nat.le_refl _)).2
  have an := P.end_last p en (by omega : 0 < n)
  by_cases amx : W.v 0 = P.m
  · have z := (p.adj 0 pn).1
    have u := (en 1 pn).2
    have h := (P.ends (W.e 0)).2.1
    have D := P.principal z (by omega)
    have ew : P.rgt (W.e 0) = W.v n := by omega
    rw [ae.1,ew] at D
    rcases sep.2 _ pn with late|late
    · omega
    · exact ⟨_,0,rb,Nat.le_refl _,pn,before,
        by have := P.one before z.1 late.2;omega,D⟩
  obtain ⟨t,_,tn,rt,small⟩ := first_at (p:=fun j => r+2 ≤ W.v j) (Nat.zero_le n)
    (by omega)
  have pt : 1 ≤ t := by
    by_cases h : t=0
    · subst t;omega
    · omega
  have sub := P.initial p pt tn
  have vs : W.v t ≤ W.v n := (en t tn).2
  have vm := Nat.le_trans vs am
  have suben : W.Ends t := by
    intro j jt
    refine ⟨(en j (by omega)).1,?_⟩
    by_cases w : j=t
    · subst j; exact Nat.le_refl _
    · have := small j (Nat.zero_le _) (by omega);omega
  have at' : W.v 0 < W.v t := P.end_last sub suben (by omega : 0 < t)
  have data := (P.jet_data pa at' (by omega) vm).1
  let d := P.jet (W.v 0) (W.v t)
  have dn : d < P.N := data.1
  have dl : P.l d = W.v 0 := data.2.1
  have dm : P.mid d ≤ W.v t-1 := Nat.le_trans (Nat.le_of_eq data.2.2.1)
    (Nat.min_le_left _ _)
  have dt : P.top d = P.m-1 := data.2.2.2
  have win : ∃ j, j < t ∧ f < W.e j ∧ d < W.e j ∧ 2 ≤ P.hue d (W.e j) := by
    apply Classical.byContradiction
    intro no
    have e0 := (p.adj 0 pn).1
    have le : W.e 0 < d := by
      by_cases lt : d < W.e 0
      · have cs := P.cases_hue lt e0.1
        exact (no ⟨0,pt,before,lt,by omega⟩).elim
      · have ne : d ≠ W.e 0 := by
          intro eq
          rw [eq,e0.2] at dt
          omega
        omega
    have badsep : P.Sep W t d := by
      refine ⟨dn,?_⟩
      intro j jt
      have ze := (sub.adj j jt).1
      have tag' := ze.2
      have l1 := (suben j (by omega)).1
      have l2 := (suben (j+1) jt).1
      have rel := (sub.adj j jt).2
      rcases Nat.lt_trichotomy (W.e j) d with ord|ord|ord
      · have tar := P.cases_hue ord dn
        exact .inl ⟨ord,by omega,by omega⟩
      · rw [ord] at tag';omega
      · have co := P.bounds ord ze.1
        have nope : ¬2 ≤ P.hue d (W.e j) := fun u => no ⟨j,jt,by omega,ord,u⟩
        exact .inr ⟨ord,by omega⟩
    have absurd := sRule _ tn sub suben badsep
    omega
  obtain ⟨j,jt,fy,dy,co⟩ := win
  have ye := (sub.adj j jt).1
  have r1 := suben j (by omega)
  have r2 := suben (j+1) jt
  have rel := (sub.adj j jt).2
  have v := (P.ends (W.e j)).2.1
  have hit := P.jet_extend pa at' (by omega) vm dy ye.1 (by omega) co
  have left := small j (Nat.zero_le _) jt
  have t1 : P.l (W.e j) ≤ r+1 := by omega
  have jn : j < n := by omega
  rcases sep.2 j jn with late|late
  · omega
  · have bnd := P.one fy ye.1 late.2
    exact ⟨W.v t-2,j,by omega,by omega,jn,fy,by omega,hit⟩

end
end PrefixETV.World

namespace PrefixETV.World
noncomputable section
variable (P : World) {W : Trail} {a b f x n i j k s t : Nat}

theorem not_first (xe : P.Edge x) (lt : P.l x < t) (tb : t ≤ P.rgt x)
    (bs : P.rgt x-1 ≤ s) (sm : s < P.m) :
    P.q t s < x ∧ 2 ≤ P.hue (P.q t s) x := by
  have size := P.ends x
  have ok := P.at_q (by omega : 2 ≤ t) (by omega : t-1 ≤ s) sm
  obtain ⟨qn,l,m,u⟩ := ok
  have r : P.rgt x = P.mid x+1 := rfl
  have hi := xe.2
  have qx := P.earlier qn xe.1 (by omega) (by omega) (by omega) (by omega)
  have opts := P.cases_hue qx xe.1
  refine ⟨qx,?_⟩
  by_cases pa : 2 ≤ P.l x
  · obtain ⟨rn,lr,mr,tr⟩ := P.at_q pa (by omega : P.l x-1 ≤ P.rgt x-2)
      (by omega)
    obtain ⟨pn,lp,mp,tp⟩ := P.at_q pa (by omega : P.l x-1 ≤ s) sm
    have rp := P.earlier rn pn (by omega) (by omega) (by omega) (by omega)
    have pq := P.earlier pn qn (by omega) (by omega) (by omega) (by omega)
    have ur := P.cases_hue rp pn
    have up' := P.cases_hue pq qn
    by_cases one : P.hue (P.q t s) x = 1
    · have uq := P.one qx xe.1 one
      exact (P.forbid rp pq qx xe.1 (by omega) (by omega) (P.principal xe pa)).elim
    · omega
  · omega

theorem descend (xe : P.Edge x) (lt : P.l x < t) (tb : t < P.rgt x)
    (bs : P.rgt x-1 ≤ s) (sm : s < P.m)
    (high : P.hue (P.q t (P.m-1)) x = 3) : P.hue (P.q t s) x = 3 := by
  have size := P.ends x
  have ms := P.size
  by_cases eq : s=P.m-1
  · rwa [eq]
  obtain ⟨un,lu,mu,tu⟩ := P.at_q (by omega : 2 ≤ t) (by omega : t-1 ≤ s-1)
    (by omega)
  obtain ⟨vn,lv,mv,tv⟩ := P.at_q (by omega : 2 ≤ t) (by omega : t-1 ≤ s) sm
  obtain ⟨wn,lw,mw,tw⟩ := P.at_q (by omega : 2 ≤ t) (by omega : t-1 ≤ P.m-1)
    (by omega)
  have uv := P.earlier un vn (by omega) (by omega) (by omega) (by omega)
  have vw := P.earlier vn wn (by omega) (by omega) (by omega) (by omega)
  have wx := (P.not_first xe lt (by omega : t ≤ P.rgt x)
    (by omega : P.rgt x-1 ≤ P.m-1) (by omega)).1
  have u1 := P.cases_hue uv vn
  have u2 := P.cases_hue vw wn
  have first := P.cup_step uv vw wn (by omega)
  have snd := P.cup_step vw wx xe.1 (by omega)
  have positive := (P.trans uv vw wx xe.1 first snd).1
  have vx := Nat.lt_trans vw wx
  have u3 := P.cases_hue vx xe.1
  have r : P.rgt x = P.mid x+1 := rfl
  have shape := P.levels x
  apply Classical.byContradiction
  intro bad
  have neg := P.cap_step uv vx xe.1 (by omega)
  simp [flip,positive] at neg

theorem take_l (smallS : ∀ k, k < n → P.SRule k)
    (smallT : ∀ k, k < n → P.TRule k) : P.LRule n := by
  intro W s p lo lim bs sm
  have pn := p.pos
  have hi := lim 1 pn
  have sz := (P.in_limits p (Nat.zero_le _)).1
  have mm := P.size
  have lt := lo.1
  have tb := lo.2 1 (by decide) pn
  have fst := P.at_first p (by omega)
  have ed := (p.adj 0 pn).1
  have ux := P.not_first ed (by omega : P.l (W.e 0) < W.v n)
    (by omega) (by omega : P.rgt (W.e 0)-1 ≤ s) sm
  refine ⟨ux.1,?_⟩
  by_cases eq : W.v n = W.v 1
  · have m0 : P.rgt (W.e 0) = P.mid (W.e 0)+1 := rfl
    have m1 := (P.at_q (by omega : 2 ≤ W.v n) (by omega : W.v n-1 ≤ s) sm).2.2.1
    have u := P.cases_hue ux.1 ed.1
    omega
  apply P.descend ed (by omega : P.l (W.e 0) < W.v n) (by omega) (by omega) sm
  have high := P.not_first ed (by omega : P.l (W.e 0) < W.v n)
    (by omega) (by omega : P.rgt (W.e 0)-1 ≤ P.m-1) (by omega)
  have opts := P.cases_hue high.1 ed.1
  apply Classical.byContradiction
  intro bad
  have co : P.hue (P.q (W.v n) (P.m-1)) (W.e 0) = 2 := by omega
  have u := P.two high.1 ed.1 co
  let r := P.up (P.q (W.v n) (P.m-1)) (W.e 0)
  have qb := P.at_q (by omega : 2 ≤ W.v n) (by omega : W.v n-1 ≤ P.m-1)
    (by omega)
  have m0 : P.rgt (W.e 0) = P.mid (W.e 0)+1 := rfl
  have lowr : W.v n-1 ≤ r := by have := qb.2.2.1;unfold r;omega
  have hir : r ≤ W.v 1-2 := by unfold r;omega
  obtain ⟨k,pk,kn,kb,under⟩ := last_at (p:=fun j => W.v 1 ≤ W.v j) pn
    (Nat.le_refl _)
  have nk : k < n := by
    by_cases v : k=n
    · rw [v] at kb;omega
    · omega
  have tail := P.backward p nk (Nat.le_refl _)
  have last : (W.back n).v (n-k) = W.v k := by
    simp only [Trail.back,show n-(n-k)=k by omega]
  have start : (W.back n).v 0 = W.v n := rfl
  have en : (W.back n).Ends (n-k) := by
    intro j jn
    rw [last,start]
    change W.v n ≤ W.v (n-j) ∧ W.v (n-j) ≤ W.v k
    refine ⟨lo.2 _ (by omega) (by omega),?_⟩
    by_cases same : n-j=k
    · rw [same];exact Nat.le_refl _
    · have h := under (n-j) (by omega) (by omega)
      omega
  have pre := P.first_leads p lo smallS
  have sep : P.Sep (W.back n) (n-k) (W.e 0) := by
    apply P.sep_of_win tail ed (by rw [last];omega)
    intro j hj
    let i := n-(j+1)
    change W.e i ≠ W.e 0 ∧ P.wins (W.e 0) (W.e i)
    have jk : k ≤ i := by unfold i;omega
    have it : i < n := by unfold i;omega
    have ne : W.e i ≠ W.e 0 :=
      fun z => by have := P.edge_unique p it pn z;omega
    have bd := lo.2 i (by omega) (by omega)
    have above := under (i+1) (by omega) it
    have s2 := (p.adj i it).2
    have ord := (P.ends (W.e i)).2.1
    exact ⟨ne,pre i it ⟨by omega,by omega⟩⟩
  obtain ⟨s',i,rs,sd,ik,xy,up,cup⟩ := smallT _ (by omega) tail en sep
    (by rw [start];omega) (r:=r) (by rw [start];exact lowr) (by rw [last];omega)
  rw [last] at sd
  rw [start] at cup
  have km := lim k kn
  obtain ⟨sn,sl,smid,stop⟩ := P.at_q (by omega : 2 ≤ W.v n) (by omega : W.v n-1 ≤ s')
    (by omega)
  obtain ⟨qn,ql,qmid,qtop⟩ := qb
  have sq := P.earlier sn qn (by omega) (by omega) (by omega) (by omega)
  have up0 := P.cases_hue sq qn
  exact P.forbid sq high.1 xy (tail.adj i ik).1.1 (by change r ≤ _;omega) up cup

theorem all_rules (n : Nat) : P.SRule n ∧ P.TRule n ∧ P.LRule n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have s := P.take_s (n:=n) (fun k lt => (ih k lt).2.1) (fun k lt => (ih k lt).2.2)
    have t := P.take_t (n:=n) (by
      intro k le
      rcases Nat.lt_or_eq_of_le le with lt|eq
      · exact (ih k lt).1
      · rwa [eq])
    exact ⟨s,t,P.take_l (fun k lt => (ih k lt).1) (fun k lt => (ih k lt).2.1)⟩

end
end PrefixETV.World

namespace PrefixETV.World
noncomputable section
variable (P : World) {G V : List Nat} {a b c e f i j n : Nat}

def reach (G : List Nat) (a b : Nat) :=
  a=b ∨ ∃ (W : Trail) (n : Nat), P.Path W n ∧ W.v 0 = a ∧ W.v n = b ∧
    ∀ i, i < n → W.e i ∈ G

theorem next (h : P.reach G a b) (edge : P.connects b c e) (mem : e ∈ G) :
    P.reach G a c := by
  rcases h with eq|⟨W,n,p,st,en,es⟩
  · subst a
    let R : Trail := ⟨fun i => if i=0 then b else c,fun _ => e⟩
    refine .inr ⟨R,1,⟨Nat.le_refl _,?_,?_⟩,rfl,rfl,fun _ _ => mem⟩
    · intro i hi
      have eq : i=0 := by omega
      subst i
      exact edge
    · intro i j hi hj eq
      have u := edge.2
      have lr := (P.ends e).2.1
      simp only [R] at eq
      repeat' first | omega | split at eq
  by_cases seen : ∃ i, i ≤ n ∧ W.v i = c
  · obtain ⟨k,kn,eq⟩ := seen
    by_cases z : k=0
    · subst k;exact .inl (st.symm.trans eq)
    exact .inr ⟨W,k,P.initial p (by omega) kn,st,eq,fun i hi => es i (by omega)⟩
  let R : Trail := ⟨fun i => if i ≤ n then W.v i else c,fun i => if i < n then W.e i else e⟩
  have endr : R.v (n+1) = c := by simp [R,show ¬ n+1 ≤ n by omega]
  refine .inr ⟨R,n+1,⟨by omega,?_,?_⟩,by simpa [R] using st,endr,?_⟩
  · intro i hi
    by_cases lt : i<n
    · simpa [R,lt,show i ≤ n by omega,show i+1 ≤ n by omega] using p.adj i lt
    have z : i=n := by omega
    subst i
    simpa [R,en,show ¬ n+1 ≤ n by omega] using edge
  · intro i j hi hj eq
    simp only [R] at eq
    split at eq
    next u =>
      split at eq
      next v => exact p.simple u v eq
      next => exact (seen ⟨i,u,eq⟩).elim
    next nu =>
      split at eq
      next v => exact (seen ⟨j,v,eq.symm⟩).elim
      next => omega
  · intro i hi
    by_cases lt : i < n
    · simpa [R,lt] using es i lt
    · simpa [R,lt] using mem

theorem bridge (fe : P.Edge f) (ok : ∀ x ∈ G, x ≠ f ∧
    (P.overlap f x → P.wins f x)) : ¬ P.reach G (P.l f) (P.rgt f) := by
  rintro (same|⟨W,n,p,st,en,es⟩)
  · exact Nat.ne_of_lt (P.ends f).2.1 same
  · exact P.no_bridge p (fun k _ => (P.all_rules k).1) fe (Nat.le_of_eq st)
      (Nat.le_of_eq en.symm) (fun i hi => ok _ (es i hi))

theorem edge_bound (G : List Nat) (V : List Nat) (nd : G.Nodup)
    (ok : ∀ e ∈ G, P.Edge e ∧ P.l e ∈ V ∧ P.rgt e ∈ V) (pos : 1 ≤ V.length) :
    G.length+1 ≤ V.length := by
  classical
  by_cases z : G = []
  · subst G;exact pos
  obtain ⟨f,fm,lead⟩ := P.source G (fun e he => (ok e he).1) z
  obtain ⟨fe,lf,rf⟩ := ok f fm
  let H := G.erase f
  have sub : ∀ x ∈ H, x ∈ G := fun _ m => List.mem_of_mem_erase m
  have disconnected : ¬ P.reach H (P.l f) (P.rgt f) := by
    apply P.bridge fe
    intro x hx
    refine ⟨?_,lead x (sub x hx)⟩
    intro eq
    subst x
    exact (List.Nodup.not_mem_erase nd) hx
  let flag := fun x => decide (P.reach H (P.l f) x)
  have first : flag (P.l f) = true :=
    decide_eq_true (show P.reach H (P.l f) (P.l f) from .inl rfl)
  have last : flag (P.rgt f) = false := decide_eq_false disconnected
  have constant : ∀ x ∈ H, flag (P.l x) = flag (P.rgt x) := by
    intro x hx
    have xe := (ok x (sub x hx)).1
    have eq : P.reach H (P.l f) (P.l x) ↔ P.reach H (P.l f) (P.rgt x) :=
      ⟨fun t => P.next t ⟨xe,.inl ⟨rfl,rfl⟩⟩ hx,fun t =>
        P.next t ⟨xe,.inr ⟨rfl,rfl⟩⟩ hx⟩
    simp only [flag,eq]
  have len : H.length+1 = G.length := by
    have := List.length_pos_of_mem fm
    unfold H
    rw [List.length_erase_of_mem fm]
    omega
  have aux (p : Nat → Bool) (pt : ∀ x ∈ H, p (P.l x) = p (P.rgt x))
      (v : Nat) (mv : v ∈ V) (pv : p v = true) :
      (H.filter (fun x => p (P.l x))).length+1 ≤ (V.filter p).length := by
    apply edge_bound
    · exact (nd.erase f).filter _
    · intro x hx
      obtain ⟨mh,ph⟩ := List.mem_filter.mp hx
      obtain ⟨xe,xl,xr⟩ := ok x (sub x mh)
      exact ⟨xe,List.mem_filter.mpr ⟨xl,ph⟩,List.mem_filter.mpr ⟨xr,(pt x mh).symm.trans ph⟩⟩
    · exact List.length_pos_of_mem (List.mem_filter.mpr ⟨mv,pv⟩)
  have left := aux flag constant _ lf first
  have right := aux (fun x => !(flag x))
    (fun x h => congrArg Bool.not (constant x h)) _ rf (by simp [last])
  change (H.filter (fun x => !(flag (P.l x)))).length+1 ≤
    (V.filter (fun x => !(flag x))).length at right
  have hs := cut_len (fun x => flag (P.l x)) H
  have vs := cut_len flag V
  omega
termination_by G.length
decreasing_by
  exact Nat.lt_of_le_of_lt (List.length_filter_le (fun x => p (P.l x)) H)
    (show H.length < G.length by omega)

end
end PrefixETV.World

namespace PrefixETV
noncomputable section

-- The set of points not ending any m-point cup.
def atTop (z : Sign) (N m v : Nat) :=
  decide (tag z N 3 m 0 v 3 = m)
def body (z : Sign) (N m : Nat) :=
  (List.range N).filter (fun x => !(atTop z N m x))

variable {z : Sign} {N m : Nat}

theorem ending_iff (mm : 3 ≤ m) (cu : Short z 0 N (m-1))
    {e : Nat} (en : e < N) :
    atTop z N m e = true ↔ ∃ a b c, Walk z a b c e (m-1) := by
  simp only [atTop,decide_eq_true_eq]
  constructor
  · intro high
    obtain ⟨a,b,c,w,_,_⟩ := get_last (r:=m-1)
      (by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)];exact high :
        tag z N 3 m 0 e 3 = m-1+1) (by omega)
    exact ⟨a,b,c,w⟩
  · rintro ⟨a,b,c,w⟩
    have bound := cu w (Nat.zero_le _) en
    have good := (col_bounds (z:=z) (d:=3) w.order.2.2.1 en (by decide)).2
    have max : m-1 ≤ mx (Last z N 3 0 e 3) (m-1) :=
      le_mx bound ⟨a,b,c,w,Nat.zero_le _,good⟩
    have le := mx_le (Last z N 3 0 e 3) (m-1)
    unfold tag
    omega

theorem fill (mm : 3 ≤ m) (cu : Short z 0 N (m-1)) (cap : Short (flip z) 0 N 3)
    (sat : (body z N m).length = choose (m+1) 3) :
    ∀ i j k, 1 ≤ i → i ≤ j → j ≤ k → k < m → HasTriple z N m i j k := by
  let rows := tag z N 3 m 0
  let Q := (body z N m).map rows
  have diff : Q.Pairwise (Diff 3) := by
    have aux := colored cap cu (Nat.le_refl _) (Nat.le_refl _)
    rw [Nat.sub_zero,← List.range_eq_range'] at aux
    apply List.pairwise_map.mpr
    exact (List.pairwise_map.mp aux).filter _
  have ok : ∀ x ∈ Q, Good 3 (m-1) x := by
    intro x hx
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp hx
    have ne := (List.mem_filter.mp mv).2
    simp [atTop] at ne
    change rows v 3 ≠ m at ne
    have gd : Good 3 m (rows v) := valid_tag (by omega)
    refine ⟨?_,gd.2⟩
    intro i pi ih
    have u := gd.2 i 3 pi ih (by decide)
    have h := gd.1 i pi ih
    have g := gd.1 3 (by decide) (by decide)
    omega
  have size : Q.length = box 3 (m-1) := by
    unfold Q
    rw [List.length_map,sat,box_val _ _ (by omega),show 3+(m-1)-1=m+1 by omega]
  intro i j k pi ij jk km
  let f := fun x : Nat => if x=1 then i else if x=2 then j else k
  have good : Good 3 (m-1) f := by
    constructor
    · intro a _ _
      unfold f
      repeat' first | omega | split
    · intro a b _ _ _
      unfold f
      repeat' first | omega | split
  obtain ⟨q,hq,eq⟩ := cover _ _ _ ok diff size f good
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
  exact ⟨v,List.mem_range.mp (List.mem_filter.mp hv).1,
    eq 1 (by decide) (by decide),eq 2 (by decide) (by decide),eq 3 (by decide) (by decide)⟩

theorem terminal_forest_bound (mm : 3 ≤ m) (cu : Short z 0 N (m-1))
    (cap : Short (flip z) 0 N 3) (tr : TransitiveCup z N) (sep : Separate z N (m-1) 3)
    (sat : (body z N m).length = choose (m+1) 3) :
    N ≤ choose (m+1) 3 + m := by
  let P : World := ⟨z,N,m,mm,cap,cu,sep,tr,fill mm cu cap sat⟩
  let E := (List.range N).filter (atTop z N m)
  let V := List.range' 1 (m+1)
  have mem : ∀ i, 1 ≤ i → i ≤ m+1 → i ∈ V := by
    intro i pi im
    apply List.mem_range'.mpr
    exact ⟨i-1,by omega,by omega⟩
  have ok : ∀ e ∈ E, P.Edge e ∧ P.l e ∈ V ∧ P.rgt e ∈ V := by
    intro e he
    obtain ⟨ne,t⟩ := List.mem_filter.mp he
    have h := P.ends e
    change 1 ≤ P.l e ∧ P.l e < P.rgt e ∧ P.rgt e ≤ m+1 at h
    exact ⟨⟨List.mem_range.mp ne,of_decide_eq_true t⟩,mem _ (by omega) (by omega),
      mem _ (by omega) (by omega)⟩
  have nn : E.Nodup := List.nodup_range.filter _
  have vlen : V.length = m+1 := List.length_range'
  have bd := P.edge_bound E V nn ok (by omega)
  have spl : E.length + (body z N m).length = N := by
    simpa using cut_len (atTop z N m) (List.range N)
  omega

end
end PrefixETV

#print axioms PrefixETV.ending_iff
#print axioms PrefixETV.World.bridge
#print axioms PrefixETV.terminal_forest_bound

