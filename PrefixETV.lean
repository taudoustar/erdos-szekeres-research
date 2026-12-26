import Std
/- A saturated initial interval in the three-layer Erdos-Tuza-Valtr problem.
Lean 4.24.0, standard library only.
Points are indices in [0,N), z = true on cup triples. Walk counts edges,
retaining both the initial and the final edge. Short uses [lower,upper).
Theorems shortened, marked_bound and prefix_bound are proved below.
For the planar interpretation and sharpness see 饱和前段.md.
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

def line (k t : Nat) : Row := fun i => if i = 1 then t else k
def stair (h j : Nat) : Row := fun i => if i = 1 then 1 else if 2 ≤ i ∧ i ≤ j then h-1 else h

structure Marks (z : Sign) (N d h L : Nat) (loc : Row → Nat) : Prop where
  top : ∀ t, 1 ≤ t → t ≤ h → Realized z N d h L loc (line h t)
  low : ∀ t, 1 ≤ t → t < h → Realized z N d h L loc (line (h-1) t)
  side : ∀ j, 1 ≤ j → j ≤ d → Realized z N d h L loc (stair h j)

structure Table (z : Sign) (N d h L : Nat) (loc : Row → Nat) : Prop extends
    Marks z N d h L loc where
  length : L ≤ N
  height : 2 ≤ h
  width : 2 ≤ d
  cap : Short (flip z) 0 N d
  cup : Short z 0 N h
  cut : Short z 0 L (h-1)
  sep : Separate z N h d

variable {z : Sign} {a b c e r f g N L d h i j k t : Nat} {loc : Row → Nat}

theorem line_good (d : Nat) (pt : 1 ≤ t) (tk : t ≤ k) (kh : k ≤ h) :
    Good d h (line k t) := by
  constructor
  · intro i _ _
    unfold line
    split <;> omega
  · intro i j _ _ _
    unfold line
    split <;> split <;> omega

theorem stair_good (d j : Nat) (ph : 2 ≤ h) :
    Good d h (stair h j) := by
  constructor
  · intro i _ _
    unfold stair
    split <;> try split
    all_goals omega
  · intro x y _ _ _
    unfold stair
    repeat' first | omega | split

theorem marks_of_full (sc : Short (flip z) 0 N d)
    (su : Short z 0 L (h-1)) (ln : L ≤ N) (ph : 2 ≤ h)
    (full : L = box d h) :
    ∃ loc, Marks z N d h L loc := by
  obtain ⟨p,all⟩ := full_grid sc su ln (by omega) full
  exact ⟨p,fun t pt th => all _ (line_good d pt th (Nat.le_refl _)),
    fun t pt th => all _ (line_good d pt (by omega) (by omega)),
    fun j _ _ => all _ (stair_good d j ph)⟩

variable (T : Table z N d h L loc)
include T

theorem realized_inc {x y : Row} (rx : Realized z N d h L loc x)
    (ry : Realized z N d h L loc y) (lt : loc x < loc y) :
    1 ≤ col z N d (loc x) (loc y) ∧ col z N d (loc x) (loc y) ≤ d ∧
    x (col z N d (loc x) (loc y)) < y (col z N d (loc x) (loc y)) := by
  have pd := T.width
  have bd := col_bounds (z:=z) lt (Nat.lt_of_lt_of_le ry.1 T.length) (by omega : 1 ≤ d)
  have inc := strict_tag T.cap T.cut (Nat.le_refl _) T.length (Nat.zero_le _) lt ry.1
  rw [rx.2 _ bd.1 bd.2,ry.2 _ bd.1 bd.2] at inc
  exact ⟨bd.1,bd.2,inc⟩

theorem realized_before {x y : Row} (rx : Realized z N d h L loc x)
    (ry : Realized z N d h L loc y) (pi : 1 ≤ i) (id' : i ≤ d)
    (lt : x i < y i) (le : ∀ j, 1 ≤ j → j ≤ d → x j ≤ y j) : loc x < loc y := by
  rcases Nat.lt_trichotomy (loc x) (loc y) with w|w|w
  · exact w
  · have u := rx.2 i pi id'
    rw [w,ry.2 i pi id'] at u
    omega
  · obtain ⟨p,q,r⟩ := realized_inc T ry rx w
    exact False.elim (Nat.not_lt_of_ge (le _ p q) r)

theorem axis {x y : Row} (rx : Realized z N d h L loc x)
    (ry : Realized z N d h L loc y) (pi : 1 ≤ i) (id' : i ≤ d)
    (lt : x i < y i) (eq : ∀ j, 1 ≤ j → j ≤ d → j ≠ i → x j = y j) :
    loc x < loc y ∧ col z N d (loc x) (loc y) = i := by
  have u := realized_before T rx ry pi id' lt (by
    intro j pj jd
    by_cases v : j = i
    · subst j
      omega
    · exact Nat.le_of_eq (eq j pj jd v))
  have r := realized_inc T rx ry u
  refine ⟨u,?_⟩
  apply Classical.byContradiction
  intro ne
  exact Nat.ne_of_lt r.2.2 (eq _ r.1 r.2.1 ne)

theorem step_line
    (get : ∀ u, 1 ≤ u → u ≤ k → Realized z N d h L loc (line k u))
    (pt : 1 ≤ t) (tk : t < k) :
    loc (line k t) < loc (line k (t+1)) ∧
    col z N d (loc (line k t)) (loc (line k (t+1))) = 1 := by
  have pd := T.width
  apply axis T (get t pt (by omega)) (get (t+1) (by omega) tk) (by decide) (by omega)
  · simp [line]
  · intro j _ _ ne
    simp [line,ne]

theorem run_line
    (get : ∀ u, 1 ≤ u → u ≤ k → Realized z N d h L loc (line k u))
    (pt : 2 ≤ t) (tk : t ≤ k) :
    Walk z (loc (line k 1)) (loc (line k 2)) (loc (line k (t-1))) (loc (line k t)) (t-1) ∧
    col z N d (loc (line k (t-1))) (loc (line k t)) = 1 := by
  induction t with
  | zero => omega
  | succ t ih =>
    have step := step_line T get (by omega : 1 ≤ t) tk
    rw [Nat.add_sub_cancel]
    refine ⟨?_,step.2⟩
    by_cases p : t = 1
    · subst t
      exact .one step.1
    obtain ⟨old,co⟩ := ih (by omega) (by omega)
    have bl := get (t+1) (by omega) tk
    have turn := mono_turn T.cap (Nat.zero_le _) old.order.2.2.1 step.1
      (Nat.lt_of_lt_of_le bl.1 T.length) (by rw [co,step.2]; exact Nat.le_refl _)
    have ext := old.more step.1 turn
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at ext
    exact ext

end PrefixETV

namespace PrefixETV

variable {z : Sign} {a b c e r f g N L d h i j k t : Nat} {loc : Row → Nat}

theorem stair_one (h : Nat) :
    stair h 1 = line h 1 := by
  funext i
  unfold stair line
  repeat' first | rfl | omega | split

variable (T : Table z N d h L loc)
include T

theorem step_side (pj : 2 ≤ j) (jd : j ≤ d) :
    loc (stair h j) < loc (stair h (j-1)) ∧
    col z N d (loc (stair h j)) (loc (stair h (j-1))) = j := by
  have ph := T.height
  apply axis T (T.side j (by omega) jd) (T.side (j-1) (by omega) (by omega)) (by omega) jd
  · unfold stair
    repeat' first | omega | split
  · intro k _ _ _
    unfold stair
    repeat' first | rfl | omega | split

theorem via_side (pj : 2 ≤ j) (jd : j ≤ d) :
    ∃ x y, Walk z x y (loc (stair h j)) (loc (stair h (j-1))) (h-1) := by
  have ph := T.height
  have row := T.side j (by omega) jd
  have step := step_side T pj jd
  have tg : tag z N d h 0 (loc (stair h j)) j = h-1 := by
    rw [row.2 j (by omega) jd]
    simp [stair,pj,show j ≠ 1 by omega]
  have ul := (T.side (j-1) (by omega) (by omega)).1
  obtain ⟨x,y,w,_⟩ := extend_last T.cap (Nat.le_refl _) (Nat.zero_le _)
    step.1 (Nat.lt_of_lt_of_le ul T.length) tg (Nat.le_of_eq step.2.symm)
  exact ⟨x,y,w⟩

theorem neg_side (pj : 3 ≤ j) (jd : j ≤ d) :
    flip z (loc (stair h j)) (loc (stair h (j-1))) (loc (stair h (j-1-1))) = true := by
  obtain ⟨x,y,w⟩ := via_side T (by omega) jd
  have lt := (step_side T (j:=j-1) (by omega) (by omega)).1
  have el := (T.side (j-1-1) (by omega) (by omega)).1
  unfold flip
  cases turn : z (loc (stair h j)) (loc (stair h (j-1))) (loc (stair h (j-1-1))) with
  | false => rfl
  | true =>
    have bad := T.cut (w.more lt turn) (Nat.zero_le _) el
    omega

theorem down_side (py : L ≤ a)
    (neg : flip z (loc (stair h 2)) (loc (stair h 1)) a = true)
    (pk : 2 ≤ k) (kd : k ≤ d) :
    Walk (flip z) (loc (stair h k)) (loc (stair h (k-1))) (loc (stair h 1)) a k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases q : k = 1
    · subst k
      have lt := (step_side T (by decide : 2 ≤ 2) kd).1
      have al := (T.side 1 (by decide) (by omega)).1
      exact .more (.one lt) (Nat.lt_of_lt_of_le al py) neg
    · have old := ih (by omega) (by omega)
      exact old.front (step_side T (by omega) kd).1 (neg_side T (by omega) kd)

theorem top_cup (la : L ≤ a) (an : a < N) :
    ∃ x, Walk z (loc (stair h 1)) x (loc (line h h)) a h := by
  have ph := T.height
  have pd := T.width
  have lt := Nat.lt_of_lt_of_le (T.top h (by omega) (Nat.le_refl _)).1 la
  obtain ⟨w,co⟩ := run_line T T.top ph (Nat.le_refl _)
  have le := (col_bounds (z:=z) lt an (by omega : 1 ≤ d)).1
  have u := w.more lt (mono_turn T.cap (Nat.zero_le _) w.order.2.2.1 lt an (by rwa [co]))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at u
  rw [stair_one h]
  exact ⟨_,u⟩

theorem low_cup :
    ∃ x y, Walk z (loc (stair h d)) x y (loc (line h h)) (h-1) := by
  have ph := T.height
  have pd := T.width
  have get : ∀ u, 1 ≤ u → u ≤ h-1 → Realized z N d h L loc (line (h-1) u) :=
    fun u pu uh => T.low u pu (by omega)
  have top := T.top h (by omega) (Nat.le_refl _)
  have lt := realized_before T (get (h-1) (by omega) (Nat.le_refl _))
    top (by decide : 1 ≤ 1) (by omega) (by simp [line];omega) (by
      intro i _ _
      unfold line
      repeat' first | omega | split)
  have eq : loc (stair h d) = loc (line (h-1) 1) := by
    have r := T.side d (by omega) (Nat.le_refl _)
    have v := get 1 (by decide) (by omega)
    rcases Nat.lt_trichotomy (loc (stair h d)) (loc (line (h-1) 1)) with u|u|u
    · obtain ⟨p,q,t⟩ := realized_inc T r v u
      simp [stair,line,q] at t
      repeat' first | omega | split at t
    · exact u
    · obtain ⟨p,q,t⟩ := realized_inc T v r u
      simp [stair,line,q] at t
      repeat' first | omega | split at t
  rw [eq]
  by_cases q : h = 2
  · subst h
    exact ⟨_,_,.one lt⟩
  obtain ⟨w,co⟩ := run_line T get (by omega) (Nat.le_refl _)
  have en := Nat.lt_of_lt_of_le top.1 T.length
  have le := (col_bounds (z:=z) lt en (by omega : 1 ≤ d)).1
  have ext := w.more lt (mono_turn T.cap (Nat.zero_le _) w.order.2.2.1 lt en (by rwa [co]))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ h-1)] at ext
  exact ⟨_,_,ext⟩

end PrefixETV

namespace PrefixETV

variable {z : Sign} {a b c e r f g N L d h : Nat} {loc : Row → Nat}

theorem shortened (T : Table z N d h L loc) :
    Short (flip z) L N (d-2) := by
  intro a b c e r w la en
  have ph := T.height
  have pd := T.width
  obtain ⟨ab,be,_,_,_⟩ := w.order
  have an : a < N := by omega
  have bn : b < N := by omega
  obtain ⟨x,u⟩ := top_cup T la an
  have wa := u.order.2.2.1
  have wt : flip z (loc (line h h)) a b = true := by
    unfold flip
    cases ww : z (loc (line h h)) a b with
    | false => rfl
    | true =>
      have bad := T.cup (u.more ab ww) (Nat.zero_le _) bn
      omega
  have big := w.front wa wt
  have cr := T.cap big (Nat.zero_le _) en
  by_cases more : r+1 < d
  · omega
  have re : r+1 = d := by omega
  rw [re] at big
  have sa := Nat.lt_of_lt_of_le (T.side 1 (by decide) (by omega)).1 la
  have t1 : z (loc (stair h 1)) a b = true := by
    cases v : z (loc (stair h 1)) a b with
    | true => rfl
    | false =>
      have ext := w.front sa (by simp [flip,v])
      rw [re] at ext
      obtain ⟨y,q⟩ := top_cup T (by omega : L ≤ e) en
      exact False.elim (T.sep q ext en)
  have t2 : flip z (loc (stair h 2)) (loc (stair h 1)) a = true := by
    unfold flip
    cases v : z (loc (stair h 2)) (loc (stair h 1)) a with
    | false => rfl
    | true =>
      obtain ⟨i,j,xw⟩ := via_side T (by decide : 2 ≤ 2) pd
      have bad := T.cup ((xw.more sa v).more ab t1) (Nat.zero_le _) bn
      omega
  have down := down_side T la t2 pd (Nat.le_refl _)
  obtain ⟨i,j,low⟩ := low_cup T
  have jw := low.order.2.2.1
  cases p : z j (loc (line h h)) a with
  | false =>
    have bad := T.cap (big.front jw (by simp [flip,p])) (Nat.zero_le _) en
    omega
  | true =>
    have ext := low.more wa p
    rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at ext
    exact False.elim (T.sep ext down an)

theorem marked_bound (T : Table z N d h L loc) :
    N-L ≤ choose (d+h-2) (d-2) := by
  have ph := T.height
  have pd := T.width
  have su : Short z L N (h+1-1) := by
    intro a b c e r w _ en
    exact T.cup w (Nat.zero_le _) en
  have bd := grid_bound (shortened T) su (by omega)
  rw [box_val _ _ (by omega), show d-2+(h+1)-1 = d+h-2 by omega] at bd
  exact bd

theorem prefix_bound (ph : 2 ≤ h) (pd : 2 ≤ d)
    (sc : Short (flip z) 0 N d) (su : Short z 0 N h)
    (sp : Separate z N h d) (cut : Short z 0 L (h-1)) (ln : L ≤ N)
    (full : L = choose (d+h-1) d) :
    N ≤ choose (d+h-2) d + choose (d+h-2) (d-1) + choose (d+h-2) (d-2) := by
  obtain ⟨loc,marks⟩ := marks_of_full sc cut ln ph
    (by rw [box_val _ _ (by omega),full])
  have bd := marked_bound (loc:=loc) (z:=z) (N:=N) (h:=h) (d:=d) (L:=L)
    ⟨marks,ln,ph,pd,sc,su,cut,sp⟩
  have split0 (x k : Nat) (px : 1 ≤ x) (pk : 1 ≤ k) :
      choose x k = choose (x-1) (k-1) + choose (x-1) k := by
    cases x with
    | zero => omega
    | succ x =>
      cases k with
      | zero => omega
      | succ k => rfl
  rw [split0 _ d (by omega) (by omega),
    show d+h-1-1 = d+h-2 by omega] at full
  omega

end PrefixETV
#print axioms PrefixETV.shortened
#print axioms PrefixETV.prefix_bound

