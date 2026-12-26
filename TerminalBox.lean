import Std
/- Terminal boxes in the three-layer counting problem, Lean 4.24.0.
See 终点方盒.md. Uses only Std. Points are the indices in [0,N).
A positive triple is a cup. Walk measures length by the number of edges.
The inserted label pin uses the rank along a cup (1 through m).
The k coordinates below the top label are weakly ordered; adding i-1 to
coordinate i yields the strict k-subset coordinates of the paper.
Space.no_block is the box obstruction. family_bound counts such families.
Here F k m is F_k(m+k-1) in the paper, evaluated by minimizing the
integer price certificates over all cutoff prices p.
Space.box_bound is formula (1), with denominators cleared.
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

namespace PrefixETV.Terminal
variable {k m i j a b : Nat} {f g l r : Row}

def Same (k : Nat) (f g : Row) := ∀ i, 1 ≤ i → i ≤ k → f i = g i

def Frame (k m : Nat) (l r : Row) :=
  (∀ i, 1 ≤ i → i ≤ k → 1 ≤ l i ∧ l i < r i ∧ r i ≤ m) ∧
  ∀ i, 1 ≤ i → i < k → r i ≤ l (i+1)+1

def Select (k : Nat) (l r f : Row) :=
  ∀ i, 1 ≤ i → i ≤ k → f i = l i ∨ f i = r i

def Represents (L : List Row) (k : Nat) (f : Row) :=
  ∃ x ∈ L, Same k x f

def Avoid (k m : Nat) (L : List Row) :=
  ∀ ⦃l r⦄, Frame k m l r →
  (∀ f, Good k m f → Select k l r f → Represents L k f) → False

theorem congr_good (hf : Good k m f) (eq : Same k f g) : Good k m g := by
  constructor
  · intro i hi ik
    rw [← eq i hi ik]
    exact hf.1 i hi ik
  · intro i j hi ij jk
    rw [← eq i hi (by omega), ← eq j (by omega) jk]
    exact hf.2 i j hi ij jk

theorem good_adj (bnd : ∀ i, 1 ≤ i → i ≤ k → 1 ≤ f i ∧ f i ≤ m)
    (adj : ∀ i, 1 ≤ i → i < k → f i ≤ f (i+1)) : Good k m f := by
  refine ⟨bnd,?_⟩
  intro i j hi ij jk
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega) (by omega)) (adj j (by omega) (by omega))

theorem Frame.left (fr : Frame k m l r) : Good k m l := by
  apply good_adj
  · intro i pi ik; have := fr.1 i pi ik; omega
  · intro i pi ik; have := fr.1 i pi (by omega); have := fr.2 i pi ik; omega

theorem Frame.right (fr : Frame k m l r) : Good k m r := by
  apply good_adj
  · intro i pi ik; have := fr.1 i pi ik; omega
  · intro i pi ik
    have := fr.1 (i+1) (by omega) ik
    have := fr.2 i pi ik
    omega

def put (k : Nat) (f : Row) (x : Nat) : Row := fun i => if i ≤ k then f i else x

theorem frame_ext (fr : Frame k (a+1) l r) (ab : a < b) (bm : b ≤ m)
    (pa : 1 ≤ a) : Frame (k+1) m (put k l a) (put k r b) := by
  constructor
  · intro i pi ik
    unfold put
    split
    · have := fr.1 i pi (by omega); omega
    · omega
  · intro i pi ik
    rw [put,if_pos (by omega : i ≤ k)]
    by_cases it : i < k
    · rw [put,if_pos (by omega : i+1 ≤ k)]; exact fr.2 i pi it
    · rw [put,if_neg (by omega : ¬ i+1 ≤ k)]
      exact (fr.1 i pi (by omega)).2.2

-- With a zero low choice, the last coordinate must equal b.
-- For such an extension we instead need k actual positions in [1,1].
theorem no_frame_one (fr : Frame k 1 l r) (pk : 1 ≤ k) : False := by
  have := fr.1 1 (by decide) pk
  omega

theorem unique_rep {L : List Row} (nd : L.Pairwise (Diff k))
    (hf : f ∈ L) (hg : g ∈ L) (eq : Same k f g) : f = g := by
  induction L with
  | nil => simp at hf
  | cons x L ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp nd
    rcases List.mem_cons.mp hf with rfl|a
    · rcases List.mem_cons.mp hg with rfl|b
      · rfl
      obtain ⟨i,pi,ik,d⟩ := head _ b
      exact (d (eq i pi ik)).elim
    rcases List.mem_cons.mp hg with rfl|b
    · obtain ⟨i,pi,ik,d⟩ := head _ a
      exact (d (eq i pi ik).symm).elim
    · exact ih tail a b
end PrefixETV.Terminal

namespace PrefixETV.Terminal

structure Space where
  z : Sign
  N : Nat
  m : Nat
  k : Nat
  size : 3 ≤ m
  pk : 1 ≤ k
  cap : Short (flip z) 0 N (k+1)
  cup : Short z 0 N (m-1)
  apart : Separate z N (m-1) (k+1)

namespace Space
noncomputable section
open Classical
variable (P : Space) {i j a b x y t r s : Nat} {f g : Row}

def hue (x y : Nat) := col P.z P.N (P.k+1) x y
def UpCup (x y r : Nat) := ∃ a b, Walk P.z a b x y r
def up (x y : Nat) := mx (P.UpCup x y) (P.m-1)
def mark (x : Nat) : Row := tag P.z P.N (P.k+1) P.m 0 x
def Has (x : Nat) (f : Row) := x < P.N ∧ Same (P.k+1) (P.mark x) f
def hit (f : Row) := ∃ x, P.Has x f
def loc (f : Row) := if h : P.hit f then Classical.choose h else 0
theorem at_loc (u : P.hit f) : P.Has (P.loc f) f := by
  rw [loc,dif_pos u]
  exact Classical.choose_spec u

theorem good (x : Nat) : Good (P.k+1) P.m (P.mark x) :=
  valid_tag (by have := P.size; omega)

theorem bounds (xy : x < y) (yn : y < P.N) :
    1 ≤ P.hue x y ∧ P.hue x y ≤ P.k+1 :=
  col_bounds xy yn (by omega)

theorem step (xy : x < y) (yn : y < P.N) :
    P.mark x (P.hue x y) ≤ P.up x y ∧ P.up x y < P.mark y (P.hue x y) := by
  obtain ⟨a,b,w,_⟩ := extend_last (h:=P.m) P.cap (Nat.le_refl _)
    (Nat.zero_le _) xy yn rfl (Nat.le_refl _)
  have hi := P.cup w (Nat.zero_le _) yn
  have low : P.mark x (P.hue x y) ≤ P.up x y := le_mx hi ⟨a,b,w⟩
  have bds := P.bounds xy yn
  have ok := (P.good x).1 _ bds.1 bds.2
  have maxw : P.UpCup x y (P.up x y) := mx_get (Nat.le_trans ok.1 low)
  obtain ⟨p,q,u⟩ := maxw
  exact ⟨low,Nat.lt_succ_of_le (le_mx (mx_le _ _) ⟨p,q,x,u,Nat.zero_le _,Nat.le_refl _⟩)⟩

theorem tagged (hx : P.Has x f) (hy : P.Has y g)
    (le : ∀ i, 1 ≤ i → i ≤ P.k+1 → f i ≤ g i) (ne : Diff (P.k+1) f g) :
    x < y ∧ 1 ≤ P.hue x y ∧ P.hue x y ≤ P.k+1 ∧
    f (P.hue x y) ≤ P.up x y ∧ P.up x y < g (P.hue x y) := by
  rcases Nat.lt_trichotomy x y with u|rfl|u
  · have ⟨l,r'⟩ := P.bounds u hy.1
    have s' := P.step u hy.1
    rw [hx.2 _ l r',hy.2 _ l r'] at s'
    exact ⟨u,l,r',s'⟩
  · obtain ⟨i,pi,id',d⟩ := ne
    exact (d ((hx.2 i pi id').symm.trans (hy.2 i pi id'))).elim
  · have ⟨l,r'⟩ := P.bounds u hx.1
    have s' := P.step u hx.1
    rw [hy.2 _ l r',hx.2 _ l r'] at s'
    have := le _ l r'
    omega

theorem just (hx : P.Has x f) (hy : P.Has y g)
    (pi : 1 ≤ i) (id' : i ≤ P.k+1) (lt : f i < g i)
    (same : ∀ j, 1 ≤ j → j ≤ P.k+1 → j ≠ i → f j = g j) :
    x < y ∧ f i ≤ P.up x y ∧ P.up x y < g i := by
  have le : ∀ j, 1 ≤ j → j ≤ P.k+1 → f j ≤ g j := by
    intro j pj jd
    by_cases eq : j=i
    · rw [eq];omega
    exact Nat.le_of_eq (same j pj jd eq)
  obtain ⟨xy,l,u,h⟩ := P.tagged hx hy le ⟨i,pi,id',Nat.ne_of_lt lt⟩
  by_cases eq : P.hue x y = i
  · rw [eq] at h;exact ⟨xy,h⟩
  have := same _ l u eq
  omega

theorem cap_step (xy : x < y) (yt : y < t) (tn : t < P.N)
    (le : P.up y t ≤ P.up x y) : flip P.z x y t = true := by
  unfold flip
  cases tt : P.z x y t with
  | false => rfl
  | true =>
    have mm := P.size
    have lo : 1 ≤ P.up x y := le_mx (by omega) ⟨x,y,.one xy⟩
    obtain ⟨a,b,w⟩ := mx_get lo
    have u := w.more yt tt
    have ok := P.cup u (Nat.zero_le _) tn
    have bad : P.up x y + 1 ≤ P.up y t := le_mx ok ⟨a,b,u⟩
    omega

theorem walk_seq {w : Sign} {d : Nat} (v : Nat → Nat) (pd : 1 ≤ d)
    (lt : ∀ i, i < d → v i < v (i+1))
    (turn : ∀ i, i+1 < d → w (v i) (v (i+1)) (v (i+2)) = true) :
    ∃ b, Walk w (v 0) b (v (d-1)) (v d) d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases z : d=0
    · subst d;exact ⟨v 1,.one (lt 0 (by decide))⟩
    obtain ⟨b,tr⟩ := ih (by omega) (fun _ l => lt _ (by omega)) (fun _ l => turn _ (by omega))
    have aux := turn (d-1) (by omega)
    rw [show d-1+1=d by omega,show d-1+2=d+1 by omega] at aux
    exact ⟨b,tr.more (lt d (by omega)) aux⟩

end
end Space
end PrefixETV.Terminal

namespace PrefixETV.Terminal.Space
noncomputable section
open Classical
variable (P : Space) {i j a b h x y t r s : Nat} {f g l u : Row}

def terminal (f : Row) := put P.k f P.m
def prev (f : Row) (i : Nat) := if i=1 then 1 else f (i-1)-1
def pin (f : Row) (r : Nat) : Row :=
  fun i => min (P.terminal f i) (max r (prev f i))

theorem top : P.terminal f (P.k+1) = P.m := by simp [terminal,put,show ¬ P.k+1 ≤ P.k by omega]

theorem term_eq (ik : i ≤ P.k) : P.terminal f i = f i := by simp [terminal,put,ik]

theorem valid_term (hf : Good P.k P.m f) : Good (P.k+1) P.m (P.terminal f) := by
  constructor
  · intro i pi ik
    by_cases h : i ≤ P.k
    · rw [P.term_eq h];exact hf.1 i pi h
    · rw [show i=P.k+1 by omega,P.top];have := P.size;omega
  · intro i j pi ij jk
    unfold terminal put
    split <;> split
    · exact hf.2 i j pi ij (by omega)
    · exact (hf.1 i pi (by omega)).2
    · omega
    · exact Nat.le_refl _

theorem prev_bounds (hf : Good P.k P.m f) (pi : 1 ≤ i) (id' : i ≤ P.k+1) :
    prev f i ≤ P.terminal f i ∧ prev f i < P.m := by
  have G := P.valid_term hf
  have a := G.1 i pi id'
  have mm := P.size
  unfold prev
  split
  · omega
  · have b := G.2 (i-1) i (by omega) (by omega) id'
    rw [P.term_eq (by omega : i-1 ≤ P.k)] at b
    omega

theorem pin_first (hf : Good P.k P.m f) (p : 2 ≤ f 1)
    (pi : 1 ≤ i) (id' : i ≤ P.k+1) : P.pin f 1 i = prev f i := by
  have h := P.prev_bounds hf pi id'
  have l : 1 ≤ prev f i := by
    unfold prev
    split
    · omega
    · have := hf.2 1 (i-1) (by decide) (by omega) (by omega)
      omega
  unfold pin;omega

theorem pin_top (hf : Good P.k P.m f) (pi : 1 ≤ i) (id' : i ≤ P.k+1) :
    P.pin f P.m i = P.terminal f i := by
  have := (P.valid_term hf).1 i pi id'
  unfold pin;omega

theorem pin_good (hf : Good P.k P.m f) (pr : 1 ≤ r) (rm : r < P.m) :
    Good (P.k+1) (P.m-1) (P.pin f r) := by
  have g := P.valid_term hf
  constructor
  · intro i pi id'
    have := g.1 i pi id'
    have := P.prev_bounds hf pi id'
    unfold pin;omega
  · intro i j pi ij jk
    have := g.2 i j pi ij jk
    unfold pin
    by_cases st : i=1
    · simp only [st] at *
      rw [show prev f 1=1 by simp [prev]]
      omega
    · have y := hf.2 (i-1) (j-1) (by omega) (by omega) (by omega)
      rw [prev,prev,if_neg st, if_neg (by omega : j ≠ 1)]
      omega

def Pivot (f : Row) (r i : Nat) :=
  1 ≤ i ∧ i ≤ P.k+1 ∧ r < P.terminal f i ∧
  ∀ j, 1 ≤ j → j < i → P.terminal f j ≤ r

theorem pivot (rm : r < P.m) : ∃ i, P.Pivot f r i := by
  have aux : ∀ n, 1 ≤ n → n ≤ P.k+1 → r < P.terminal f n → ∃ i, P.Pivot f r i := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro pn nn rn
      by_cases ex : ∃ j, 1 ≤ j ∧ j < n ∧ r < P.terminal f j
      · obtain ⟨j,pj,jn,rj⟩ := ex
        exact ih j jn pj (by omega) rj
      refine ⟨n,pn,nn,rn,?_⟩
      intro j pj jn
      exact Nat.le_of_not_gt (fun h => ex ⟨j,pj,jn,h⟩)
  exact aux (P.k+1) (by omega) (by omega) (by rwa [P.top])

theorem pin_invert (hf : Good P.k P.m f) (pv : P.Pivot f r i)
    (pj : 1 ≤ j) (jk : j ≤ P.k) :
    f j = if j < i then P.pin f r j else P.pin f r (j+1) + 1 := by
  obtain ⟨pi,ik,a,b'⟩ := pv
  split
  · have u' := b' j pj (by omega)
    unfold pin
    rw [P.term_eq jk] at u' ⊢
    omega
  · have l := (P.valid_term hf).2 i j pi (by omega) (by omega)
    rw [P.term_eq jk] at l
    have u' := P.prev_bounds hf (by omega : 1 ≤ j+1) (by omega)
    have eq : prev f (j+1) = f j-1 := by simp [prev,show j ≠ 0 by omega]
    rw [eq] at u'
    have mon := (P.valid_term hf).2 j (j+1) pj (by omega) (by omega)
    rw [P.term_eq jk] at mon
    unfold pin
    rw [eq]
    have v := hf.1 j pj jk
    omega

theorem jump (pr : 1 ≤ r) (rm : r < P.m) :
    Diff (P.k+1) (P.pin f r) (P.pin f (r+1)) := by
  obtain ⟨i,pi,id',top',less⟩ := P.pivot (f:=f) (r:=r) rm
  have lo : prev f i ≤ r := by
    unfold prev
    split
    · omega
    · have := less (i-1) (by omega) (by omega)
      rw [P.term_eq (by omega : i-1 ≤ P.k)] at this
      omega
  exact ⟨i,pi,id',by unfold pin;omega⟩

end
end PrefixETV.Terminal.Space

namespace PrefixETV.Terminal.Space
noncomputable section
open Classical
variable (P : Space) {i j a b h x y t r s : Nat} {f g l u : Row}

def Complete (f : Row) :=
  P.hit (P.terminal f) ∧
  (2 ≤ f 1 → ∀ r, 1 ≤ r → r < P.m → P.hit (P.pin f r))

theorem relabel (xg : P.Has x g) (eq : Same (P.k+1) g f) : P.Has x f :=
  ⟨xg.1,fun i pi ik => (xg.2 i pi ik).trans (eq i pi ik)⟩

theorem unique (xf : P.Has x f) (yf : P.Has y f) : x = y := by
  have uniq : ∀ a b, P.Has a f → P.Has b f → ¬a<b := by
    intro a b af bf ab
    have h' := P.step ab bf.1
    have c := P.bounds ab bf.1
    rw [af.2 _ c.1 c.2,bf.2 _ c.1 c.2] at h'
    omega
  have := uniq _ _ xf yf
  have := uniq _ _ yf xf
  omega

theorem same_hit (ex : P.hit g) (eq : Same (P.k+1) g f) : P.hit f := by
  obtain ⟨x,p⟩ := ex
  exact ⟨x,P.relabel p eq⟩

theorem same_complete (c : P.Complete g) (eq : Same P.k g f) :
    P.Complete f := by
  have mm := P.pk
  have te : Same (P.k+1) (P.terminal g) (P.terminal f) := by
    intro i pi ik
    unfold terminal put
    split
    · exact eq i pi (by omega)
    · rfl
  refine ⟨P.same_hit c.1 te,?_⟩
  intro p r pr rm
  have q := c.2 (by rw [eq 1 (by decide) mm];exact p) r pr rm
  apply P.same_hit q
  intro i pi ik
  unfold pin prev
  rw [te i pi ik]
  split
  · rfl
  · rw [eq (i-1) (by omega) (by omega)]

theorem pins (hf : Good P.k P.m f) (c : P.Complete f) (p : 2 ≤ f 1)
    (pr : 1 ≤ r) (rm : r ≤ P.m) : P.hit (P.pin f r) := by
  by_cases eq : r=P.m
  · subst r
    exact P.same_hit c.1 (fun i pi ik => (P.pin_top hf pi ik).symm)
  exact c.2 p r pr (by omega)

theorem along (hf : Good P.k P.m f) (c : P.Complete f) (p : 2 ≤ f 1)
    (pr : 1 ≤ r) (rm : r < P.m) :
    let x := P.loc (P.pin f r)
    let y := P.loc (P.pin f (r+1))
    x < y ∧ 1 ≤ P.hue x y ∧ P.hue x y ≤ P.k+1 ∧
      r < P.terminal f (P.hue x y) ∧ prev f (P.hue x y) ≤ r := by
  have a := P.at_loc (P.pins hf c p pr (by omega))
  have b := P.at_loc (P.pins hf c p (r:=r+1) (by omega) rm)
  have ⟨xy,l',r',s'⟩ := P.tagged a b (fun i _ _ => by unfold pin;omega) (P.jump pr rm)
  have helper : ∀ i, P.pin f r i < P.pin f (r+1) i →
      r < P.terminal f i ∧ prev f i ≤ r := by
    intro i v
    unfold pin at v
    omega
  exact ⟨xy,l',r',helper _ (Nat.lt_of_le_of_lt s'.1 s'.2)⟩

theorem principal (hf : Good P.k P.m f) (c : P.Complete f) (p : 2 ≤ f 1)
    (xs : P.Has x (prev f)) (yt : P.Has y (P.terminal f)) :
    ∃ b a, Walk P.z x b a y (P.m-1) := by
  have mm := P.size
  let V := fun i => P.loc (P.pin f (i+1))
  have real : ∀ i, i ≤ P.m-1 → P.Has (V i) (P.pin f (i+1)) :=
    fun i _ => P.at_loc (P.pins hf c p (by omega) (by omega))
  have L : ∀ i, i < P.m-1 → V i < V (i+1) :=
    fun i hi => (P.along hf c p (r:=i+1) (by omega) (by omega)).1
  have turns : ∀ i, i+1 < P.m-1 → P.z (V i) (V (i+1)) (V (i+2)) = true := by
    intro i hi
    apply mono_turn P.cap (Nat.zero_le _) (L i (by omega)) (L (i+1) hi)
      (real (i+2) hi).1
    let a := P.hue (V i) (V (i+1))
    let b := P.hue (V (i+1)) (V (i+2))
    have h1 := (P.along hf c p (r:=i+1) (by omega) (by omega)).2
    have h2 := (P.along hf c p (r:=i+2) (by omega) (by omega)).2
    change 1 ≤ a ∧ a ≤ P.k+1 ∧ i+1 < P.terminal f a ∧ prev f a ≤ i+1 at h1
    change 1 ≤ b ∧ b ≤ P.k+1 ∧ i+2 < P.terminal f b ∧ prev f b ≤ i+2 at h2
    change a ≤ b
    apply Nat.le_of_not_gt
    intro ba
    have mon := (P.valid_term hf).2 b (a-1) (by omega) (by omega) (by omega)
    rw [P.term_eq (by omega : a-1 ≤ P.k)] at mon
    rw [prev,if_neg (by omega : a ≠ 1)] at h1
    omega
  obtain ⟨b,tr⟩ := walk_seq V (by omega : 1 ≤ P.m-1) L turns
  have a := real 0 (by omega)
  have z := real (P.m-1) (Nat.le_refl _)
  rw [show P.m-1+1=P.m by omega] at z
  have p0 := P.unique (P.relabel a (fun i pi ik => P.pin_first hf p pi ik)) xs
  have pn := P.unique (P.relabel z (fun i pi ik => P.pin_top hf pi ik)) yt
  rw [p0,pn] at tr
  exact ⟨_,_,tr⟩

end
end PrefixETV.Terminal.Space

namespace PrefixETV.Terminal.Space
noncomputable section
open Classical
variable (P : Space) {i j a b h x y t r s : Nat} {f g l u : Row}

def Block (l u : Row) :=
  ∀ f, Good P.k P.m f → Select P.k l u f → P.Complete f

def Gate (l u : Row) (h : Nat) :=
  1 ≤ h ∧ h ≤ P.k+1 ∧ prev u h < P.terminal l h

theorem gate_first (z : P.Gate l u h)
    (e : h=1) : 2 ≤ l 1 := by
  subst h
  have := z.2.2
  rw [P.term_eq P.pk,prev,if_pos rfl] at this
  omega

theorem gate_adj (z : P.Gate l u h) (ph : 2 ≤ h) (hk : h ≤ P.k) :
    u (h-1) ≤ l h := by
  have := z.2.2
  rw [P.term_eq hk,prev,if_neg (by omega : h ≠ 1)] at this
  omega

def mix (l u : Row) (h a b : Nat) : Row :=
  fun i => if (a ≤ i ∧ i < h) ∨ b ≤ i then u i else l i

theorem mix_ok (fr : Frame P.k P.m l u) (z : P.Gate l u h)
    (_ah : a ≤ h) (_hb : h ≤ b) :
    Good P.k P.m (mix l u h a b) ∧ Select P.k l u (mix l u h a b) := by
  refine ⟨good_adj ?_ ?_,?_⟩
  · intro i pi ik
    have := fr.1 i pi ik
    unfold mix;split <;> omega
  · intro i pi ik
    have := fr.1 i pi (by omega)
    have := fr.1 (i+1) (by omega) ik
    have := fr.2 i pi ik
    have m : i+1=h → u i ≤ l (i+1) := by
      intro eq
      subst h
      exact P.gate_adj z (by omega) ik
    unfold mix
    split <;> split <;> omega
  · intro i pi ik; unfold mix;split <;> simp

theorem mixed_start (fr : Frame P.k P.m l u) (z : P.Gate l u h)
    (_hb : h ≤ b) : 2 ≤ mix l u h 1 b 1 := by
  have := fr.1 1 (by decide) P.pk
  have := P.gate_first z
  have := z.1
  unfold mix
  split <;> omega

def plus (l u : Row) (h j : Nat) : Row := prev (mix l u h 1 (j-1))
def minus (l u : Row) (h j : Nat) : Row :=
  P.terminal (mix l u h j (P.k+1))

def label (l u : Row) (h j : Nat) : Row :=
  if j ≤ h then P.minus l u h j else plus l u h j

def point (l u : Row) (h j : Nat) := P.loc (P.label l u h j)

theorem meet (fr : Frame P.k P.m l u) (blk : P.Block l u)
    (z : P.Gate l u h) (_pj : 1 ≤ j) :
    P.Has (P.point l u h j) (P.label l u h j) := by
  apply P.at_loc
  unfold label
  split
  · obtain ⟨v,s'⟩ := P.mix_ok fr z (by omega : j ≤ h) z.2.1
    exact (blk _ v s').1
  · have hb : h ≤ j-1 := by omega
    obtain ⟨v,s'⟩ := P.mix_ok fr z z.1 hb
    have st := P.mixed_start fr z hb
    exact P.same_hit ((blk _ v s').2 st 1 (by decide) (by have := P.size;omega))
      (fun _ pi ik => P.pin_first v st pi ik)

theorem at_low (l u : Row) (h : Nat) :
    Same (P.k+1) (P.label l u h h) (P.terminal l) := by
  intro i pi ik
  rw [label,if_pos (Nat.le_refl _)]
  unfold minus terminal put
  split
  · unfold mix;split <;> first | rfl | omega
  · rfl

theorem at_high (l u : Row) (h : Nat) :
    Same (P.k+1) (P.label l u h (h+1)) (prev u) := by
  intro i pi ik
  rw [label,if_neg (by omega : ¬h+1 ≤ h)]
  unfold plus prev
  split
  · rfl
  · rw [mix,if_pos (by omega)]

theorem at_begin (l u : Row) (h : Nat) :
    P.label l u h (P.k+2) = prev (mix l u h 1 (P.k+1)) ∨ P.k+2 ≤ h := by
  by_cases v : P.k+2 ≤ h
  · exact Or.inr v
  left
  rw [label,if_neg v];rfl

theorem bridge (fr : Frame P.k P.m l u) (blk : P.Block l u) :
    ∃ h, P.Gate l u h ∧ P.point l u h (h+1) < P.point l u h h ∧
      prev u h ≤ P.up (P.point l u h (h+1)) (P.point l u h h) ∧
      P.up (P.point l u h (h+1)) (P.point l u h h) < P.terminal l h := by
  have pk := P.pk
  have hu := blk u fr.right (fun _ _ _ => Or.inr rfl)
  have hl := blk l fr.left (fun _ _ _ => Or.inl rfl)
  have p : 2 ≤ u 1 := by have := fr.1 1 (by decide) pk;omega
  have mm := P.size
  have hq := P.at_loc (P.same_hit (hu.2 p 1 (by decide) (by omega))
    (f:=prev u) (fun i pi ik => P.pin_first fr.right p pi ik))
  have hx := P.at_loc hl.1
  have le : ∀ i, 1 ≤ i → i ≤ P.k+1 → prev u i ≤ P.terminal l i := by
    intro i pi ik
    by_cases f1 : i=1
    · subst i; rw [P.term_eq pk,prev,if_pos rfl]
      exact (fr.1 1 (by decide) pk).1
    rw [prev,if_neg f1]
    by_cases em : i=P.k+1
    · subst i;rw [P.top,Nat.add_sub_cancel]
      have := fr.1 P.k pk (Nat.le_refl _);omega
    have h' := fr.2 (i-1) (by omega) (by omega)
    rw [show i-1+1=i by omega] at h'
    rw [P.term_eq (by omega : i ≤ P.k)]
    omega
  have ne : Diff (P.k+1) (prev u) (P.terminal l) := by
    refine ⟨P.k+1,by omega,by omega,?_⟩
    rw [P.top,prev,if_neg (by omega : P.k+1 ≠ 1),Nat.add_sub_cancel]
    have := fr.1 P.k pk (Nat.le_refl _)
    omega
  obtain ⟨lt,a',b',lo,hi⟩ := P.tagged hq hx le ne
  let h := P.hue (P.loc (prev u)) (P.loc (P.terminal l))
  have z : P.Gate l u h := ⟨a',b',Nat.lt_of_le_of_lt lo hi⟩
  have eq1 := P.unique (P.relabel (P.meet fr blk z (by omega : 1 ≤ h+1)) (P.at_high l u h)) hq
  have eq2 := P.unique (P.relabel (P.meet fr blk z z.1) (P.at_low l u h)) hx
  refine ⟨h,z,?_⟩
  rw [eq1,eq2]
  exact ⟨lt,lo,hi⟩

end
end PrefixETV.Terminal.Space

namespace PrefixETV.Terminal.Space
noncomputable section
open Classical
variable (P : Space) {i j a b h x y t r s : Nat} {f g l u : Row}

def low (l u : Row) (h j : Nat) :=
  if j < h then l j else if j=h then prev u j else prev l j
def high (l u : Row) (h j : Nat) :=
  if j < h then u j else if j=h then P.terminal l j else prev u j
def Center (l u : Row) (h : Nat) :=
  P.point l u h (h+1) < P.point l u h h ∧
  prev u h ≤ P.up (P.point l u h (h+1)) (P.point l u h h) ∧
  P.up (P.point l u h (h+1)) (P.point l u h h) < P.terminal l h

theorem placed (fr : Frame P.k P.m l u) (blk : P.Block l u)
    (z : P.Gate l u h) (ht : P.Center l u h) (pj : 1 ≤ j) (jk : j ≤ P.k+1) :
    P.point l u h (j+1) < P.point l u h j ∧
    low l u h j ≤ P.up (P.point l u h (j+1)) (P.point l u h j) ∧
    P.up (P.point l u h (j+1)) (P.point l u h j) < P.high l u h j := by
  have src := P.meet fr blk z (by omega : 1 ≤ j+1)
  have dst := P.meet fr blk z pj
  have hh := z.1
  have hk := z.2.1
  unfold low high
  rcases Nat.lt_trichotomy j h with lt|eq|gt
  · rw [if_pos lt,if_pos lt]
    rw [label,if_pos (by omega : j+1 ≤ h)] at src
    rw [label,if_pos (by omega : j ≤ h)] at dst
    have jk' : j ≤ P.k := by omega
    have p : P.minus l u h (j+1) j = l j := by
      rw [minus,P.term_eq jk',mix,if_neg (by omega)]
    have q : P.minus l u h j j = u j := by
      rw [minus,P.term_eq jk',mix,if_pos (by omega)]
    have step := P.just src dst pj jk (by rw [p,q];exact (fr.1 j pj jk').2.1) (by
      intro i pi ik ne
      unfold minus terminal put
      split
      · unfold mix
        split <;> split <;> first | rfl | omega
      · rfl)
    rwa [p,q] at step
  · subst j;simpa [Center] using ht
  · rw [if_neg (by omega : ¬j<h),if_neg (by omega : ¬j<h),
        if_neg (by omega : j ≠ h),if_neg (by omega : j ≠ h)]
    rw [label,if_neg (by omega : ¬ j+1 ≤ h)] at src
    rw [label,if_neg (by omega : ¬ j ≤ h)] at dst
    have p : plus l u h (j+1) j = prev l j := by
      unfold plus prev
      split
      · rfl
      · rw [mix,if_neg (by omega)]
    have q : plus l u h j j = prev u j := by
      unfold plus prev
      split
      · rfl
      · rw [mix,if_pos (by omega)]
    have step := P.just src dst pj jk (by
      rw [p,q,prev,prev,if_neg (by omega : j≠1),if_neg (by omega : j≠1)]
      have := fr.1 (j-1) (by omega) (by omega)
      omega) (by
        intro i pi ik ne
        unfold plus prev
        split
        · rfl
        · unfold mix
          split <;> split <;> first | rfl | omega)
    rwa [p,q] at step

theorem between (fr : Frame P.k P.m l u) (z : P.Gate l u h)
    (pj : 1 ≤ j) (jk : j ≤ P.k) : P.high l u h j ≤ low l u h (j+1)+1 := by
  have hp := z.1
  unfold high low
  by_cases le : j+1 < h
  · rw [if_pos (by omega : j < h),if_pos le]
    exact fr.2 j pj (by have := z.2.1;omega)
  by_cases eq : j+1=h
  · rw [if_pos (by omega : j<h),if_neg le,if_pos eq,prev,if_neg (by omega : j+1 ≠ 1),Nat.add_sub_cancel]
    omega
  have eqp : prev l (j+1) = l j-1 := by simp [prev,show j≠0 by omega]
  rw [if_neg (by omega : ¬j<h),if_neg le,if_neg eq,eqp]
  by_cases eq' : j=h
  · rw [if_pos eq',P.term_eq jk];omega
  rw [if_neg eq',prev,if_neg (by omega : j ≠ 1)]
  have b' := fr.2 (j-1) (by omega) (by omega)
  rw [show j-1+1=j by omega] at b'
  omega

theorem no_block (fr : Frame P.k P.m l u) (blk : P.Block l u) : False := by
  obtain ⟨h,z,hc⟩ := P.bridge fr blk
  have hh := z.1
  have hk := z.2.1
  let V := fun i => P.point l u h (P.k+2-i)
  have lt : ∀ i, i < P.k+1 → V i < V (i+1) := by
    intro i ik
    have lt := (P.placed fr blk z hc (j:=P.k+1-i) (by omega) (by omega)).1
    unfold V
    rwa [show P.k+2-i=P.k+1-i+1 by omega,show P.k+2-(i+1)=P.k+1-i by omega]
  have turn : ∀ i, i+1 < P.k+1 → flip P.z (V i) (V (i+1)) (V (i+2)) = true := by
    intro i ik
    have a := P.placed fr blk z hc (j:=P.k-i) (by omega) (by omega)
    have b' := P.placed fr blk z hc (j:=P.k-i+1) (by omega) (by omega)
    have c := P.between fr z (j:=P.k-i) (by omega) (by omega)
    have n := (P.meet fr blk z (by omega : 1 ≤ P.k-i)).1
    unfold V
    rw [show P.k+2-(i+2)=P.k-i by omega,show P.k+2-(i+1)=P.k-i+1 by omega,
      show P.k+2-i=P.k-i+1+1 by omega]
    exact P.cap_step b'.1 a.1 n (by omega)
  obtain ⟨b,cap'⟩ := walk_seq V (by omega : 1 ≤ P.k+1) lt turn
  unfold V at cap'
  rw [Nat.sub_zero,show P.k+2-(P.k+1)=1 by omega] at cap'
  have p := P.meet fr blk z (by omega : 1 ≤ P.k+2)
  have q := P.meet fr blk z (by decide : 1 ≤ 1)
  rw [(P.at_begin l u h).resolve_right (by omega)] at p
  rw [label,if_pos hh,minus] at q
  have ⟨v,w⟩ := P.mix_ok fr z hh hk
  obtain ⟨x,y,cup'⟩ := P.principal v (blk _ v w) (P.mixed_start fr z hk) p q
  exact P.apart cup' cap' q.1

theorem avoid_box {L : List Row}
    (complete : ∀ f ∈ L, P.Complete f) : Avoid P.k P.m L := by
  intro l r fr ex
  apply P.no_block fr
  intro f hf sel
  obtain ⟨g,hg,eq⟩ := ex f hf sel
  exact P.same_complete (complete g hg) eq

end
end PrefixETV.Terminal.Space

namespace PrefixETV.Terminal
noncomputable section
open Classical
variable {L : List Row} {k m p c e i j b n : Nat} {x y l r : Row}

def sumN : Nat → (Nat → Nat) → Nat
 | 0,_ => 0
 | n+1,f => sumN n f + f n

theorem sumLe {f g : Nat → Nat} (le : ∀ i, i<n → f i ≤ g i) :
    sumN n f ≤ sumN n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [sumN,sumN]
    exact Nat.add_le_add (ih (fun _ b => le _ (by omega))) (le n (by omega))

theorem sumAdd (n : Nat) (f g : Nat → Nat) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN,ih]; omega

theorem sumConst (n c : Nat) : sumN n (fun _ => c) = n*c := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,ih,Nat.succ_mul]

def bit (B : Prop) := if B then 1 else 0

theorem bitLe {A B : Prop} (e : A → B) : bit A ≤ bit B := by
  unfold bit;split <;> split <;> grind

theorem strictSum {f g : Nat → Nat} (le : ∀ i, i<n → f i ≤ g i)
    (w : ∃ j, j<n ∧ f j < g j) : sumN n f < sumN n g := by
  induction n with
  | zero => obtain ⟨j,h,_⟩ := w;omega
  | succ n ih =>
    have a : ∀ i, i<n → f i ≤ g i := fun i l => le i (by omega)
    rw [sumN,sumN]
    obtain ⟨i,l,lt⟩ := w
    by_cases q : i=n
    · subst i;have := sumLe a;omega
    have := le n (by omega)
    have := ih a ⟨i,by omega,lt⟩
    omega

theorem oneSum (n k a : Nat) (h : k < n) :
    sumN n (fun j => if j=k then a else 0) = a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumN]
    split
    next eq =>
      have eq0 : sumN n (fun j => if j=k then a else 0) ≤ sumN n (fun _ => 0) := by
        apply sumLe;intro i u;rw [if_neg (by omega : i≠k)];omega
      rw [sumConst] at eq0;omega
    next ne => rw [ih (by omega),Nat.add_zero]

def takeIf (L : List Row) (p : Row → Prop) := L.filter (fun x => decide (p x))

theorem member {p : Row → Prop} : x ∈ takeIf L p ↔ x ∈ L ∧ p x := by
  simp [takeIf]
theorem pair {p : Row → Prop} (nd : L.Pairwise (Diff k)) :
    (takeIf L p).Pairwise (Diff k) := nd.filter _
theorem splitLen (L : List Row) (p : Row → Prop) :
    (takeIf L p).length + (takeIf L (fun x => ¬p x)).length = L.length := by
  simpa [takeIf] using cut_len (fun x => decide (p x)) L

def total : List Row → (Row → Nat) → Nat
  | [],_ => 0
  | x::xs,w => w x + total xs w

theorem totalLe {u w : Row → Nat} (le : ∀ x ∈ L, u x ≤ w x) : total L u ≤ total L w := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [total,total]
    exact Nat.add_le_add (le x List.mem_cons_self) (ih (fun a h => le a (List.mem_cons_of_mem _ h)))
theorem totalAdd (L : List Row) (u w : Row → Nat) :
    total L (fun x => u x+w x) = total L u + total L w := by
  induction L with
  | nil => rfl
  | cons x xs ih => rw [total,ih,total,total];omega

theorem totalConst (L : List Row) (a : Nat) : total L (fun _ => a) = L.length*a := by
  induction L with
  | nil => simp [total]
  | cons x xs ih => rw [total,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem interchange (L : List Row) (m : Nat) (f : Row → Nat → Nat) :
    total L (fun x => sumN m (f x)) = sumN m (fun i => total L (fun x => f x i)) := by
  induction L with
  | nil => simp [total,sumConst]
  | cons x xs ih => rw [total,ih]; exact (sumAdd _ (f x) _).symm

theorem charge (L : List Row) (p : Row → Prop) (a : Nat) :
    total L (fun x => if p x then a else 0) = (takeIf L p).length * a := by
  induction L with
  | nil => simp [total,takeIf]
  | cons x xs ih =>
    rw [total,ih]
    by_cases q : p x
    · simp [takeIf,q,Nat.add_mul,Nat.add_comm]
    · simp [takeIf,q]

theorem total_count (L : List Row) (p : Row → Prop) :
    total L (fun x => bit (p x)) = (takeIf L p).length := by
  simpa [bit] using charge L p 1

theorem count_parts (L : List Row) (m : Nat) (f : Row → Nat)
    (ok : ∀ x ∈ L, f x < m) :
    L.length = sumN m (fun i => (takeIf L (fun x => f x = i)).length) := by
  have eq : ∀ i, (takeIf L (fun x => f x = i)).length =
      total L (fun x => if i=f x then 1 else 0) := by
    intro i;simpa [eq_comm] using (charge L (fun x => f x=i) 1).symm
  conv => rhs;arg 2;ext i;rw [eq i]
  rw [← interchange L m (fun x i => if i=f x then 1 else 0)]
  have hh : ∀ x ∈ L, sumN m (fun i => if i=f x then 1 else 0) = 1 :=
    fun x h => oneSum m _ 1 (ok x h)
  have a := totalLe (u:=fun x => sumN m (fun i => if i=f x then 1 else 0))
      (w:=fun _ => 1) (L:=L) (fun x h => Nat.le_of_eq (hh x h))
  have b := totalLe (u:=fun _ => 1) (w:=fun x => sumN m (fun i => if i=f x then 1 else 0))
      (L:=L) (fun x h => Nat.le_of_eq (hh x h).symm)
  rw [totalConst,Nat.mul_one] at a b
  exact Nat.le_antisymm b a

end
end PrefixETV.Terminal

namespace PrefixETV.Terminal
noncomputable section
open Classical
variable {L : List Row} {k m p c e i j b n : Nat} {x y l r : Row}

structure Family (k m : Nat) (L : List Row) : Prop where
  good : ∀ x ∈ L, Good k m x
  diff : L.Pairwise (Diff k)
  avoid : Avoid k m L

def Bill (k : Nat) (L : List Row) (x : Row) (c : Nat) :=
  c < x (k+1) ∧
  (x k = c+1 ∨ ∃ y ∈ L, Same k x y ∧ y (k+1)=c)

def batch (k : Nat) (L : List Row) (c e : Nat) :=
  takeIf L (fun x => Bill k L x c ∧ x (k+1)=e)

theorem bill_low (pk : 1 ≤ k) (s : Family (k+1) m L) (xd : Bill k L x c) :
    x k ≤ c+1 := by
  rcases xd.2 with h|⟨y,ym,eq,ey⟩
  · omega
  have tet := (s.good y ym).2 k (k+1) pk (by omega) (by omega)
  rw [eq k pk (by omega)]
  omega

theorem batch_good (pk : 1 ≤ k) (s : Family (k+1) m L) (mem : x ∈ batch k L c e) :
    Good k (c+1) x := by
  obtain ⟨xm,d,_⟩ := member.mp mem
  have lx := bill_low pk s d
  have g := s.good x xm
  constructor
  · intro i pi ik
    exact ⟨(g.1 i pi (by omega)).1,Nat.le_trans (g.2 i k pi ik (by omega)) lx⟩
  · intro i j pi ij jk;exact g.2 i j pi ij (by omega)

theorem chop (eq : Same k x y) (last : x (k+1) = y (k+1)) :
    Same (k+1) x y := by
  intro i pi ik
  by_cases s : i ≤ k
  · exact eq i pi s
  rw [show i=k+1 by omega,last]

theorem truncated {A : List Row} (u : A.Pairwise (Diff (k+1)))
    (same : ∀ x ∈ A, ∀ y ∈ A, Same k x y → x (k+1)=y (k+1)) :
    A.Pairwise (Diff k) := by
  apply List.Pairwise.imp_of_mem _ u
  intro x y hx hy d
  apply Classical.byContradiction
  intro bad
  have eq : Same k x y := fun i pi ik => Classical.byContradiction fun ne => bad ⟨i,pi,ik,ne⟩
  obtain ⟨i,pi,ik,ne⟩ := d
  exact ne (chop eq (same _ hx _ hy eq) _ pi ik)

theorem batch_family (pk : 1 ≤ k) (s : Family (k+1) m L)
    (ce : c < e) (em : e ≤ m) : Family k (c+1) (batch k L c e) := by
  refine ⟨fun _ => batch_good pk s, truncated (pair s.diff) ?_, ?_⟩
  · intro x hx y hy _
    exact (member.mp hx).2.2.trans (member.mp hy).2.2.symm
  intro l r fr ex
  have pc : 1 ≤ c := by
    by_cases z : c=0
    · subst c;exact (no_frame_one fr pk).elim
    · omega
  apply s.avoid (frame_ext fr ce em pc)
  intro f hf sel
  have s' : Select k l r f := by
    intro i pi ik
    have := sel i pi (by omega)
    rwa [put,put,if_pos ik,if_pos ik] at this
  have hf' : Good k (c+1) f := by
    constructor
    · intro i pi ik
      have q := fr.1 i pi ik
      have := s' i pi ik
      omega
    · intro i j pi ij jk;exact hf.2 i j pi ij (by omega)
  obtain ⟨x,hx,eq⟩ := ex _ hf' s'
  obtain ⟨xm,hd,xe⟩ := member.mp hx
  have last := sel (k+1) (by omega) (by omega)
  simp only [put,if_neg (by omega : ¬ k+1≤k)] at last
  rcases last with fc|fe
  · have le := hf.2 k (k+1) pk (by omega) (by omega)
    have a := eq k pk (by omega)
    rcases hd.2 with h|⟨y,ym,sy,cy⟩
    · omega
    exact ⟨y,ym,chop (fun i pi ik => (sy i pi ik).symm.trans (eq i pi ik))
      (cy.trans fc.symm)⟩
  exact ⟨x,xm,chop eq (xe.trans fe.symm)⟩

def price (k m : Nat) (L : List Row) (x : Row) :=
  sumN m (fun i => bit (Bill k L x i))

theorem price_strict (pk : 1 ≤ k) (s : Family (k+1) m L)
    (xm : x ∈ L) (ym : y ∈ L) (eq : Same k x y) (lt : x (k+1) < y (k+1)) :
    price k m L x < price k m L y := by
  have same := eq k pk (Nat.le_refl _)
  unfold price
  apply strictSum
  · intro i _
    apply bitLe
    intro bp
    refine ⟨Nat.lt_trans bp.1 lt,?_⟩
    rcases bp.2 with b'|⟨v,hv,sv,nv⟩
    · left;omega
    exact Or.inr ⟨v,hv,fun j pj jk => (eq j pj jk).symm.trans (sv j pj jk),nv⟩
  refine ⟨x (k+1),?_⟩
  have bd : y (k+1) ≤ m := ((s.good _ ym).1 (k+1) (by omega) (by omega)).2
  have pos : Bill k L y (x (k+1)) :=
    ⟨lt,Or.inr ⟨x,xm,(fun i pi ik => (eq i pi ik).symm),rfl⟩⟩
  have neg : ¬Bill k L x (x (k+1)) := fun h => Nat.lt_irrefl _ h.1
  exact ⟨by omega,by simp [bit,pos,neg]⟩

end
end PrefixETV.Terminal

namespace PrefixETV.Terminal
noncomputable section
open Classical
variable {L : List Row} {k m p c e i j b n : Nat} {x y l r : Row}

theorem fromSum (m a : Nat) :
    sumN m (fun i => bit (a ≤ i+1)) = m+1-max 1 a := by
  induction m with
  | zero => rw [sumN];omega
  | succ n ih =>
    rw [sumN,ih]
    by_cases h : a ≤ n+1
    · rw [show bit (a ≤ n+1)=1 by simp [bit,h]];omega
    · rw [show bit (a ≤ n+1)=0 by simp [bit,h]];omega

theorem price_range (pk : 1 ≤ k) (s : Family (k+1) m L)
    (xm : x ∈ L) : 1 ≤ price k m L x ∧ price k m L x + x k ≤ m+1 := by
  have a := (s.good _ xm).1 k pk (by omega)
  have b := (s.good _ xm).2 k (k+1) pk (by omega) (by omega)
  unfold price
  constructor
  · have p : Bill k L x (x k-1) := ⟨by omega,Or.inl (by omega)⟩
    have h : sumN m (fun _ => 0) < sumN m (fun i => bit (Bill k L x i)) :=
      strictSum (fun _ _ => Nat.zero_le _) ⟨x k-1,by omega,by simp [bit,p]⟩
    rw [sumConst] at h;omega
  · have h : sumN m (fun i => bit (Bill k L x i)) ≤
        sumN m (fun i => bit (x k ≤ i+1)) := sumLe (fun _ _ => bitLe (bill_low pk s))
    rw [fromSum] at h;omega

theorem same_price (pk : 1 ≤ k) (s : Family (k+1) m L) (i : Nat) :
    (takeIf L (fun x => i+1=price k m L x)).length ≤ box k (m-i) := by
  apply count_grid
  · intro x hx
    obtain ⟨xm,px⟩ := member.mp hx
    have a := price_range pk s xm
    have g := s.good _ xm
    constructor
    · intro j pj jk
      have := g.2 j k pj jk (by omega)
      exact ⟨(g.1 j pj (by omega)).1,by omega⟩
    · intro j l' pj jl lk;exact g.2 j l' pj jl (by omega)
  apply truncated (pair s.diff)
  intro x hx y hy eq
  obtain ⟨xm,px⟩ := member.mp hx
  obtain ⟨ym,py⟩ := member.mp hy
  rcases Nat.lt_trichotomy (x (k+1)) (y (k+1)) with lt | lt | lt
  · have := price_strict pk s xm ym eq lt;omega
  · exact lt
  · have := price_strict pk s ym xm (fun i pi ik => (eq i pi ik).symm) lt;omega

def slack (k m p : Nat) := sumN m (fun i => box k (m-i) * (p-(i+1)))

theorem price_total (pk : 1 ≤ k) (s : Family (k+1) m L) (p : Nat) :
    L.length*p ≤ total L (price k m L) + slack k m p := by
  let w := fun (x : Row) (i : Nat) => if i+1=price k m L x then p-(i+1) else 0
  have a : total L (fun _ => p) ≤ total L
      (fun x => price k m L x + sumN m (w x)) := by
    apply totalLe
    intro x xm
    have u := price_range pk s xm
    have := (s.good x xm).1 k pk (by omega)
    let j := price k m L x-1
    have eq : w x = fun i => if i=j then p-(j+1) else 0 := by
      funext i
      unfold w j
      split <;> split <;> omega
    rw [eq,oneSum m j _ (by unfold j;omega)]
    unfold j;omega
  rw [totalConst,totalAdd,interchange] at a
  apply Nat.le_trans a
  apply Nat.add_le_add_left
  unfold slack
  apply sumLe
  intro i _
  unfold w
  have q := charge L (fun x => i+1=price k m L x) (p-(i+1))
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (same_price pk s i))
  rw [← q]
  apply totalLe
  intro x _
  split <;> omega

def budget (f : Nat → Nat) (m : Nat) := sumN m (fun c => (m-c)*f (c+1))

theorem bound_bills (pk : 1 ≤ k) (s : Family (k+1) m L)
    {f : Nat → Nat} (bd : ∀ {n A}, Family k n A → A.length ≤ f n) :
    total L (price k m L) ≤ budget f m := by
  unfold price budget
  rw [interchange L m (fun x i => bit (Bill k L x i))]
  apply sumLe
  intro c cm
  rw [total_count L (fun x => Bill k L x c)]
  let S := takeIf L (fun x => Bill k L x c)
  let v := fun x : Row => x (k+1)-(c+1)
  have good : ∀ x ∈ S, v x < m-c := by
    intro x hx
    obtain ⟨xm,b⟩ := member.mp hx
    have := (s.good x xm).1 (k+1) (by omega) (by omega)
    have := b.1
    unfold v;omega
  change S.length ≤ _
  rw [count_parts S _ v good, ← sumConst]
  apply sumLe
  intro i hi
  have eq : takeIf S (fun x => v x=i) = batch k L c (i+c+1) := by
    unfold S batch takeIf v
    rw [List.filter_filter]
    apply congrArg (fun g => L.filter g)
    funext x
    by_cases b : Bill k L x c
    · have := b.1
      have h : x (k+1)-(c+1)=i ↔ x (k+1)=i+c+1 := by omega
      simp [b,h]
    · simp [b]
  rw [eq]
  exact bd (batch_family pk s (by omega) (by omega))

end
end PrefixETV.Terminal

namespace PrefixETV.Terminal
noncomputable section
open Classical
variable {L : List Row} {k m p c e i j b n : Nat} {x y l r : Row}

theorem single (s : Family 1 m L) : L.length ≤ min 1 m := by
  have lim := count_grid 1 m L s.good s.diff
  have box1 : box 1 m = m := by
    clear s lim
    induction m with
    | zero => rw [box]
    | succ t ih => rw [box,box,ih,Nat.add_comm]
  rw [box1] at lim
  suffices L.length ≤ 1 by omega
  have no : ∀ x ∈ L, ∀ y ∈ L, x 1 < y 1 → False := by
    intro x hx y hy lt
    have fr : Frame 1 m x y := by
      constructor
      · intro i pi ik
        rw [show i=1 by omega]
        exact ⟨((s.good x hx).1 1 (by decide) (by decide)).1,lt,
           ((s.good y hy).1 1 (by decide) (by decide)).2⟩
      · intro i pi ik;omega
    apply s.avoid fr
    intro f _ hf
    rcases hf 1 (by decide) (by decide) with u|u
    · exact ⟨x,hx,fun i pi ik => by rwa [show i=1 by omega,eq_comm]⟩
    · exact ⟨y,hy,fun i pi ik => by rwa [show i=1 by omega,eq_comm]⟩
  cases L with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys =>
      obtain ⟨i,pi,ik,ne⟩ := (List.pairwise_cons.mp s.diff).1 y List.mem_cons_self
      rw [show i=1 by omega] at ne
      rcases Nat.lt_or_gt_of_ne ne with lt|lt
      · exact (no x (by simp) y (by simp) lt).elim
      · exact (no y (by simp) x (by simp) lt).elim

def takeMin (b : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => b
  | n+1 => min (takeMin b f n) (f (n+1))

theorem le_minimum {f : Nat → Nat} (lb : p ≤ b) (h : ∀ i, 1 ≤ i → i ≤ n → p ≤ f i) :
    p ≤ takeMin b f n := by
  induction n with
  | zero => exact lb
  | succ n ih =>
    rw [takeMin]
    have := ih (fun i pi u => h i pi (by omega))
    have := h (n+1) (by omega) (by omega)
    omega

-- F(k,m) uses weak coordinates in [1,m], corresponding to k-subsets of [1,m+k-1].
def F : Nat → Nat → Nat
  | 0, _ => 0
  | 1, m => min 1 m
  | k+2, m => takeMin (box (k+2) m) (fun p =>
      (budget (F (k+1)) m + slack (k+1) m p) / p) m

theorem family_bound (pk : 1 ≤ k) (s : Family k m L) : L.length ≤ F k m := by
  induction k generalizing L m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact single s
    | succ j =>
      have h : 1 ≤ j+1 := by omega
      have totalb := bound_bills h s (f:=F (j+1)) (fun t => ih h t)
      rw [F]
      apply le_minimum (count_grid _ _ _ s.good s.diff)
      intro p pp _
      apply (Nat.le_div_iff_mul_le pp).mpr
      exact Nat.le_trans (price_total h s p) (Nat.add_le_add_right totalb _)

end
end PrefixETV.Terminal

namespace PrefixETV.Terminal.Space
noncomputable section
open Classical
variable (P : Space) {i j a b h x y t r s : Nat} {f g l u : Row}

def listed := (List.range' 0 P.N).map P.mark
def ends := takeIf P.listed (fun f => f (P.k+1) = P.m)
def intern := takeIf P.listed (fun f => f (P.k+1) ≠ P.m)
def kept := takeIf P.ends P.Complete
def lost := takeIf P.ends (fun f => ¬ P.Complete f)

theorem listed_diff : P.listed.Pairwise (Diff (P.k+1)) := by
  have := colored P.cap P.cup (Nat.le_refl _) (Nat.le_refl _)
  simpa only [Nat.sub_zero] using this

theorem pieces : P.N = P.intern.length + P.ends.length ∧
    P.ends.length = P.kept.length + P.lost.length := by
  have a := splitLen P.listed (fun f => f (P.k+1)=P.m)
  have b := splitLen P.ends P.Complete
  have c : P.listed.length=P.N := by simp [listed]
  change P.ends.length + P.intern.length = P.listed.length at a
  change P.kept.length + P.lost.length = P.ends.length at b
  omega

theorem listed_at (mem : f ∈ P.listed) : Good (P.k+1) P.m f ∧ P.hit f := by
  obtain ⟨x,u',e⟩ := List.mem_map.mp mem
  have lt : x < P.N := by simpa using u'
  subst f
  exact ⟨P.good x,x,lt,fun _ _ _ => rfl⟩

theorem intern_good (mem : f ∈ P.intern) : Good (P.k+1) (P.m-1) f := by
  obtain ⟨v,ne⟩ := member.mp mem
  have a := (P.listed_at v).1
  refine ⟨?_,a.2⟩
  intro i pi ik
  have := a.1 i pi ik
  have := a.2 i (P.k+1) pi ik (Nat.le_refl _)
  have := a.1 (P.k+1) (by omega) (Nat.le_refl _)
  omega

theorem end_info (mem : f ∈ P.ends) : Good P.k P.m f ∧ P.hit (P.terminal f) := by
  obtain ⟨v,e⟩ := member.mp mem
  obtain ⟨a,t'⟩ := P.listed_at v
  refine ⟨⟨fun _ pi ik => a.1 _ pi (by omega),
    fun _ _ pi ij jk => a.2 _ _ pi ij (by omega)⟩,P.same_hit t' ?_⟩
  intro j _ jk
  by_cases ok : j ≤ P.k
  · exact (P.term_eq ok).symm
  rw [show j=P.k+1 by omega,P.top,e]

theorem end_diff : P.ends.Pairwise (Diff P.k) := by
  apply truncated (pair P.listed_diff)
  intro f hf g hg _
  exact (member.mp hf).2.trans (member.mp hg).2.symm

theorem kept_bound : P.kept.length ≤ F P.k P.m := by
  apply family_bound P.pk
  exact ⟨fun _ mem => (P.end_info (member.mp mem).1).1,pair P.end_diff,
    P.avoid_box (fun _ mem => (member.mp mem).2)⟩

def Missing (f : Row) (r i : Nat) :=
  1 ≤ r ∧ r < P.m ∧ ¬ P.hit (P.pin f r) ∧ P.Pivot f r i

theorem find_gap (mem : f ∈ P.lost) : ∃ r i, P.Missing f r i := by
  obtain ⟨v,nc⟩ := member.mp mem
  apply Classical.byContradiction
  intro bad
  apply nc
  refine ⟨(P.end_info v).2,?_⟩
  intro _ r pr rm
  obtain ⟨i,pv⟩ := P.pivot (f:=f) rm
  exact Classical.byContradiction (fun no => bad ⟨r,i,pr,rm,no,pv⟩)

def first (f : Row) :=
  if h : f ∈ P.lost then Classical.choose (P.find_gap h) else 0
def slot (f : Row) :=
  if h : f ∈ P.lost then Classical.choose (Classical.choose_spec (P.find_gap h)) else 0
def empty (f : Row) := P.pin f (P.first f)

theorem missing (mem : f ∈ P.lost) : P.Missing f (P.first f) (P.slot f) := by
  rw [first,dif_pos mem,slot,dif_pos mem]
  exact Classical.choose_spec (Classical.choose_spec (P.find_gap mem))

theorem debit (v : f ∈ P.lost) (w : g ∈ P.lost) (eq : P.slot f = P.slot g)
    (df : Diff P.k f g) : Diff (P.k+1) (P.empty f) (P.empty g) := by
  obtain ⟨j,pj,jk,ne⟩ := df
  have a := P.pin_invert (P.end_info (member.mp v).1).1 (P.missing v).2.2.2 pj jk
  have b := P.pin_invert (P.end_info (member.mp w).1).1 (P.missing w).2.2.2 pj jk
  rw [eq] at a
  by_cases q : j < P.slot g
  · rw [if_pos q] at a b
    exact ⟨j,pj,by omega,fun e => ne (a.trans (e.trans b.symm))⟩
  · rw [if_neg q] at a b
    exact ⟨j+1,by omega,by omega,fun e => ne
       (a.trans ((congrArg (fun n : Nat => n+1) e).trans b.symm))⟩

theorem alone (v : f ∈ P.intern) (w : g ∈ P.lost) : Diff (P.k+1) f (P.empty g) := by
  apply Classical.byContradiction
  intro no
  exact (P.missing w).2.2.1 (P.same_hit (P.listed_at (member.mp v).1).2
    (fun i pi ik => Classical.byContradiction (fun ne => no ⟨i,pi,ik,ne⟩)))

end
end PrefixETV.Terminal.Space

namespace PrefixETV.Terminal.Space
noncomputable section
open Classical
variable (P : Space) {i j a b h x y t r s : Nat} {f g l u : Row}

theorem slot_bound (i : Nat) :
    (takeIf P.lost (fun f => P.slot f -1=i)).length ≤
      box (P.k+1) (P.m-1) - P.intern.length := by
  let L := takeIf P.lost (fun f => P.slot f-1=i)
  have sep : (P.intern ++ L.map P.empty).Pairwise (Diff (P.k+1)) := by
    apply List.pairwise_append.mpr
    refine ⟨pair P.listed_diff, List.pairwise_map.mpr ?_,?_⟩
    · have nd : L.Pairwise (Diff P.k) := pair (pair P.end_diff)
      apply List.Pairwise.imp_of_mem _ nd
      intro f g hf hg ne
      obtain ⟨v,ei⟩ := member.mp hf
      obtain ⟨w,ej⟩ := member.mp hg
      have := (P.missing v).2.2.2.1
      have := (P.missing w).2.2.2.1
      exact P.debit v w (by omega) ne
    · intro f hf g hg
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hg
      exact P.alone hf (member.mp hz).1
  have le := count_grid (P.k+1) (P.m-1) _ (by
    intro f hf
    rcases List.mem_append.mp hf with v|w
    · exact P.intern_good v
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp w
    have mem : g ∈ P.lost := (member.mp hg).1
    have a := P.missing mem
    exact P.pin_good (P.end_info (member.mp mem).1).1 a.1 a.2.1) sep
  rw [List.length_append,List.length_map] at le
  change L.length ≤ _
  omega

theorem loss : P.lost.length ≤
    (P.k+1)*(box (P.k+1) (P.m-1)-P.intern.length) := by
  rw [count_parts P.lost (P.k+1) (fun f => P.slot f -1) (by
    intro f hf;change P.slot f -1 < P.k+1;have := (P.missing hf).2.2.2.2.1;omega),← sumConst]
  exact sumLe fun i _ => P.slot_bound i

theorem endpoint_box_bound : P.N * (P.k+1) + box P.k P.m ≤
    (box (P.k+1) (P.m-1) + box P.k P.m) * (P.k+1) + F P.k P.m := by
  have eb := count_grid _ _ _ (fun _ mem => (P.end_info mem).1) P.end_diff
  have ib := count_grid _ _ _ (fun _ mem => P.intern_good mem) (pair P.listed_diff)
  have kept' := P.kept_bound
  have p := P.pieces
  have e : P.ends.length ≤ F P.k P.m +
      (P.k+1)*(box (P.k+1) (P.m-1)-P.intern.length) := by have := P.loss;omega
  have q : box P.k P.m ≤ F P.k P.m + (P.k+1)*
      ((box (P.k+1) (P.m-1) - P.intern.length) + (box P.k P.m - P.ends.length)) := by
    have aux := Nat.mul_le_mul_right (box P.k P.m - P.ends.length)
      (by omega : 1 ≤ P.k+1)
    rw [Nat.one_mul] at aux
    rw [Nat.mul_add]
    omega
  rw [show box (P.k+1) (P.m-1) - P.intern.length + (box P.k P.m - P.ends.length) =
      box (P.k+1) (P.m-1) + box P.k P.m - P.N by omega, Nat.mul_sub] at q
  rw [Nat.mul_comm P.N, Nat.mul_comm (box (P.k+1) (P.m-1) + box P.k P.m)]
  have z := Nat.mul_le_mul_left (P.k+1) (show P.N ≤
      box (P.k+1) (P.m-1) + box P.k P.m by omega)
  omega


theorem box_bound {m d N : Nat} {z : Sign} (sm : 3 ≤ m) (sd : 2 ≤ d)
    (up : Short z 0 N (m-1)) (dn : Short (flip z) 0 N d)
    (apart : Separate z N (m-1) d) :
    N*d + choose (m+d-2) (d-1) ≤
      (choose (m+d-2) d + choose (m+d-2) (d-1))*d + F (d-1) m := by
  cases d with
  | zero => omega
  | succ k =>
    let P : Space := ⟨z,N,m,k,sm,by omega,dn,up,apart⟩
    have b := P.endpoint_box_bound
    change N*(k+1)+box k m ≤
      (box (k+1) (m-1) + box k m)*(k+1) + F k m at b
    rw [box_val k m (by omega),box_val (k+1) (m-1) (by omega),
      show k+m-1=m+(k+1)-2 by omega,show k+1+(m-1)-1=m+(k+1)-2 by omega] at b
    exact b

#print axioms box_bound

end
end PrefixETV.Terminal.Space

