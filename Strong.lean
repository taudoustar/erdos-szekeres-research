import Std
/-
  Arbitrary ordered triple colourings. The exact-length strong polygon.
  Lean 4.24.0, standard library only.
  For K ≥ 2, h ≥ 1, 2^L ≥ K+1 and h² ≥ KL, Strong.forced proves that
  more than 2^(K+19h) vertices suffice for a red path and a blue path
  with K+1 edges in total meeting exactly at their two common ends.
  The finer quantitative gluing lemma is Strong.reduce. No probabilistic
  estimate for a family of walks is assumed or verified in this file.
-/


namespace Strong
abbrev Paint := Nat → Nat → Nat → Bool
abbrev Bag := List Nat
abbrev Seq := Nat → Nat
abbrev Test := Nat → Nat → Prop

variable {z : Paint} {u v : Seq} {c e : Bool} {X Y : Bag} {a b i j k K n p q : Nat}

/-- A monochromatic tight path on m+1 vertices. Only its first m+1 entries matter. -/
structure Path (z : Paint) (c : Bool) (X : Bag) (u : Seq) (m : Nat) : Prop where
  mem : ∀ i, i ≤ m → u i ∈ X
  step : ∀ i, i < m → u i < u (i+1)
  turn : ∀ i, i+2 ≤ m → z (u i) (u (i+1)) (u (i+2)) = c

theorem Path.strict (a : Path z c X u n) (hi : i < j) (hj : j ≤ n) : u i < u j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := a.step j (by omega)
    by_cases e : i = j
    · subst i; exact h
    · exact Nat.lt_trans (ih (by omega) (by omega)) h

theorem Path.incl (a : Path z c Y u n) (h : Y ⊆ X) : Path z c X u n :=
  ⟨fun i hi => h (a.mem i hi), a.step, a.turn⟩

theorem Path.sub (a : Path z c X u n) (h : i+j ≤ n) :
    Path z c X (fun t => u (i+t)) j :=
  ⟨fun t ht => a.mem _ (by omega),
   fun t ht => a.step _ (by omega), fun t ht => a.turn _ (by omega)⟩

theorem Path.pre (a : Path z c X u n) (h : j ≤ n) : Path z c X u j :=
  ⟨fun i hi => a.mem i (by omega),fun i hi => a.step i (by omega),
   fun i hi => a.turn i (by omega)⟩

/-- An exact strong (K+1)-gon. Both lengths count edges. -/
structure Polygon (z : Paint) (X : Bag) (K : Nat) (u v : Seq) (a b : Nat) : Prop where
  red : Path z true X u a
  blue : Path z false X v b
  apos : 0 < a
  bpos : 0 < b
  size : a+b = K+1
  first : u 0 = v 0
  last : u a = v b
  meet : ∀ i j, i ≤ a → j ≤ b → u i = v j →
    (i = 0 ∧ j = 0) ∨ (i = a ∧ j = b)

def Free (z : Paint) (X : Bag) (K : Nat) :=
  ∀ u v a b, Polygon z X K u v a b → False

theorem Free.sub (f : Free z X K) (h : Y ⊆ X) : Free z Y K := by
  intro u v a b d
  exact f u v a b {d with red := d.red.incl h, blue := d.blue.incl h}

def pair (p q : Nat) (t : Nat) := if t = 0 then p else q
theorem pair_ok (hp : p ∈ X) (hq : q ∈ X) (pq : p < q) (z : Paint) (c : Bool) :
    Path z c X (pair p q) 1 := by
  refine ⟨fun i _ => ?_, fun i hi => ?_, fun i hi => by omega⟩
  · unfold pair; split <;> assumption
  · have : i = 0 := by omega
    simp [this,pair,pq]

theorem Free.short (f : Free z X K) (hk : 0 < K) (d : Path z c X u n) :
    n < K := by
  apply Classical.byContradiction
  intro w
  have a := d.pre (show K ≤ n by omega)
  let v := pair (u 0) (u K)
  have b : Path z (!c) X v 1 :=
    pair_ok (a.mem 0 (by omega)) (a.mem K (by omega)) (a.strict hk (by omega)) _ _
  have meet : ∀ i j, i ≤ K → j ≤ 1 → u i = v j →
      (i = 0 ∧ j = 0) ∨ (i = K ∧ j = 1) := by
    intro i j hi hj eq
    by_cases x : j = 0
    · subst j; change u i = u 0 at eq
      by_cases y : i = 0
      · exact .inl ⟨y,rfl⟩
      · have := a.strict (show 0 < i by omega) hi; omega
    · have : j = 1 := by omega
      subst j; change u i = u K at eq
      by_cases y : i = K
      · exact .inr ⟨y,rfl⟩
      · have := a.strict (show i < K by omega) (Nat.le_refl _); omega
  cases c with
  | true => exact f u v K 1 ⟨a,b,hk,by omega,rfl,rfl,rfl,meet⟩
  | false =>
    apply f v u 1 K
    refine ⟨b,a,by omega,hk,by omega,rfl,rfl,?_⟩
    intro i j hi hj h
    rcases meet j i hj hi h.symm with m | m <;> omega

open Classical in
noncomputable def peak (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | m+1 => if P (m+1) then m+1 else peak P m

theorem peak_le (P : Nat → Prop) (n : Nat) : peak P n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [peak]; split <;> omega

theorem peak_mem {P : Nat → Prop} (ex : ∃ t, t ≤ n ∧ P t) :
    P (peak P n) := by
  induction n with
  | zero =>
    obtain ⟨t,u,h⟩ := ex
    rw [show t=0 by omega] at h
    exact h
  | succ n ih =>
    rw [peak]
    split
    · assumption
    · obtain ⟨t,u,h⟩ := ex
      by_cases ht : t = n+1
      · subst t; contradiction
      · exact ih ⟨t, by omega,h⟩

theorem peak_ge {P : Nat → Prop} (h : P k) (le : k ≤ n) : k ≤ peak P n := by
  induction n with
  | zero => exact le
  | succ n ih =>
    rw [peak]
    split
    · exact le
    · by_cases ht : k = n+1
      · subst k; contradiction
      · exact ih (by omega)

noncomputable def mx (K : Nat) (z : Paint) (X : Bag) (c : Bool) :=
  peak (fun n => ∃ u, Path z c X u n) (K-1)

noncomputable def span (K : Nat) (z : Paint) (X : Bag) :=
  mx K z X true + mx K z X false

theorem mx_bound (K : Nat) (z : Paint) (X : Bag) (c : Bool) :
    mx K z X c ≤ K-1 := peak_le _ _

theorem Free.control (f : Free z X K) (hk : 0 < K) (d : Path z c X u n) :
    n ≤ mx K z X c :=
  peak_ge (P:=fun t => ∃ w, Path z c X w t) ⟨u,d⟩ (by have := f.short hk d; omega)

theorem mx_le (K : Nat) (z : Paint) (X : Bag) (c : Bool)
    (ok : ∀ u n, Path z c X u n → n ≤ k) : mx K z X c ≤ k := by
  by_cases h : ∃ t, t ≤ K-1 ∧ ∃ u, Path z c X u t
  · obtain ⟨u,d⟩ := peak_mem h
    exact ok _ _ d
  · suffices aux : ∀ i, i ≤ K-1 → peak (fun t => ∃ u, Path z c X u t) i = 0 by
      rw [mx,aux _ (by omega)]; omega
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro le
      rw [peak]
      split
      · rename_i w; exact False.elim (h ⟨_,le,w⟩)
      · exact ih (by omega)

end Strong


namespace Strong
noncomputable section
variable {z : Paint} {u v : Seq} {c e : Bool} {X Y W T : Bag} {a b h i j k m K n p q r s : Nat}


def Ends (z : Paint) (c : Bool) (X : Bag) (p q m : Nat) :=
  ∃ u, Path z c X u m ∧ 0 < m ∧ u (m-1) = p ∧ u m = q

def rank (K : Nat) (z : Paint) (X : Bag) (c : Bool) (p q : Nat) :=
  peak (Ends z c X p q) (mx K z X c)

theorem rank_le (K : Nat) (z : Paint) (X : Bag) (c : Bool) (p q : Nat) :
    rank K z X c p q ≤ mx K z X c := peak_le _ _

theorem Free.ending (f : Free z X K) (hk : 0 < K)
    (hp : p ∈ X) (hq : q ∈ X) (lt : p < q) (c : Bool) :
    Ends z c X p q (rank K z X c p q) := by
  have w := pair_ok hp hq lt z c
  exact peak_mem (P:=Ends z c X p q) ⟨1,f.control hk w,_,w,by omega,rfl,rfl⟩

theorem Path.extend (d : Path z c X u m) (hr : r ∈ X) (lt : u m < r)
    (turn : 0 < m → z (u (m-1)) (u m) r = c) :
    Ends z c X (u m) r (m+1) := by
  let w := fun i => if i ≤ m then u i else r
  refine ⟨w,⟨?_,?_,?_⟩, by omega,by simp [w],by simp [w,show ¬m+1≤m by omega]⟩
  · intro t _
    dsimp only [w]; split
    · exact d.mem _ (by assumption)
    · exact hr
  · intro t ht
    by_cases h : t < m
    · simpa only [w,if_pos (show t ≤ m by omega),if_pos (show t+1 ≤ m by omega)]
        using d.step _ h
    · rw [show t = m by omega]; simp [w,show ¬m+1≤m by omega,lt]
  · intro t ht
    by_cases h : t+2 ≤ m
    · simpa only [w,if_pos (show t ≤ m by omega),if_pos (show t+1 ≤ m by omega),
        if_pos h] using d.turn _ h
    · rw [show t+2=m+1 by omega,show t+1=m by omega]
      simp only [w,if_pos (show t ≤ m by omega),if_pos (Nat.le_refl m),
        if_neg (show ¬m+1 ≤ m by omega)]
      rw [show t=m-1 by omega]
      exact turn (by omega)

theorem Free.rise (f : Free z X K) (hk : 0 < K)
    (hp : p ∈ X) (hq : q ∈ X) (hr : r ∈ X) (pq : p < q) (qr : q < r)
    (g : z p q r = c) :
    rank K z X c p q < rank K z X c q r := by
  obtain ⟨w, d, pos, h, e⟩ := f.ending hk hp hq pq c
  have ex := d.extend hr (e.symm ▸ qr) (fun _ => by rw [h,e]; exact g)
  rw [e] at ex
  have bound : rank K z X c p q + 1 ≤ mx K z X c := by
    obtain ⟨_,ww,_⟩ := ex
    exact f.control hk ww
  exact peak_ge ex bound

theorem Free.force (f : Free z X K) (hk : 0 < K)
    (hp : p ∈ X) (hq : q ∈ X) (hr : r ∈ X) (pq : p < q) (qr : q < r)
    (cond : rank K z X (!c) q r ≤ rank K z X (!c) p q) : z p q r = c := by
  by_cases w : z p q r = c
  · exact w
  · have h : z p q r = !c := by cases c <;> cases t : z p q r <;> simp_all
    exact False.elim (Nat.not_lt_of_ge cond (f.rise hk hp hq hr pq qr h))

def cell (K : Nat) (z : Paint) (X : Bag) (c : Bool) (p J i : Nat) :=
  i = 0 ∨ ∃ u ∈ X, u < p ∧ J ≤ rank K z X (!c) u p ∧ i ≤ rank K z X c u p

def row (K : Nat) (z : Paint) (X : Bag) (c : Bool) (p J : Nat) :=
  peak (cell K z X c p J) (mx K z X c)

theorem row_le (K : Nat) (z : Paint) (X : Bag) (c : Bool) (p J : Nat) :
    row K z X c p J ≤ mx K z X c := peak_le _ _

theorem row_hit {J : Nat} : i ≤ row K z X c p J ↔ cell K z X c p J i := by
  have w : cell K z X c p J (row K z X c p J) :=
    peak_mem (P:=cell K z X c p J) ⟨0,by omega,.inl rfl⟩
  constructor
  · intro e
    rcases w with y | ⟨v,d,g,a,b⟩
    · left; omega
    · exact .inr ⟨v,d,g,a,by omega⟩
  · intro e
    apply peak_ge e
    rcases e with y | ⟨v,_,_,_,b⟩
    · omega
    · exact Nat.le_trans b (rank_le _ _ _ _ _ _)

theorem transpose (hi : 0 < i) (hj : 0 < j) :
    i ≤ row K z X c p j ↔ j ≤ row K z X (!c) p i := by
  rw [row_hit,row_hit]
  unfold cell
  simp only [Bool.not_not]
  constructor
  · rintro (a | ⟨v,x,vp,y,g⟩)
    · omega
    · exact .inr ⟨v,x,vp,g,y⟩
  · rintro (a | ⟨v,x,vp,y,g⟩)
    · omega
    · exact .inr ⟨v,x,vp,g,y⟩

theorem Free.after (f : Free z X K) (hk : 0 < K)
    (hp : p ∈ X) (hq : q ∈ X) (lt : p < q)
    (low : rank K z X (!c) p q ≤ j) : row K z X c p j < rank K z X c p q := by
  by_cases w : rank K z X c p q ≤ row K z X c p j
  · rcases row_hit.mp w with h|⟨v,d,g,a,b⟩
    · obtain ⟨_,_,e,_⟩ := f.ending hk hp hq lt c; omega
    · have := f.force hk d hp hq g lt (Nat.le_trans low a)
      have := f.rise hk d hp hq g lt this
      omega
  · omega

theorem before (hp : p ∈ X) (pq : p < q) (high : j ≤ rank K z X (!c) p q) :
    rank K z X c p q ≤ row K z X c q j :=
  row_hit.mpr (.inr ⟨p,hp,pq,high,Nat.le_refl _⟩)

end
end Strong


namespace Strong
noncomputable section
variable {z : Paint} {u v : Seq} {c e : Bool} {X Y W T : Bag} {a b h i j k m K n p q r s : Nat}


variable {f : Test} {D : Bool}
def first (D : Bool) (m : Nat) : Nat := if D then 0 else m

theorem first_le (D : Bool) (m : Nat) : first D m ≤ m := by unfold first; split <;> omega

structure Arm (z : Paint) (c D : Bool) (Y : Bag) (f : Test)
    (p : Nat) (u : Seq) (m : Nat) : Prop where
  path : Path z c Y u m
  start : u (first D m) = p
  allow : ∀ i, i < m → f (u i) (u (i+1))

def Clear (p : Nat) (u : Seq) (m : Nat) (W : Bag) :=
  ∀ i, i ≤ m → u i ≠ p → u i ∉ W

theorem Arm.cut (d : Arm z c D X f p u m) (w : Clear p u m W)
    (hn : n ≤ m) : ∃ v, Arm z c D X f p v n ∧ Clear p v n W := by
  let a := if D then 0 else m-n
  have h : a + n ≤ m := by unfold a; split <;> omega
  have e : a + first D n = first D m := by unfold a first; split <;> omega
  refine ⟨_, ⟨d.path.sub h, ?_, fun i hi => d.allow _ (by omega)⟩, ?_⟩
  · dsimp only; rw [e, d.start]
  · intro i hi; exact w _ (by omega)

def Good (K : Nat) (z : Paint) (c D : Bool) (Y : Bag) (f : Test) (p m : Nat) :=
  ∀ W : Bag, W.length ≤ K → ∃ u, Arm z c D Y f p u m ∧ Clear p u m W

def robust (K : Nat) (z : Paint) (c D : Bool) (Y : Bag) (f : Test) (p : Nat) : Nat :=
  peak (Good K z c D Y f p) (K-1)

theorem robust_le (K : Nat) (z : Paint) (c D : Bool) (Y : Bag) (f : Test) (p : Nat) :
    robust K z c D Y f p ≤ K-1 := peak_le _ _

theorem available (hp : p ∈ X) (le : n ≤ robust K z c D X f p) :
    Good K z c D X f p n := by
  have def0 : Good K z c D X f p 0 := by
    intro W _
    exact ⟨fun _ => p, ⟨⟨fun _ _ => hp, fun _ h => by omega, fun _ h => by omega⟩,
      rfl, fun _ h => by omega⟩,fun _ _ h => (h rfl).elim⟩
  have defM : Good K z c D X f p (robust K z c D X f p) :=
    peak_mem (P:=Good K z c D X f p) ⟨0,by omega,def0⟩
  intro W hw
  obtain ⟨v,d,g⟩ := defM W hw
  exact d.cut g le

theorem blocker (hX : Free z X K) (hk : 0 < K) (c D : Bool) (f : Test) (p : Nat) :
    ∃ W : Bag, W.length ≤ K ∧ ∀ m u, Arm z c D X f p u m → Clear p u m W →
      m ≤ robust K z c D X f p := by
  apply Classical.byContradiction
  intro h
  let a := robust K z c D X f p
  have big : Good K z c D X f p (a+1) := by
    intro W hw
    apply Classical.byContradiction
    intro bad
    apply h
    refine ⟨W,hw,?_⟩
    intro m u d g
    by_cases lt : m ≤ a
    · exact lt
    · exact (bad (d.cut g (by omega))).elim
  obtain ⟨u,w,_⟩ := big [] (by simp)
  have s := hX.short hk w.path
  have t := peak_ge big (show a+1 ≤ K-1 by omega)
  change a+1 ≤ a at t
  omega

def Alone (u v : Seq) (a b p : Nat) :=
  ∀ i j, i ≤ a → j ≤ b → u i = v j → u i = p

theorem takePair {f g : Test} (hp : p ∈ X) (hp' : p ∈ Y)
    (ha : a ≤ robust K z true D X f p) (hb : b ≤ robust K z false D Y g p)
    (hk : 0 < K) :
    ∃ u v, Arm z true D X f p u a ∧ Arm z false D Y g p v b ∧ Alone u v a b p := by
  obtain ⟨u,hu,_⟩ := available hp ha [] (by simp)
  let W := (List.range (a+1)).map u
  have hw : W.length ≤ K := by
    have := robust_le K z true D X f p
    simp only [W,List.length_map,List.length_range]
    omega
  obtain ⟨v,hv,cl⟩ := available hp' hb W hw
  refine ⟨u,v,hu,hv,?_⟩
  intro i j hi hj eq
  by_cases w : v j = p
  · exact eq.trans w
  · exact (cl j hj w (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),eq⟩)).elim


end
end Strong


namespace Strong
noncomputable section
variable {z : Paint} {u v : Seq} {c e : Bool} {X Y W T : Bag} {a b h i j k m K n p q r s : Nat}


abbrev Tile := Bool → Nat
def portion (K : Nat) (z : Paint) (X : Bag) (F : Tile) (c D : Bool) : Test :=
  fun x y => if D then F (!c) ≤ rank K z X (!c) x y else rank K z X (!c) x y ≤ F (!c)

def link (u v : Seq) (a : Nat) (i : Nat) := if i ≤ a then u i else v (i-(a+1))

theorem link_L (u v : Seq) (h : i ≤ a) : link u v a i = u i := if_pos h
theorem link_R (u v : Seq) (h : a < i) : link u v a i = v (i-(a+1)) := if_neg (by omega)

theorem link_mem (u v : Seq) (le : i ≤ a+b+1) :
    (i ≤ a ∧ link u v a i = u i) ∨
    (a < i ∧ i-(a+1) ≤ b ∧ link u v a i = v (i-(a+1))) := by
  by_cases w : i ≤ a
  · exact .inl ⟨w,link_L _ _ w⟩
  · exact .inr ⟨by omega,by omega,link_R _ _ (by omega)⟩

theorem connect {F : Tile} (hX : Free z X K) (hk : 0 < K)
    (hu : Arm z c true Y (portion K z X F c true) p u a)
    (hv : Arm z c false W (portion K z X F c false) q v b)
    (hy : Y ⊆ X) (hw : W ⊆ X) (gap : u a < v 0)
    (col : rank K z X (!c) (u a) (v 0) = F (!c)) :
    Path z c X (link u v a) (a+b+1) := by
  have l := hu.path.incl hy
  have r := hv.path.incl hw
  have ma := link_L u v (Nat.le_refl a)
  have mb : link u v a (a+1) = v 0 := by simp [link,show ¬ a+1 ≤ a by omega]
  constructor
  · intro i hi
    rcases link_mem u v hi with ⟨g,rw⟩ | ⟨_,g,rw⟩
    · rw [rw]; exact l.mem _ g
    · rw [rw]; exact r.mem _ g
  · intro i hi
    by_cases h : i < a
    · rw [link_L _ _ (show i ≤ a by omega),link_L _ _ (by omega)]
      exact l.step i h
    by_cases he : i = a
    · subst i; rw [ma,mb]; exact gap
    rw [link_R _ _ (by omega),link_R _ _ (by omega),
       show i+1-(a+1)=i-(a+1)+1 by omega]
    exact r.step _ (by omega)
  · intro i hi
    by_cases h : i+2 ≤ a
    · rw [link_L _ _ (show i ≤ a by omega),link_L _ _ (by omega),link_L _ _ h]
      exact l.turn _ h
    by_cases he : i+1 = a
    · have t := hu.allow i (by omega)
      change F (!c) ≤ rank K z X (!c) (u i) (u (i+1)) at t
      rw [he] at t
      have step := l.step i (by omega)
      rw [he] at step
      rw [link_L _ _ (show i ≤ a by omega),show i+2=a+1 by omega,he,ma,mb]
      exact hX.force hk (l.mem _ (by omega)) (l.mem _ (by omega)) (r.mem _ (by omega))
        step gap (col ▸ t)
    by_cases hz : i = a
    · subst i
      have t := hv.allow 0 (by omega)
      change rank K z X (!c) (v 0) (v 1) ≤ F (!c) at t
      rw [ma,mb,link_R _ _ (by omega),show a+2-(a+1)=1 by omega]
      exact hX.force hk (l.mem _ (by omega)) (r.mem _ (by omega)) (r.mem _ (by omega))
        gap (r.step _ (by omega)) (col ▸ t)
    rw [link_R _ _ (by omega),link_R _ _ (by omega),link_R _ _ (by omega),
       show i+1-(a+1)=i-(a+1)+1 by omega,show i+2-(a+1)=i-(a+1)+2 by omega]
    exact r.turn _ (by omega)

def Apart (L R : Bag) : Prop := ∀ x ∈ L, ∀ y ∈ R, x < y

theorem Arm.unique {D : Bool} {f : Test} (w : Arm z c D X f p u a)
    (hi : i ≤ a) (hp : u i = p) : i = first D a := by
  have h := w.start
  rcases Nat.lt_trichotomy i (first D a) with t | t | t
  · have := w.path.strict t (first_le D a); omega
  · exact t
  · have := w.path.strict t hi; omega

theorem link_meet {g g' t t' : Test} {w w' : Seq} {a' b' : Nat}
    (A : Arm z true true Y g p u a) (B : Arm z false true T g' p v b)
    (C : Arm z true false W t q w a') (D : Arm z false false W t' q w' b')
    (L : Alone u v a b p) (R : Alone w w' a' b' q) (YL : Apart Y W) (TL : Apart T W)
    (hi : i ≤ a+a'+1) (hj : j ≤ b+b'+1)
    (eq : link u w a i = link v w' b j) :
    (i = 0 ∧ j = 0) ∨ (i = a+a'+1 ∧ j = b+b'+1) := by
  rcases link_mem u w hi with ⟨f,x⟩|⟨k,f,x⟩ <;>
    rcases link_mem v w' hj with ⟨h,y⟩|⟨l,h,y⟩ <;> rw [x,y] at eq
  · have hh := L _ _ f h eq
    exact .inl ⟨A.unique f hh,B.unique h (eq.symm.trans hh)⟩
  · have := YL _ (A.path.mem _ f) _ (D.path.mem _ h)
    omega
  · have := TL _ (B.path.mem _ h) _ (C.path.mem _ f)
    omega
  · have hh := R _ _ f h eq
    have e1 : i-(a+1)=a' := C.unique f hh
    have e2 : j-(b+1)=b' := D.unique h (eq.symm.trans hh)
    omega



theorem clip (ha : n ≤ a+b+h+k) :
    ∃ x y s t : Nat, x ≤ a ∧ y ≤ b ∧ s ≤ h ∧ t ≤ k ∧ x+y+s+t = n :=
  ⟨min n a, min (n-a) b, min (n-a-b) h, n-a-b-h,by omega⟩

def budget (K : Nat) (z : Paint) (X : Bag) (F : Tile) (D : Bool) (Y : Bag)
    (p : Nat) (c : Bool) := robust K z c D Y (portion K z X F c D) p

/-- The two incoming neighbourhoods are allowed to be different. -/
theorem bridge_bound {F : Tile} {d : Nat}
    (hX : Free z X K) (hk : 2 ≤ K) (hw : W ⊆ X) (hq : q ∈ W)
    (br : ∀ t ∈ W, ∃ Y : Bag, Y ⊆ X ∧ Apart Y W ∧ p ∈ Y ∧
      (∀ x ∈ Y, ∀ c, rank K z X c x t = F c) ∧
      a ≤ budget K z X F true Y p true ∧ b ≤ budget K z X F true Y p false)
    (hg : h ≤ budget K z X F false W q true) (hd : d ≤ budget K z X F false W q false) :
    a+b+h+d+2 ≤ K := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨a',b',h',d',l1,l2,l3,l4,sum⟩ :=
    clip (show K-1 ≤ a+b+h+d by omega)
  obtain ⟨w,w',C,D,R⟩ := takePair hq hq
    (Nat.le_trans l3 hg) (Nat.le_trans l4 hd) (by omega)
  obtain ⟨Y,hy,yl,hp,cr,er,_⟩ := br (w 0) (C.path.mem _ (by omega))
  obtain ⟨T,ht,tl,hp',cb,_,eb⟩ := br (w' 0) (D.path.mem _ (by omega))
  obtain ⟨u,v,A,B,L⟩ := takePair hp hp' (Nat.le_trans l1 er) (Nat.le_trans l2 eb) (by omega)
  have rd := connect hX (by omega) A C hy hw
    (yl _ (A.path.mem _ (by omega)) _ (C.path.mem _ (by omega)))
    (cr _ (A.path.mem _ (by omega)) _)
  have bl := connect hX (by omega) B D ht hw
    (tl _ (B.path.mem _ (by omega)) _ (D.path.mem _ (by omega)))
    (cb _ (B.path.mem _ (by omega)) _)
  apply hX (link u w a') (link v w' b') (a'+h'+1) (b'+d'+1)
  refine ⟨rd,bl,by omega,by omega,by omega,?_,?_,?_⟩
  · rw [link_L _ _ (by omega),link_L _ _ (by omega)]
    exact A.start.trans B.start.symm
  · rw [link_R _ _ (by omega),link_R _ _ (by omega),
        show a'+h'+1-(a'+1) = h' by omega,show b'+d'+1-(b'+1) = d' by omega]
    exact C.start.trans D.start.symm
  · exact fun _ _ => link_meet A B C D L R yl tl


end
end Strong


namespace Strong
noncomputable section
variable {z : Paint} {u v : Seq} {c e : Bool} {X Y W T : Bag} {a b h i j k m K n p q r s : Nat}


theorem Path.grows (hu : Path z c Y u n) (hX : Free z X K) (hk : 0 < K) (hy : Y ⊆ X)
    (hi : i ≤ j) (hj : j < n) :
    rank K z X c (u i) (u (i+1)) + j ≤ rank K z X c (u j) (u (j+1)) + i := by
  have d := hu.incl hy
  induction hi with
  | refl => omega
  | @step j w ih =>
    have h : j < n := by omega
    have r := hX.rise hk (d.mem j (by omega)) (d.mem (j+1) (by omega))
      (d.mem (j+2) (by omega)) (d.step j h) (d.step (j+1) hj) (d.turn j (by omega))
    change rank K z X c (u i) (u (i+1)) + (j+1) ≤ rank K z X c (u (j+1)) (u (j+2)) + i
    have := ih h
    omega

theorem Path.bounds (hu : Path z c Y u n) (hX : Free z X K) (hk : 0 < K) (hy : Y ⊆ X)
    (hi : i < n) :
    i+1 ≤ rank K z X c (u i) (u (i+1)) ∧
    rank K z X c (u i) (u (i+1)) + (n-1) ≤ mx K z X c + i := by
  have d := hu.incl hy
  obtain ⟨_,_,pos,_⟩ := hX.ending hk (d.mem 0 (by omega))
    (d.mem 1 (by omega)) (d.step 0 (by omega)) c
  have u1 := hu.grows hX hk hy (Nat.zero_le i) hi
  change rank K z X c (u 0) (u 1) + i ≤ _ at u1
  have u2 := hu.grows hX hk hy (show i ≤ n-1 by omega) (by omega)
  have u3 := rank_le K z X c (u (n-1)) (u (n-1+1))
  omega

def headroom (K : Nat) (z : Paint) (X : Bag) (D c : Bool) (h : Nat) :=
  if D then mx K z X c - h else h

theorem piece {F : Tile} {D : Bool}
    (hX : Free z X K) (hk : 0 < K) (hy : Y ⊆ X)
    (fix : ∀ p ∈ Y, row K z X c p (F (!c)) = h)
    (cap : ∀ p ∈ Y, ∀ u n, Arm z c D Y (portion K z X F c D) p u n → n ≤ a) :
    mx K z Y c ≤ a + headroom K z X D c h := by
  apply mx_le
  intro u n path
  apply Classical.byContradiction
  intro bad
  unfold headroom at bad
  cases D with
  | true =>
    simp only [if_true] at bad
    have ob := cap _ (path.mem 0 (by omega)) u (a+1)
    suffices g : Arm z c true Y (portion K z X F c true) (u 0) u (a+1) by
      have := ob g; omega
    refine ⟨path.pre (by omega),rfl,?_⟩
    intro i hi
    change F (!c) ≤ rank K z X (!c) (u i) (u (i+1))
    have up := (path.bounds hX hk hy (show i<n by omega)).2
    by_cases x : rank K z X (!c) (u i) (u (i+1)) ≤ F (!c)
    · have low := hX.after hk (hy (path.mem i (by omega))) (hy (path.mem (i+1) (by omega)))
        (path.step i (by omega)) x
      rw [fix _ (path.mem _ (by omega))] at low
      omega
    · omega
  | false =>
    change ¬ n ≤ a+h at bad
    let t := n-(a+1)
    have e : t+(a+1)=n := by unfold t; omega
    have w := path.sub (show t+(a+1) ≤ n by omega)
    have ob := cap _ (path.mem n (by omega)) (fun i => u (t+i)) (a+1)
    suffices g : Arm z c false Y (portion K z X F c false) (u n)
        (fun i => u (t+i)) (a+1) by have := ob g; omega
    refine ⟨w,congrArg u e,?_⟩
    intro i hi
    change rank K z X (!c) (u (t+i)) (u (t+i+1)) ≤ F (!c)
    have low := (path.bounds hX hk hy (show t+i<n by omega)).1
    by_cases x : F (!c) ≤ rank K z X (!c) (u (t+i)) (u (t+i+1))
    · have up := before (hy (path.mem (t+i) (by omega))) (path.step (t+i) (by omega)) x
      rw [fix _ (path.mem _ (by omega))] at up
      omega
    · omega


end
end Strong


namespace Strong
noncomputable section
variable {z : Paint} {u v : Seq} {c e : Bool} {X Y W T : Bag} {a b h i j k m K n p q r s : Nat}


variable {α β : Type} {L M : List α}

theorem pick (P : α → Bool) (L : List α) : (L.filter P).length +
    (L.filter (fun x => !(P x))).length = L.length := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    cases h : P a <;> simp [h] <;> omega

theorem large (L : List α) (f : α → Nat) (bound : ∀ x ∈ L, f x < n)
    (pos : 0 < L.length) :
    ∃ t : Nat, L.length ≤ n * (L.filter (fun x => decide (f x = t))).length := by
  induction n generalizing L with
  | zero =>
    cases L with
    | nil => simp at pos
    | cons x l => have := bound x (by simp); omega
  | succ n ih =>
    let yes : α → Bool := fun x => decide (f x = n)
    let no : α → Bool := fun x => !(yes x)
    let A := L.filter yes
    let B := L.filter no
    have e : A.length+B.length=L.length := pick _ _
    by_cases ht : L.length ≤ (n+1)*A.length
    · exact ⟨n,ht⟩
    rw [Nat.succ_mul] at ht
    have hz : A.length*n < B.length := by rw [Nat.mul_comm]; omega
    have b : ∀ x ∈ B, f x < n := by
      intro x hx
      obtain ⟨u,w⟩ := List.mem_filter.mp hx
      simp only [no,yes,Bool.not_eq_true'] at w
      have := bound x u
      by_cases z : f x = n
      · simp [z] at w
      · omega
    obtain ⟨t,y⟩ := ih B b (by omega)
    let W := fun x => decide (f x = t)
    have le := (List.filter_sublist (p:=no) (l:=L) |>.filter W).length_le
    change (B.filter W).length ≤ (L.filter W).length at le
    change B.length ≤ n * (B.filter W).length at y
    have u := Nat.mul_le_mul_left n le
    have zz : n*A.length < n*(L.filter W).length := by
      rw [Nat.mul_comm] at hz
      omega
    have v : A.length ≤ (L.filter W).length := by
      by_cases g : (L.filter W).length ≤ A.length
      · have := Nat.mul_le_mul_left n g; omega
      · omega
    refine ⟨t,?_⟩
    change L.length ≤ (n+1)*(L.filter W).length
    rw [Nat.succ_mul]
    omega

def Listed (n h : Nat) (v : Bag) := v.length=n ∧ ∀ t ∈ v, t < h

theorem largeCode (f : α → Bag) (bound : ∀ x ∈ L, Listed n h (f x))
    (pos : 0 < L.length) :
    ∃ v : Bag, L.length ≤ h^n * (L.filter (fun x => decide (f x = v))).length := by
  induction n generalizing L f with
  | zero =>
    have all : L.filter (fun x => decide (f x = [])) = L := by
      apply List.filter_eq_self.mpr
      intro x hx
      exact decide_eq_true (List.length_eq_zero_iff.mp (bound x hx).1)
    exact ⟨[],by rw [all,Nat.pow_zero,Nat.one_mul]; exact Nat.le_refl _⟩
  | succ n ih =>
    let a (x : α) := (f x).headD 0
    let g (x : α) := (f x).tail
    have pieces (x : α) (hx : x ∈ L) :
        a x < h ∧ Listed n h (g x) ∧ f x = a x :: g x := by
      have H := bound x hx
      unfold a g
      unfold Listed at *
      cases t : f x with
      | nil => simp [t] at H
      | cons p w =>
        simp only [t,List.length_cons,Nat.succ.injEq,List.forall_mem_cons] at H
        exact ⟨H.2.1,⟨H.1,H.2.2⟩,rfl⟩
    obtain ⟨p,u⟩ := large L a (fun x hx => (pieces x hx).1) pos
    let A := L.filter (fun x => decide (a x=p))
    change L.length ≤ h*A.length at u
    have hp : 0 < A.length := by
      by_cases hh : A.length=0
      · rw [hh,Nat.mul_zero] at u; omega
      · omega
    obtain ⟨v,w⟩ := ih (L:=A) g
      (fun x hx => (pieces x (List.mem_filter.mp hx).1).2.1) hp
    have s : (A.filter (fun x => decide (g x=v))).Sublist
          (L.filter (fun x => decide (f x=p::v))) := by
      have eq : ((A.filter (fun x => decide (g x=v))).filter
          (fun x => decide (f x=p::v))) = A.filter (fun x => decide (g x=v)) := by
        apply List.filter_eq_self.mpr
        intro x hx
        obtain ⟨h1,h2⟩ := List.mem_filter.mp hx
        obtain ⟨h3,h4⟩ := List.mem_filter.mp h1
        apply decide_eq_true
        rw [(pieces x h3).2.2,of_decide_eq_true h2,of_decide_eq_true h4]
      conv => lhs; rw [← eq]
      exact (List.filter_sublist.trans List.filter_sublist).filter _
    refine ⟨p::v,Nat.le_trans u ?_⟩
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_trans w (Nat.mul_le_mul_left _ s.length_le))

def mass (f : α → Nat) : List α → Nat
  | [] => 0
  | x::l => f x + mass f l

theorem mass_add (f g : α → Nat) (L : List α) :
    mass (fun x => f x + g x) L = mass f L + mass g L := by
  induction L with
  | nil => rfl
  | cons x l ih => rw [mass,ih,mass,mass]; omega

theorem mass_max (f : α → Nat) (L : List α) (hp : 0 < L.length) :
    ∃ x ∈ L, mass f L ≤ L.length * f x := by
  induction L with
  | nil => simp at hp
  | cons a l ih =>
    by_cases h : l.length = 0
    · have e := List.length_eq_zero_iff.mp h
      subst l; exact ⟨a,by simp,by simp [mass]⟩
    obtain ⟨x,xl,xh⟩ := ih (by omega)
    by_cases y : f x ≤ f a
    · have := Nat.mul_le_mul_left l.length y
      exact ⟨a,by simp,by rw [mass,List.length_cons,Nat.succ_mul]; omega⟩
    · exact ⟨x, List.mem_cons_of_mem _ xl, by rw [mass,List.length_cons,Nat.succ_mul]; omega⟩

def pairs (L : List α) (R : List β) : List (α × β) :=
  L.flatMap (fun x => R.map (fun y => (x,y)))

theorem pairs_iff {R : List β} {x : α × β} :
    x ∈ pairs L R ↔ x.1 ∈ L ∧ x.2 ∈ R := by
  cases x
  simp [pairs]

theorem pair_size (L : List α) (R : List β) : (pairs L R).length = L.length * R.length := by
  induction L with
  | nil => simp [pairs]
  | cons x l ih =>
    unfold pairs at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem pair_mass (L : List α) (R : List β) (f : α × β → Bool) :
    ((pairs L R).filter f).length =
    mass (fun x => (R.filter (fun y => f (x,y))).length) L := by
  induction L with
  | nil => rfl
  | cons x l ih =>
    unfold pairs at *
    rw [List.flatMap_cons,List.filter_append,List.length_append,List.filter_map,
      List.length_map,ih,mass]
    rfl

theorem transpose_mass (L : List α) (R : List β) (f : α × β → Bool) :
    ((pairs L R).filter f).length = ((pairs R L).filter (fun e => f (e.2,e.1))).length := by
  rw [pair_mass,pair_mass]
  induction L with
  | nil =>
    induction R with
    | nil => rfl
    | cons y r ih => 
      change 0 = 0 + mass (fun y => (List.filter (fun z => f (z,y)) []).length) r
      rw [Nat.zero_add]; exact ih
  | cons x l ih =>
    have step : ∀ y, ((x::l).filter (fun z => f (z,y))).length =
        (if f (x,y) then 1 else 0) + (l.filter (fun z => f (z,y))).length := by
      intro y; cases h : f (x,y) <;> simp [h,Nat.add_comm]
    have e : ∀ S : List β, mass (fun y => if f (x,y) then 1 else 0) S =
        (S.filter (fun y => f (x,y))).length := by
      intro S; induction S with
      | nil => rfl
      | cons y s sIH => cases h : f (x,y) <;> simp [mass,h,sIH,Nat.add_comm]
    rw [mass,ih]
    simp only [step,mass_add,e]


end
end Strong


namespace Strong
noncomputable section
variable {z : Paint} {u v : Seq} {c e : Bool} {X Y W T : Bag} {a b h i j k m K n p q r s : Nat}


def Inc (X : Bag) := X.Pairwise (fun i j => i < j)
def later (D : Bool) (x y : Nat) : Prop := if D then x<y else y<x

theorem free_nat (W : Bag) (hw : W.length ≤ n) : ∃ x, x ≤ n ∧ x ∉ W := by
  induction n generalizing W with
  | zero =>
    have h := List.length_eq_zero_iff.mp (by omega : W.length=0)
    exact ⟨0,Nat.le_refl _,by simp [h]⟩
  | succ n ih =>
    by_cases h : n+1 ∈ W
    · obtain ⟨x,hx,ne⟩ := ih (W.erase (n+1)) (by rw [List.length_erase_of_mem h]; omega)
      rw [List.mem_erase_of_ne (show x ≠ n+1 by omega)] at ne
      exact ⟨x,by omega,ne⟩
    · exact ⟨n+1,Nat.le_refl _,h⟩

theorem greedy (D : Bool) (g : Nat → Bag)
    (hg : ∀ x, (g x).length ≤ n) (order : X.Pairwise (later D)) :
    ∃ f : Nat → Nat, (∀ x ∈ X, f x ≤ n) ∧
    ∀ x ∈ X, ∀ y ∈ X, later D x y → y ∈ g x → f x ≠ f y := by
  induction X with
  | nil => exact ⟨fun _ => 0, by simp⟩
  | cons a l ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp order
    obtain ⟨f,b,ok⟩ := ih tail
    obtain ⟨i,ii,w⟩ := free_nat ((g a).map f) (by rw [List.length_map]; exact hg a)
    have dia (x : Nat) (hx : x ∈ l) : a ≠ x ∧ ¬later D x a := by
      have h := first x hx
      cases D <;> simp only [later, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega
    refine ⟨fun x => if x=a then i else f x,?_,?_⟩
    · intro x hx
      dsimp only
      split
      · exact ii
      · exact b _ ((List.mem_cons.mp hx).resolve_left (by assumption))
    · intro x hx y hy t hy'
      rcases List.mem_cons.mp hy with y0|yl
      · subst y
        rcases List.mem_cons.mp hx with x0|xl
        · subst x; unfold later at t; split at t <;> omega
        · exact ((dia x xl).2 t).elim
      dsimp only
      rw [if_neg (dia y yl).1.symm]
      rcases List.mem_cons.mp hx with x0|xl
      · subst x
        rw [if_pos rfl]
        intro he; apply w
        exact List.mem_map.mpr ⟨y,hy',he.symm⟩
      · rw [if_neg (dia x xl).1.symm]
        exact ok _ xl _ yl t hy'

theorem thin (D : Bool) (g : Nat → Bag)
    (hg : ∀ x, (g x).length ≤ n) (order : Inc X) (pos : 0 < X.length) :
    ∃ Y : Bag, Y.Sublist X ∧ X.length ≤ (n+1)*Y.length ∧
    ∀ x ∈ Y, ∀ y ∈ Y, later D x y → y ∉ g x := by
  have aux : ∃ f : Nat → Nat, (∀ x ∈ X, f x ≤ n) ∧
      ∀ x ∈ X, ∀ y ∈ X, later D x y → y ∈ g x → f x ≠ f y := by
    cases D with
    | true => exact greedy true g hg order
    | false =>
      have s : X.reverse.Pairwise (later false) := List.pairwise_reverse.mpr order
      simpa only [List.mem_reverse] using greedy false g hg s
  obtain ⟨f,fb,ff⟩ := aux
  obtain ⟨i,le⟩ := large X f (n:=n+1) (fun x hx => Nat.lt_succ_of_le (fb x hx)) pos
  refine ⟨_,List.filter_sublist,le,?_⟩
  intro x hx y hy h t
  obtain ⟨ux,ex⟩ := List.mem_filter.mp hx
  obtain ⟨uy,ey⟩ := List.mem_filter.mp hy
  exact ff _ ux _ uy h t ((of_decide_eq_true ex).trans (of_decide_eq_true ey).symm)

theorem Arm.away {D : Bool} {f : Test} (g : Arm z c D X f p u n)
    (hi : i ≤ n) (ne : u i ≠ p) : later D p (u i) := by
  have t := g.start
  cases D with
  | true =>
    change u 0=p at t
    have h : 0<i := by
      by_cases H : i=0
      · subst i; contradiction
      · omega
    have := g.path.strict h hi
    change p < u i; omega
  | false =>
    change u n=p at t
    have h : i<n := by by_cases h:i=n; subst i; contradiction; omega
    have := g.path.strict h (Nat.le_refl n)
    change u i < p; omega

theorem zero_product {r : Nat} (hp : 0 < n) (e : n ≤ m * r) : 0 < r := by
  by_cases h : r=0
  · rw [h,Nat.mul_zero] at e; omega
  · omega

theorem shrink {F : Tile} {D : Bool} {g h : Tile}
    (hX : Free z X K) (hk : 0<K) (hy : Y ⊆ X) (ht : T ⊆ Y)
    (order : Inc T) (pos : 0 < T.length)
    (m1 : ∀ p ∈ T, ∀ c, row K z X c p (F (!c)) = h c)
    (m2 : ∀ p ∈ T, ∀ c, budget K z X F D Y p c = g c) :
    ∃ Z : Bag, Z.Sublist T ∧ T.length ≤ (2*K+1)*Z.length ∧
      ∀ c, mx K z Z c ≤ g c + headroom K z X D c (h c) := by
  have defn (p : Nat) (c : Bool) := blocker (hX.sub hy) hk c D (portion K z X F c D) p
  let w (p : Nat) (c : Bool) := Classical.choose (defn p c)
  have spec (p : Nat) (c : Bool) := Classical.choose_spec (defn p c)
  let block (p : Nat) := w p true ++ w p false
  have ub (p : Nat) : (block p).length ≤ 2*K := by
    have u : (w p true).length ≤ K := (spec p true).1
    have v : (w p false).length ≤ K := (spec p false).1
    unfold block; rw [List.length_append]; omega
  obtain ⟨Z,zz,le,no⟩ := thin D block ub order pos
  have zy := zz.subset.trans ht
  refine ⟨Z,zz,le,?_⟩
  intro c
  apply piece (F:=F) hX hk (zy.trans hy) (fun p hp => m1 _ (zz.subset hp) c)
  intro p hp u n d
  rw [←m2 _ (zz.subset hp) c]
  apply (spec p c).2 n u ⟨d.path.incl zy,d.start,d.allow⟩
  intro i hi ne mem
  apply no p hp (u i) (d.path.mem i hi) (d.away hi ne)
  apply List.mem_append.mpr
  change u i ∈ w p c at mem
  cases c
  · exact .inr mem
  · exact .inl mem

end
end Strong


namespace Strong
noncomputable section
variable {z : Paint} {u v : Seq} {c e : Bool} {X Y W T : Bag} {a b h i j k m K n p q r s : Nat}


theorem cell_row {L R : Bag} {P : Nat × Nat → Bool}
    (pL : 0 < L.length) (_pR : 0 < R.length)
    (hs : (pairs L R).length ≤ k * ((pairs L R).filter P).length) :
    ∃ x ∈ L, ∃ W : Bag, W.Sublist R ∧ R.length ≤ k * W.length ∧ ∀ y ∈ W, P (x,y) := by
  rw [pair_size,pair_mass] at hs
  obtain ⟨x,xl,le⟩ :=
    mass_max (fun x => (R.filter (fun y => P (x,y))).length) L pL
  have w := Nat.le_trans hs (Nat.mul_le_mul_left k le)
  rw [←Nat.mul_assoc,Nat.mul_comm k L.length,Nat.mul_assoc] at w
  exact ⟨x,xl,_,List.filter_sublist,Nat.le_of_mul_le_mul_left w pL,
         fun _ hy => (List.mem_filter.mp hy).2⟩

theorem largeCross {L R : Bag}
    (pL : 0 < L.length) (pR : 0 < R.length)
    (f : Nat → Nat → Bag) (bnd : ∀ x ∈ L, ∀ y ∈ R, Listed n h (f x y)) :
    ∃ x ∈ L, ∃ y ∈ R, ∃ U W : Bag, U.Sublist L ∧ W.Sublist R ∧
      L.length ≤ h^n*U.length ∧ R.length ≤ h^n*W.length ∧
      ∃ a ∈ L, ∃ b ∈ R,
      (∀ u ∈ U, f u y = f a b) ∧ (∀ w ∈ W, f x w = f a b) := by
  have hp : 0 < (pairs L R).length := by rw [pair_size]; exact Nat.mul_pos pL pR
  obtain ⟨v,ex⟩ := largeCode (L:=pairs L R) (fun e => f e.1 e.2)
    (fun e he => bnd _ (pairs_iff.mp he).1 _ (pairs_iff.mp he).2) hp
  let P := fun e : Nat × Nat => decide (f e.1 e.2 = v)
  obtain ⟨x,xl,W,ww,wg,ω⟩ := cell_row (P:=P) pL pR ex
  have rev : (pairs R L).length ≤ h^n * ((pairs R L).filter (fun e => P (e.2,e.1))).length :=
    by rw [←transpose_mass L R P,pair_size,Nat.mul_comm,←pair_size]; exact ex
  obtain ⟨y,yr,U,uu,ug,υ⟩ := cell_row pR pL rev
  obtain ⟨b,bw⟩ := List.exists_mem_of_length_pos (zero_product pR wg)
  have e : f x b = v := of_decide_eq_true (ω b bw)
  refine ⟨x,xl,y,yr,U,W,uu,ww,ug,wg,x,xl,b,ww.subset bw,?_,?_⟩
  · intro t ht; rw [e]; exact of_decide_eq_true (υ t ht)
  · intro t ht; rw [e]; exact of_decide_eq_true (ω t ht)

def digits (f : Tile) : Bag := [f true,f false]

theorem sameDigit {f g : Tile} (eq : digits f = digits g) : f=g := by
  simp [digits] at eq
  funext c; cases c
  · exact eq.2
  · exact eq.1

theorem subClass (f : Nat → Tile) (cap : ∀ x ∈ X, ∀ c, f x c < h)
    (pos : 0<X.length) :
    ∃ x ∈ X, ∃ Y : Bag, Y.Sublist X ∧ X.length ≤ h^2*Y.length ∧ ∀ y ∈ Y, f y = f x := by
  have ok (x : Nat) (hx : x ∈ X) : Listed 2 h (digits (f x)) :=
    ⟨rfl,by simp [digits,cap _ hx]⟩
  obtain ⟨v,le⟩ := largeCode (L:=X) (digits ∘ f) ok pos
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (zero_product pos le)
  obtain ⟨a,w⟩ := List.mem_filter.mp hx
  refine ⟨x,a,_,List.filter_sublist,le,?_⟩
  intro y hy
  exact sameDigit ((of_decide_eq_true (List.mem_filter.mp hy).2).trans
    (of_decide_eq_true w).symm)

def edge (K : Nat) (z : Paint) (X : Bag) (p q : Nat) : Tile :=
  fun c => rank K z X c p q

def corner (K : Nat) (z : Paint) (X : Bag) (F : Tile) (p : Nat) : Tile :=
  fun c => row K z X c p (F (!c))

def face (K : Nat) (z : Paint) (X : Bag) (p q : Nat) : Bag :=
  let F := edge K z X p q
  digits F ++ digits (corner K z X F p) ++ digits (corner K z X F q)

def neigh (K : Nat) (z : Paint) (X L : Bag) (p q : Nat) :=
  L.filter (fun t => decide (face K z X t q = face K z X p q))

def label (K : Nat) (z : Paint) (X L : Bag) (p q : Nat) : Bag :=
  face K z X p q ++ digits (budget K z X (edge K z X p q) true (neigh K z X L p q) p)

theorem label_bound (K : Nat) (z : Paint) (X L : Bag) (p q : Nat) :
    Listed 8 (K+1) (label K z X L p q) := by
  have u (c) : edge K z X p q c < K+1 :=
    Nat.lt_succ_of_le (Nat.le_trans (rank_le _ _ _ _ _ _) (Nat.le_trans (mx_bound _ _ _ _)
      (Nat.sub_le _ _)))
  have w (t : Nat) (c) : corner K z X (edge K z X p q) t c < K+1 :=
    Nat.lt_succ_of_le (Nat.le_trans (row_le _ _ _ _ _ _) (Nat.le_trans (mx_bound _ _ _ _)
      (Nat.sub_le _ _)))
  have l (c) :
      budget K z X (edge K z X p q) true (neigh K z X L p q) p c < K+1 :=
    Nat.lt_succ_of_le (Nat.le_trans (robust_le _ _ _ _ _ _ _) (Nat.sub_le _ _))
  refine ⟨rfl,?_⟩
  simp [label,face,digits,u,w,l]

theorem face_eq (e : face K z X p q = face K z X a b) :
    edge K z X p q = edge K z X a b ∧
    corner K z X (edge K z X a b) p = corner K z X (edge K z X a b) a ∧
    corner K z X (edge K z X a b) q = corner K z X (edge K z X a b) b := by
  have h := e
  simp only [face,digits,List.cons_append,List.nil_append,List.cons.injEq] at h
  have he : edge K z X p q = edge K z X a b := sameDigit (by
    simp only [digits,List.cons.injEq]; exact ⟨h.1,h.2.1,trivial⟩)
  rw [he] at h
  refine ⟨he, sameDigit ?_,sameDigit ?_⟩
  · simp only [digits,List.cons.injEq]; exact ⟨h.2.2.1,h.2.2.2.1,trivial⟩
  · simp only [digits,List.cons.injEq]; exact h.2.2.2.2

theorem lab_eq {L : Bag} (e : label K z X L p q = label K z X L a b) :
    face K z X p q = face K z X a b ∧
    budget K z X (edge K z X a b) true (neigh K z X L p q) p =
      budget K z X (edge K z X a b) true (neigh K z X L a b) a := by
  have H := e
  simp only [label,face,digits,List.cons_append,List.nil_append,List.cons.injEq] at H
  have h : face K z X p q = face K z X a b := by
    simp only [face,digits,List.cons_append,List.nil_append,List.cons.injEq]
    exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2.1,H.2.2.2.2.2.1,trivial⟩
  rw [(face_eq h).1] at H
  refine ⟨h, sameDigit ?_⟩
  simp only [digits,List.cons.injEq]
  exact H.2.2.2.2.2.2

theorem neigh_eq {L : Bag} (e : face K z X p q = face K z X a q) :
    neigh K z X L p q = neigh K z X L a q := by unfold neigh; rw [e]

end
end Strong


namespace Strong
noncomputable section
variable {z : Paint} {u v : Seq} {c e : Bool} {X Y W T : Bag} {a b h i j k m K n p q r s : Nat}


def Close (K : Nat) (z : Paint) (X T : Bag) (d : Nat) :=
  ∀ p ∈ T, ∀ q ∈ T, ∀ c j, 0<j → row K z X c q j ≤ row K z X c p j + d

theorem length_cost {L J U Z : Bag} (hk : 2 ≤ K)
    (e : T.length ≤ 3 * L.length) (w : L.length ≤ (K+1)^8*J.length)
    (u : J.length ≤ (K+1)^2*U.length) (v : U.length ≤ (2*K+1)*Z.length) :
    T.length ≤ (K+1)^13 * Z.length := by
  have h : 2*K+1 ≤ (K+1)^2 := by
    rw [Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]; omega
  have s : 3 ≤ (K+1)^1 := by rw [Nat.pow_one]; omega
  have h1 := Nat.le_trans v (Nat.mul_le_mul_right _ h)
  have h2 := Nat.le_trans u (Nat.mul_le_mul_left _ h1)
  have h3 := Nat.le_trans w (Nat.mul_le_mul_left _ h2)
  have h4 := Nat.le_trans e (Nat.mul_le_mul_right _ s)
  have h5 := Nat.le_trans h4 (Nat.mul_le_mul_left _ h3)
  rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,
    ←Nat.pow_add] at h5
  exact h5

theorem halves (order : Inc T) (hp : 2 ≤ T.length) :
    ∃ L R : Bag, L.Sublist T ∧ R.Sublist T ∧ Apart L R ∧
      T.length ≤ 3*L.length ∧ T.length ≤ 3*R.length := by
  let n := T.length / 2
  refine ⟨T.take n,T.drop n,List.take_sublist _ _,List.drop_sublist _ _,?_,?_,?_⟩
  · have a : ((T.take n)++(T.drop n)).Pairwise (fun i j => i < j) := by
      rw [List.take_append_drop]; exact order
    exact (List.pairwise_append.mp a).2.2
  · rw [List.length_take]; unfold n; omega
  · rw [List.length_drop]; unfold n; omega

theorem left_side {L R U : Bag} (hX : Free z X K) (hk : 2≤K)
    (hl : L.Sublist T) (tx : T ⊆ X) (ul : U.Sublist L) (order : Inc T)
    (pos : 0 < U.length) (_hr : q ∈ R)
    (u : ∀ t ∈ U, label K z X L t q = label K z X L a b) :
    ∃ Z : Bag, Z.Sublist T ∧ U.length ≤ (2*K+1)*Z.length ∧ ∀ c,
      mx K z Z c ≤ budget K z X (edge K z X a b) true (neigh K z X L a b) a c +
      (mx K z X c - corner K z X (edge K z X a b) a c) := by
  obtain ⟨x,xu⟩ := List.exists_mem_of_length_pos pos
  let N := neigh K z X L x q
  have nl : N.Sublist L := List.filter_sublist
  have eq (t : Nat) (ht : t ∈ U) : face K z X t q = face K z X x q :=
    (lab_eq (u t ht)).1.trans ((lab_eq (u x xu)).1).symm
  have un : U ⊆ N := fun {t} ht => List.mem_filter.mpr ⟨ul.subset ht,decide_eq_true (eq t ht)⟩
  have ut := ul.trans hl
  have cp (t : Nat) (ht : t ∈ U) := (face_eq (lab_eq (u t ht)).1).2.1
  have bp (t : Nat) (ht : t ∈ U) := (lab_eq (u t ht)).2
  obtain ⟨Z,zu,sz,bd⟩ := shrink (D:=true) (F:=edge K z X a b)
    (g:=budget K z X (edge K z X a b) true (neigh K z X L a b) a)
    (h:=corner K z X (edge K z X a b) a) hX (by omega)
    ((nl.trans hl).subset.trans tx) un (List.Pairwise.sublist ut order) pos
    (fun t ht c => congrFun (cp t ht) c)
    (fun t ht c => by
      have o := bp t ht
      rw [neigh_eq (L:=L) (eq _ ht)] at o
      exact congrFun o c)
  exact ⟨Z,zu.trans ut,sz,bd⟩

theorem right_side {L R W : Bag} (hX : Free z X K) (hk : 2≤K)
    (hl : L.Sublist T) (hr : R.Sublist T) (tx : T ⊆ X) (wr : W.Sublist R) (order : Inc T)
    (pos : 0 < W.length) (hp : p ∈ L) (apart : Apart L R)
    (w : ∀ t ∈ W, label K z X L p t = label K z X L a b) :
    ∃ V Z : Bag, Z.Sublist T ∧ W.length ≤ (K+1)^2 * V.length ∧
      V.length ≤ (2*K+1)*Z.length ∧
      ∃ g : Tile, budget K z X (edge K z X a b) true (neigh K z X L a b) a true +
        budget K z X (edge K z X a b) true (neigh K z X L a b) a false +
        g true + g false + 2 ≤ K ∧ ∀ c,
        mx K z Z c ≤ g c + corner K z X (edge K z X a b) b c := by
  let F := edge K z X a b
  let G := budget K z X F true (neigh K z X L a b) a
  have wt := wr.trans hr
  have wx := wt.subset.trans tx
  have br : ∀ t ∈ W, ∃ Y : Bag, Y ⊆ X ∧ Apart Y W ∧ p ∈ Y ∧
      (∀ x ∈ Y, ∀ c, rank K z X c x t = F c) ∧
      G true ≤ budget K z X F true Y p true ∧ G false ≤ budget K z X F true Y p false := by
    intro t ht
    let N := neigh K z X L p t
    have nl : N.Sublist L := List.filter_sublist
    have e := lab_eq (w t ht)
    refine ⟨N,(nl.trans hl).subset.trans tx,
      fun _ hx _ hy => apart _ (nl.subset hx) _ (wr.subset hy),
      List.mem_filter.mpr ⟨hp,decide_eq_true rfl⟩,?_,?_,?_⟩
    · intro x hx c
      have u : face K z X x t = face K z X p t :=
        of_decide_eq_true (List.mem_filter.mp hx).2
      exact congrFun (face_eq (u.trans e.1)).1 c
    · exact Nat.le_of_eq (congrFun e.2 true).symm
    · exact Nat.le_of_eq (congrFun e.2 false).symm
  let f := budget K z X F false W
  have up (t : Nat) (_ : t ∈ W) (c : Bool) : f t c < K+1 :=
    Nat.lt_succ_of_le (Nat.le_trans (robust_le _ _ _ _ _ _ _) (Nat.sub_le _ _))
  obtain ⟨q,hq,V,vw,le,eq⟩ := subClass f up pos
  have s := bridge_bound hX hk wx hq br (Nat.le_refl (f q true)) (Nat.le_refl (f q false))
  have vt := vw.trans wt
  have cp (t : Nat) (ht : t ∈ V) := (face_eq (lab_eq (w t (vw.subset ht))).1).2.2
  obtain ⟨Z,zv,sz,bd⟩ := shrink (D:=false) (F:=F) (g:=f q)
    (h:=corner K z X F b) hX (by omega)
    wx vw.subset (List.Pairwise.sublist vt order) (zero_product pos le)
    (fun t ht c => congrFun (cp t ht) c)
    (fun t ht c => congrFun (eq t ht) c)
  exact ⟨V,Z,zv.trans vt,le,sz,f q,s,bd⟩



theorem solo (z : Paint) (K p : Nat) : span K z [p] = 0 := by
  have b (c : Bool) : mx K z [p] c ≤ 0 := by
    apply mx_le
    intro u n d
    by_cases m : 0 < n
    · have e1 := List.mem_singleton.mp (d.mem 0 (by omega))
      have e2 := List.mem_singleton.mp (d.mem 1 m)
      have e3 := d.step 0 m
      change u 0 < u 1 at e3
      omega
    · omega
  have a := b true
  have d := b false
  unfold span; omega

/-- The quantitative gluing step. No consistency assumption on the colouring. -/
theorem reduce {d : Nat} (hX : Free z X K) (hk : 2≤K) (tx : T ⊆ X)
    (order : Inc T) (pos : 0<T.length) (close : Close K z X T d) :
    ∃ Z : Bag, Z.Sublist T ∧ T.length ≤ (K+1)^13*Z.length ∧
      2 * span K z Z ≤ K + span K z X + 2*d := by
  by_cases small : T.length < 2
  · cases T with
    | nil => simp at pos
    | cons p l =>
      rw [List.length_cons] at small
      have : l=[] := List.length_eq_zero_iff.mp (by omega)
      subst l
      refine ⟨[p],List.Sublist.refl _,?_,by rw [solo]; omega⟩
      change 1 ≤ (K+1)^13*1
      rw [Nat.mul_one]
      have : 0 < (K+1)^13 := Nat.pow_pos (show 0<K+1 by omega)
      exact this
  obtain ⟨L,R,hl,hr,ap,ls,rs⟩ := halves order (by omega)
  have l := zero_product pos ls
  have r := zero_product pos rs
  obtain ⟨p,hp,q,hq,U,W,ul,wr,us,ws,a,ha,b,hb,u,w⟩ :=
    largeCross l r (label K z X L) (fun x _ y _ => label_bound _ _ _ _ x y)
  obtain ⟨Y,yt,sz,lm⟩ := left_side hX hk hl tx ul order (zero_product l us) hq u
  obtain ⟨V,Z,zt,lt,sz',g,cap,rm⟩ := right_side hX hk hl hr tx wr order
    (zero_product r ws) hp ap w
  have fy := length_cost hk ls us (show U.length ≤ (K+1)^2 * U.length by
      have t := Nat.mul_le_mul_right U.length (show 1 ≤ (K+1)^2 from Nat.pow_pos (by omega))
      simpa only [Nat.one_mul] using t) sz
  have fz := length_cost hk rs ws lt sz'
  have ht := hl.subset ha
  have hb' := hr.subset hb
  let F := edge K z X a b
  let G := budget K z X F true (neigh K z X L a b) a
  have e (c : Bool) : mx K z Y c + mx K z Z c ≤
      G c + g c + mx K z X c + d := by
    have h : corner K z X F b c ≤ corner K z X F a c + d :=
      close _ ht _ hb' c (F (!c)) (by
        obtain ⟨_,_,u,_⟩ := hX.ending (by omega) (tx ht) (tx hb') (ap _ ha _ hb) (!c)
        exact u)
    have j : corner K z X F a c ≤ mx K z X c := row_le _ _ _ _ _ _
    have v : mx K z Y c ≤ G c + (mx K z X c - corner K z X F a c) := lm c
    have u : mx K z Z c ≤ g c + corner K z X F b c := rm c
    omega
  change G true + G false + g true + g false + 2 ≤ K at cap
  have red := e true
  have blue := e false
  by_cases cmp : span K z Y ≤ span K z Z
  · exact ⟨Y,yt,fy,by unfold span at *; omega⟩
  · exact ⟨Z,zt,fz,by unfold span at *; omega⟩


end
end Strong


namespace Strong
noncomputable section
variable {z : Paint} {u v : Seq} {c e : Bool} {X Y W T : Bag} {a b h i j k m K n p q r s : Nat}


/-- Sample both row and column counts at multiples of d. -/
def sample (K : Nat) (z : Paint) (X : Bag) (p d : Nat) : Nat → Bag
  | 0 => []
  | t+1 => row K z X true p ((t+1)*d) :: row K z X false p ((t+1)*d) ::
    sample K z X p d t

theorem listed_sample (K : Nat) (z : Paint) (X : Bag) (p d n : Nat) :
    Listed (2*n) (K+1) (sample K z X p d n) := by
  induction n with
  | zero => exact ⟨rfl,by simp [sample]⟩
  | succ n ih =>
    have u (c : Bool) : row K z X c p ((n+1)*d) < K+1 := by
      have := row_le K z X c p ((n+1)*d)
      have := mx_bound K z X c
      omega
    unfold Listed at *
    simp only [sample,List.length_cons,List.forall_mem_cons]
    exact ⟨by omega,u true,u false,ih.2⟩

theorem sample_rows {d t : Nat} (eq : sample K z X p d n = sample K z X q d n)
    (le : t ≤ n) (pos : 0<t) (c : Bool) : row K z X c p (t*d) = row K z X c q (t*d) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sample,sample,List.cons.injEq,List.cons.injEq] at eq
    by_cases h : t ≤ n
    · exact ih eq.2.2 h
    · have : t=n+1 := by omega
      subst t
      cases c
      · exact eq.2.1
      · exact eq.1

theorem sample_close {d : Nat} (hd : 0<d)
    (eq : sample K z X p d (K/d) = sample K z X q d (K/d)) (c : Bool) (j : Nat) (hj : 0<j) :
    row K z X c q j ≤ row K z X c p j + (d-1) := by
  apply Classical.byContradiction
  intro h
  let v := row K z X c p j
  let t := v / d + 1
  have ht : 0<t := Nat.zero_lt_succ _
  have hit : v < t*d := Nat.lt_mul_of_div_lt (show v/d<t by unfold t; omega) hd
  have lt : t*d ≤ row K z X c q j := by
    have b := Nat.div_mul_le_self v d
    change ¬row K z X c q j ≤ v+(d-1) at h
    unfold t; rw [Nat.succ_mul]; omega
  have ub : t ≤ K/d := by
    have := row_le K z X c q j
    have := mx_bound K z X c
    exact (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have ex := sample_rows eq ub ht (!c)
  have hh := (transpose (Nat.mul_pos ht hd) (by omega : 0<j)).mp lt
  rw [←ex] at hh
  have w := (transpose (K:=K) (z:=z) (X:=X) (c:=c) (p:=p)
    (Nat.mul_pos ht hd) (by omega : 0<j)).mpr hh
  exact Nat.not_lt_of_ge w hit



def cost (K e : Nat) := 2*(K/(e/4+1))+13

theorem round_step (hX : Free z X K) (hk : 2≤K) (hx : Inc X) (hp : 0<X.length)
    {s : Nat} (ex : span K z X = K+s) :
    ∃ Z : Bag, Z.Sublist X ∧ X.length ≤ (K+1)^(cost K s) * Z.length ∧
      4 * span K z Z ≤ 4*K+3*s := by
  let d := s/4+1
  let recs := fun p => sample K z X p d (K/d)
  obtain ⟨v,hv⟩ := largeCode (L:=X) recs (fun p _ => listed_sample _ _ _ _ _ _) hp
  let T := X.filter (fun p => decide (recs p=v))
  have tx : T.Sublist X := List.filter_sublist
  have close : Close K z X T (d-1) := by
    intro p pu q qu c j pos
    have e1 : recs p=v := of_decide_eq_true (List.mem_filter.mp pu).2
    have e2 : recs q=v := of_decide_eq_true (List.mem_filter.mp qu).2
    exact sample_close (d:=d) (Nat.zero_lt_succ _) (e1.trans e2.symm) c j pos
  obtain ⟨Z,zt,tz,spanZ⟩ := reduce hX hk tx.subset
    (List.Pairwise.sublist tx hx) (zero_product hp hv) close
  refine ⟨Z,zt.trans tx,?_,?_⟩
  · have u := Nat.le_trans hv (Nat.mul_le_mul_left ((K+1)^(2*(K/d))) tz)
    rw [←Nat.mul_assoc,←Nat.pow_add] at u
    exact u
  · unfold d at spanZ
    omega

theorem count_paths (z : Paint) (K : Nat) (X : Bag)
    (hX : Free z X K) (hk : 0<K) (hx : Inc X) :
    X.length ≤ 2^(span K z X) := by
  -- Set aside the endpoints of the longest red paths.
  suffices stronger : ∀ N A B : Nat, A+B=N → ∀ Y : Bag,
      Free z Y K → Inc Y → mx K z Y true ≤ A → mx K z Y false ≤ B →
      Y.length ≤ 2^N from stronger _ _ _ rfl _ hX hx (Nat.le_refl _) (Nat.le_refl _)
  intro N
  induction N with
  | zero =>
    intro A B e Y fy oy ha _
    cases Y with
    | nil => exact Nat.zero_le _
    | cons p L =>
      cases L with
      | nil => exact Nat.le_refl _
      | cons q l =>
        have o : p<q := (List.pairwise_cons.mp oy).1 q (by simp)
        have w := fy.control hk (pair_ok (show p ∈ p::q::l by simp) (by simp) o z true)
        omega
  | succ N ih =>
    intro A B e Y fy oy ha hb
    by_cases single : Y.length ≤ 1
    · exact Nat.le_trans single (Nat.pow_pos (by decide : 0<2))
    have nz : 0<A ∧ 0<B := by
      cases Y with
      | nil => simp at single
      | cons p L =>
        cases L with
        | nil => simp at single
        | cons q l =>
          have o : p<q := (List.pairwise_cons.mp oy).1 q (by simp)
          have w (c) := fy.control hk (pair_ok (show p ∈ p::q::l by simp) (by simp) o z c)
          have := w true
          have := w false
          omega
    let pred : Nat → Bool := fun p => decide (A ≤ row K z Y true p 1)
    let L := Y.filter (fun p => !(pred p))
    let R := Y.filter pred
    have ly : L.Sublist Y := List.filter_sublist
    have ry : R.Sublist Y := List.filter_sublist
    have monotone (c : Bool) (T : Bag) (ty : T ⊆ Y) : mx K z T c ≤ mx K z Y c :=
      mx_le _ _ _ _ (fun _ _ d => fy.control hk (d.incl ty))
    have al : mx K z L true ≤ A-1 := by
      apply mx_le
      intro u n d
      by_cases p : n=0
      · omega
      let i := n-1
      have lt : i < n := by unfold i; omega
      have w := (d.bounds fy hk ly.subset lt).1
      have e' := ly.subset (d.mem i (by omega))
      have l' := ly.subset (d.mem (i+1) (by omega))
      have t := d.step i lt
      obtain ⟨_,_,b,_⟩ := fy.ending hk e' l' t false
      have j : rank K z Y true (u i) (u (i+1)) ≤ row K z Y true (u (i+1)) 1 :=
        before e' t b
      have g := (List.mem_filter.mp (d.mem (i+1) (by omega))).2
      simp only [pred,Bool.not_eq_true',decide_eq_false_iff_not] at g
      have q : i+1=n := by unfold i; omega
      omega
    have br : mx K z R false ≤ B-1 := by
      apply mx_le
      intro u n d
      by_cases p : n=0
      · omega
      have e' := ry.subset (d.mem 0 (by omega))
      have l' := ry.subset (d.mem 1 (by omega))
      have t := d.step 0 (by omega)
      change u 0 < u 1 at t
      have j : A ≤ row K z Y true (u 0) 1 :=
        of_decide_eq_true (List.mem_filter.mp (d.mem 0 (by omega))).2
      have x : 1 < rank K z Y false (u 0) (u 1) := by
        by_cases w : rank K z Y false (u 0) (u 1) ≤ 1
        · have := fy.after (c:=true) hk e' l' t w
          have := rank_le K z Y true (u 0) (u 1)
          omega
        · omega
      have b := (d.bounds fy hk ry.subset (show 0<n by omega)).2
      change rank K z Y false (u 0) (u 1) + (n-1) ≤ mx K z Y false + 0 at b
      omega
    have l := ih (A-1) B (by omega) L (fy.sub ly.subset) (List.Pairwise.sublist ly oy)
      al (Nat.le_trans (monotone _ _ ly.subset) hb)
    have r := ih A (B-1) (by omega) R (fy.sub ry.subset) (List.Pairwise.sublist ry oy)
      (Nat.le_trans (monotone _ _ ry.subset) ha) br
    have de : R.length+L.length=Y.length := pick _ _
    rw [Nat.pow_succ]
    omega


end
end Strong


namespace Strong
noncomputable section
variable {z : Paint} {u v : Seq} {c e : Bool} {X Y W T : Bag} {a b h i j k m K n p q r s : Nat}


def toll (K h e : Nat) := 63*K / (max (6*h) e)

theorem cost_est (eK : s ≤ K) : cost K s * s ≤ 21*K := by
  let d := s/4+1
  have a : s ≤ 4*d := by unfold d; omega
  have b := Nat.mul_le_mul_left (K/d) a
  rw [Nat.mul_comm 4 d,←Nat.mul_assoc] at b
  have c := Nat.div_mul_le_self K d
  change (2*(K/d)+13)*s ≤ _
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

theorem toll_drop {e : Nat} (hh : 0<h) (sh : 8*h<s) (sk : s ≤ K) (et : 4*e ≤ 3*s) :
    cost K s + toll K h s ≤ toll K h e := by
  unfold toll
  rw [show max (6*h) s = s by omega]
  let d := max (6*h) e
  have dp : 0<d := by unfold d; omega
  have de : d*4 ≤ s*3 := by unfold d; omega
  have total : (cost K s + 63*K/s)*s ≤ 84*K := by
    rw [Nat.add_mul]
    have := cost_est sk
    have := Nat.div_mul_le_self (63*K) s
    omega
  apply (Nat.le_div_iff_mul_le dp).mpr
  have le := Nat.mul_le_mul_left (cost K s + 63*K/s) de
  rw [←Nat.mul_assoc,←Nat.mul_assoc] at le
  change (cost K s + 63*K/s)*d ≤ 63*K
  omega

theorem iterate (z : Paint) (K h : Nat) (hk : 2 ≤ K) (hh : 0<h) (s : Nat)
    (X : Bag) (order : Inc X) (hX : Free z X K) (ex : span K z X - K = s) :
    X.length * (K+1)^(toll K h s) ≤ 2^(K+8*h) * (K+1)^(63*K/(6*h)) := by
  induction s using Nat.strongRecOn generalizing X with
  | ind s ih =>
    by_cases sh : s ≤ 8*h
    · have val := count_paths z K X hX (by omega) order
      apply Nat.mul_le_mul (Nat.le_trans val (Nat.pow_le_pow_right (by decide) (by omega)))
      refine Nat.pow_le_pow_right (by omega) ?_
      exact Nat.div_le_div_left (by omega : 6*h≤max (6*h) s) (by omega)
    by_cases hp : 0<X.length
    · have k : s ≤ K := by
        have := mx_bound K z X true
        have := mx_bound K z X false
        unfold span at ex; omega
      obtain ⟨Y,yx,sz,sp⟩ := round_step hX hk order hp
        (show span K z X = K+s by omega)
      let t := span K z Y - K
      have e : 4*t ≤ 3*s := by unfold t; omega
      have le := toll_drop hh (show 8*h < s by omega) k e
      have vac := ih t (by omega) Y (List.Pairwise.sublist yx order) (hX.sub yx.subset) rfl
      apply Nat.le_trans _ vac
      have q := Nat.mul_le_mul_right ((K+1)^(toll K h s)) sz
      rw [Nat.mul_comm _ Y.length,Nat.mul_assoc,←Nat.pow_add] at q
      exact Nat.le_trans q (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) le))
    · rw [show X.length = 0 by omega,Nat.zero_mul]
      exact Nat.zero_le _

theorem quantitative (z : Paint) (K h : Nat) (hk : 2 ≤ K) (hh : 0<h)
    (X : Bag) (order : Inc X) (hX : Free z X K) :
    X.length ≤ 2^(K+8*h) * (K+1)^(63*K/(6*h)) := by
  have w := iterate z K h hk hh _ X order hX rfl
  refine Nat.le_trans ?_ w
  have l : 1 ≤ (K+1)^(toll K h (span K z X - K)) := Nat.pow_pos (Nat.zero_lt_succ _)
  exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ l)

theorem upper (z : Paint) (K L h : Nat) (hk : 2 ≤ K) (hh : 0<h)
    (hl : K+1 ≤ 2^L) (hs : K*L ≤ h*h) (X : Bag) (order : Inc X) (hX : Free z X K) :
    X.length ≤ 2^(K+19*h) := by
  have v := quantitative z K h hk hh X order hX
  let t := 63*K/(6*h)
  have le : L * t ≤ 11*h := by
    have a := Nat.mul_le_mul_left L (Nat.div_mul_le_self (63*K) (6*h))
    change L * (t * (6*h)) ≤ L * (63*K) at a
    rw [←Nat.mul_assoc,Nat.mul_comm 6 h,←Nat.mul_assoc,Nat.mul_comm L (63*K),
      Nat.mul_assoc 63] at a
    apply Nat.le_of_mul_le_mul_right _ hh
    rw [Nat.mul_assoc 11]
    omega
  have x := Nat.mul_le_mul_left (2^(K+8*h)) (Nat.pow_le_pow_left hl t)
  rw [←Nat.pow_mul,←Nat.pow_add] at x
  exact Nat.le_trans (Nat.le_trans v x) (Nat.pow_le_pow_right (by decide) (by omega))

/-- No condition beyond a Boolean colour on triples. The polygon has exactly K+1
vertices, and the two colours share only the first and last vertices. -/
theorem forced (z : Paint) (K L h N : Nat) (hk : 2 ≤ K) (hh : 0<h)
    (hl : K+1 ≤ 2^L) (hs : K*L ≤ h*h) (hn : 2^(K+19*h) < N) :
    ∃ u v a b, Polygon z (List.range N) K u v a b := by
  apply Classical.byContradiction
  intro h0
  have free : Free z (List.range N) K := fun u v a b w => h0 ⟨u,v,a,b,w⟩
  have h1 := upper z K L h hk hh hl hs _ List.pairwise_lt_range free
  rw [List.length_range] at h1
  omega

#print axioms reduce
#print axioms quantitative
#print axioms forced


end
end Strong

