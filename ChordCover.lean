import LinearBound
/-!
# Endpoint transversals for the longest cups with a clear chord

See 最长杯的空弦与截集.md. Lean 4.24.0, Std and the companion LinearBound.lean.
Theorems are in PrefixETV.Terminal.Turn.Chord.
The input is a finite turn table, with k counting vertices and d the cap edge limit.
-/

namespace PrefixETV.Terminal.Turn.Chord

structure Board (z : Sign) (N k d : Nat) where
  wide : 2 ≤ d
  c : Paint
  u : Paint
  t : Nat → Row
  gc : Bound N d c
  bc : Between N c
  bu : Between N u
  grow : Growth z N u
  good : ∀ x, x<N → Good d k (t x)
  step : ∀ ⦃x y⦄, x<y → y<N → t x (c x y) ≤ u x y ∧ u x y < t y (c x y)

variable {z : Sign} {N k d x y r f h : Nat}
variable (P : Board z N k d)

def Higher (x r : Nat) := r<N ∧ P.t r 1 = 1 ∧
  (∀ j, 1≤j → j<d → P.t r j = P.t x j) ∧ P.t x d < P.t r d

def Lower (y f : Nat) := f<N ∧ P.t f d = k ∧
  (∀ j, 1<j → j≤d → P.t f j = P.t y j) ∧ P.t f 1 < P.t y 1

theorem mono {i j : Nat} (xn : x<N) (pi : 1≤i) (ij : i≤j) (jd : j≤d) :
    P.t x i ≤ P.t x j := (P.good x xn).2 i j pi ij jd

theorem head (xn : x<N) (a : Higher P x r) : x<r ∧ P.c x r=d := by
  obtain ⟨rn,_,same,up⟩ := a
  have xr : x<r := by
    rcases Nat.lt_trichotomy x r with t|t|t
    · exact t
    · subst r;omega
    have ⟨i,j⟩ := P.gc t xn
    have ⟨m,n⟩ := P.step t xn
    by_cases w : P.c r x=d
    · rw [w] at m n;omega
    have := same _ i (by omega)
    omega
  have ⟨i,j⟩ := P.gc xr rn
  have ⟨m,n⟩ := P.step xr rn
  refine ⟨xr,?_⟩
  by_cases w : P.c x r=d
  · exact w
  have := same _ i (by omega)
  omega

theorem foot (yn : y<N) (a : Lower P y f) : f<y ∧ P.c f y=1 := by
  obtain ⟨fn,_,same,up⟩ := a
  have fy : f<y := by
    rcases Nat.lt_trichotomy f y with t|t|t
    · exact t
    · subst f;omega
    have ⟨i,j⟩ := P.gc t fn
    have ⟨m,n⟩ := P.step t fn
    by_cases w : P.c y f=1
    · rw [w] at m n;omega
    have := same _ (by omega) j
    omega
  have ⟨i,j⟩ := P.gc fy yn
  have ⟨m,n⟩ := P.step fy yn
  refine ⟨fy,?_⟩
  by_cases w : P.c f y=1
  · exact w
  have := same _ (by omega) j
  omega

theorem step_left (xy : x<y) (yn : y<N) (ey : P.t y d=k)
    (a : Higher P x r) (clear : ∀ v, x<v → v<y → z x v y=true)
    (lo : P.c x y<d) :
    r<y ∧ P.t x d+2 ≤ P.t y (P.c x y) := by
  have ⟨xr,col⟩ := head P (by omega) a
  have rn := a.1
  have ry : r<y := by
    rcases Nat.lt_trichotomy r y with w|w|w
    · exact w
    · subst r;omega
    have b := P.bc xy w rn
    have ⟨p,q⟩ := P.gc w rn
    have m := (P.step w rn)
    have v := (P.good r rn).1 _ p q
    have ne : P.c y r≠d := by intro e;rw [e] at m v;omega
    omega
  have b := P.bc xr ry yn
  have g := P.grow xr ry yn (clear _ xr ry)
  have ⟨p,q⟩ := P.gc ry yn
  have le : P.c r y ≤ P.c x y := by omega
  have m := mono P yn p le (by omega)
  have v := P.step xr rn
  rw [col] at v
  have w := P.step ry yn
  omega

theorem step_right (xy : x<y) (yn : y<N) (sx : P.t x 1=1)
    (a : Lower P y f) (clear : ∀ v, x<v → v<y → z x v y=true)
    (hi : 1<P.c x y) :
    x<f ∧ P.t x (P.c x y)+2 ≤ P.t y 1 := by
  have ⟨fy,col⟩ := foot P yn a
  have fn := a.1
  have xf : x<f := by
    rcases Nat.lt_trichotomy x f with w|w|w
    · exact w
    · subst f;omega
    have b := P.bc w xy yn
    have ⟨p,q⟩ := P.gc w (by omega)
    have m := P.step w (by omega)
    have v := (P.good f fn).1 _ p q
    have ne : P.c f x≠1 := by intro e;rw [e] at m v;omega
    omega
  have b := P.bc xf fy yn
  have g := P.grow xf fy yn (clear _ xf fy)
  have ⟨p,q⟩ := P.gc xf fn
  have le : P.c x y ≤ P.c x f := by omega
  have m := mono P (x:=x) (by omega) (by omega) le q
  have v := P.step fy yn
  rw [col] at v
  have w := P.step xf fn
  omega

end PrefixETV.Terminal.Turn.Chord

namespace PrefixETV.Terminal.Turn.Chord
variable {z : Sign} {N k d x y r f h : Nat} (P : Board z N k d)

theorem inside (xy : x<y) (yn : y<N) (a : Higher P x r) (b : Lower P y f)
    (lo : P.c x y<d) (hi : 1<P.c x y)
    (m : P.t x d+2 ≤ P.t y (P.c x y)) (n : P.t x (P.c x y)+2 ≤ P.t y 1) :
    r<f := by
  have rn := a.1
  have fn := b.1
  have xn : x<N := by omega
  have l (j : Nat) (p : 1≤j) (q : j<P.c x y) : P.t r j ≤ P.t f j := by
    have u := a.2.2.1 j p (by omega)
    have v := mono P xn p (by omega : j ≤ P.c x y) (by omega)
    by_cases w : j=1
    · subst j
      have S := a.2.1
      have T := (P.good f fn).1 1 (by omega) (by omega)
      omega
    have z1 := b.2.2.1 j (by omega) (by omega)
    have z2 := mono P yn (by omega : 1≤1) p (by omega)
    omega
  have u (j : Nat) (p : P.c x y ≤ j) (q : j≤d) : P.t r j ≤ P.t f j := by
    have v := b.2.2.1 j (by omega) q
    have w := mono P yn (by omega) p q
    by_cases w : j=d
    · subst j
      have S := b.2.1
      have T := (P.good r rn).1 d (by omega) (by omega)
      omega
    have z1 := a.2.2.1 j (by omega) (by omega)
    have z2 := mono P xn (by omega : 1≤j) q (by omega)
    omega
  rcases Nat.lt_trichotomy r f with t|t|t
  · exact t
  · subst f
    have p := a.2.2.1 (P.c x y) (by omega) lo
    have q := b.2.2.1 (P.c x y) hi (by omega)
    have v := mono P yn (by omega : 1≤1) (by omega : 1≤P.c x y) (by omega)
    omega
  have ⟨p,q⟩ := P.gc t rn
  have v := P.step t rn
  by_cases e : P.c f r < P.c x y
  · have := l _ p e;omega
  have := u _ (by omega) q
  omega

theorem bridge (four : Four z N) (xr : x<r) (rf : r<f) (fy : f<y) (yn : y<N)
    (clear : ∀ v, x<v → v<y → z x v y=true) :
    P.u x r < P.u f y := by
  have ry := Nat.lt_trans rf fy
  have xf := Nat.lt_trans xr rf
  have m := clear r xr ry
  have n := clear f xf fy
  rcases four xr rf fy yn with p|p
  · have a := P.grow rf fy yn (p.2.2 n)
    have b := P.bu rf fy yn
    have c := P.grow xr ry yn m
    omega
  · have a := P.grow xr rf (by omega) (p.2.2 m)
    have b := P.bu xr rf (by omega)
    have c := P.grow xf fy yn n
    omega

theorem gap (four : Four z N) (xy : x<y) (yn : y<N)
    (sx : P.t x 1=1) (ey : P.t y d=k)
    (a : Higher P x r) (b : Lower P y f)
    (clear : ∀ v, x<v → v<y → z x v y=true) :
    P.t x d+2 ≤ P.t y 1 := by
  have ⟨pc,qc⟩ := P.gc xy yn
  have wide := P.wide
  by_cases lo : P.c x y<d
  · have ⟨ry,m⟩ := step_left P xy yn ey a clear lo
    by_cases hi : 1<P.c x y
    · have ⟨xf,n⟩ := step_right P xy yn sx b clear hi
      have rf := inside P xy yn a b lo hi m n
      have ⟨xr,cr⟩ := head P (by omega) a
      have ⟨fy,cf⟩ := foot P yn b
      have t := bridge P four xr rf fy yn clear
      have v := P.step xr a.1
      have w := P.step fy yn
      rw [cr] at v
      rw [cf] at w
      omega
    rw [show P.c x y=1 by omega] at m
    exact m
  have ⟨_,n⟩ := step_right P xy yn sx b clear (by omega)
  rw [show P.c x y=d by omega] at n
  exact n

#print axioms gap
end PrefixETV.Terminal.Turn.Chord

namespace PrefixETV.Terminal.Turn.Chord
open Classical
noncomputable section
variable {z : Sign} {N k d x y h p q : Nat}
variable (P : Board z N k d)

def pick (N : Nat) (R : Nat → Prop) := (List.range N).filter (fun x=>decide (R x))

theorem picked {R : Nat → Prop} : x∈pick N R ↔ x<N ∧ R x := by
  simp [pick]

theorem size (R : Nat → Prop) (W : Nat → Row) (m n : Nat)
    (ok : ∀ x, x<N → R x → Good m n (W x))
    (nd : ∀ x y, x<y → y<N → R x → R y → Diff m (W x) (W y)) :
    (pick N R).length ≤ box m n := by
  have b : ∀ v, v∈(pick N R).map W → Good m n v := by
    intro v u
    obtain ⟨x,xv,rfl⟩ := List.mem_map.mp u
    exact ok x (picked.mp xv).1 (picked.mp xv).2
  have e : ((pick N R).map W).Pairwise (Diff m) := by
    apply List.pairwise_map.mpr
    have a : (pick N R).Pairwise (· < ·) := List.pairwise_lt_range.filter _
    apply a.imp_of_mem
    intro x y hx hy xy
    exact nd x y xy (picked.mp hy).1 (picked.mp hx).2 (picked.mp hy).2
  simpa only [List.length_map] using count_grid m n _ b e

def noRight (x : Nat) := P.t x 1=1 ∧ ¬ ∃ r, Higher P x r
def noLeft (x : Nat) := P.t x d=k ∧ ¬ ∃ f, Lower P x f
def small (p x : Nat) := P.t x 1=1 ∧ P.t x d≤p
def large (q x : Nat) := P.t x d=k ∧ q<P.t x 1
def middle (x : Nat) : Row := fun j => P.t x (j+1)

theorem midgood (xn : x<N) : Good (d-2) k (middle P x) := by
  exact ⟨fun i a b => (P.good x xn).1 (i+1) (by omega) (by omega),
    fun i j a b c => (P.good x xn).2 (i+1) (j+1) (by omega) (by omega) (by omega)⟩

theorem noright_size :
    (pick N (noRight P)).length ≤ box (d-2) k := by
  apply size (W:=middle P) _ _ _ (fun _ xn _ => midgood P xn)
  intro x y xy yn a b
  have ⟨i,j⟩ := P.gc xy yn
  have ⟨v,w⟩ := P.step xy yn
  have sx := a.1
  have sy := b.1
  have lo : 1<P.c x y := by
    by_cases h : P.c x y=1
    · rw [h] at v w;omega
    omega
  by_cases e : P.c x y=d
  · rw [e] at v w
    by_cases t : Diff (d-2) (middle P x) (middle P y)
    · exact t
    exfalso
    apply a.2
    refine ⟨y,yn,sy,?_,by omega⟩
    intro u l r
    by_cases m : u=1
    · subst u;omega
    apply Classical.byContradiction
    intro ne
    apply t
    refine ⟨u-1,by omega,by omega,?_⟩
    unfold middle
    rw [show u-1+1=u by omega]
    exact Ne.symm ne
  refine ⟨P.c x y-1,by omega,by omega,?_⟩
  unfold middle
  rw [show P.c x y-1+1=P.c x y by omega]
  omega

theorem noleft_size :
    (pick N (noLeft P)).length ≤ box (d-2) k := by
  apply size (W:=middle P) _ _ _ (fun _ xn _ => midgood P xn)
  intro x y xy yn a b
  have ⟨i,j⟩ := P.gc xy yn
  have ⟨v,w⟩ := P.step xy yn
  have ex := a.1
  have ey := b.1
  have hi : P.c x y<d := by
    by_cases h : P.c x y=d
    · rw [h] at v w;omega
    omega
  by_cases e : P.c x y=1
  · rw [e] at v w
    by_cases t : Diff (d-2) (middle P x) (middle P y)
    · exact t
    exfalso
    apply b.2
    refine ⟨x,by omega,ex,?_,by omega⟩
    intro u l r
    by_cases m : u=d
    · subst u;omega
    apply Classical.byContradiction
    intro ne
    apply t
    refine ⟨u-1,by omega,by omega,?_⟩
    unfold middle
    rw [show u-1+1=u by omega]
    exact ne
  refine ⟨P.c x y-1,by omega,by omega,?_⟩
  unfold middle
  rw [show P.c x y-1+1=P.c x y by omega]
  omega

end
end PrefixETV.Terminal.Turn.Chord

namespace PrefixETV.Terminal.Turn.Chord
open Classical
noncomputable section
variable {z : Sign} {N k d x y h p q : Nat}
variable (P : Board z N k d)

theorem small_size (p : Nat) :
    (pick N (small P p)).length ≤ box (d-1) p := by
  apply size _ (middle P)
  · intro x xn a
    refine ⟨?_,fun i j u v w=> (P.good x xn).2 (i+1) (j+1) (by omega) (by omega) (by omega)⟩
    intro i u v
    have l := (P.good x xn).1 (i+1) (by omega) (by omega)
    have h := mono P xn (by omega : 1≤i+1) (by omega : i+1≤d) (by omega)
    have := a.2
    unfold middle;omega
  intro x y xy yn a b
  have ⟨i,j⟩ := P.gc xy yn
  have ⟨v,w⟩ := P.step xy yn
  have sx := a.1
  have sy := b.1
  have lo : 1<P.c x y := by
    by_cases h : P.c x y=1
    · rw [h] at v w;omega
    omega
  refine ⟨P.c x y-1,by omega,by omega,?_⟩
  unfold middle
  rw [show P.c x y-1+1=P.c x y by omega]
  omega

theorem large_size (q : Nat) :
    (pick N (large P q)).length ≤ box (d-1) (k-q) := by
  apply size _ (fun x i=>P.t x i-q)
  · intro x xn a
    constructor
    · intro i u v
      have l := (P.good x xn).1 i u (by omega)
      have h := mono P xn (by omega : 1≤1) u (by omega)
      change 1≤P.t x i-q ∧ P.t x i-q≤k-q
      have := a.2
      omega
    intro i j u v w
    change P.t x i-q≤P.t x j-q
    have := mono P xn u v (by omega)
    omega
  intro x y xy yn a b
  have ⟨i,j⟩ := P.gc xy yn
  have ⟨v,w⟩ := P.step xy yn
  have ex := a.1
  have ey := b.1
  have hi : P.c x y<d := by
    by_cases h : P.c x y=d
    · rw [h] at v w;omega
    omega
  have := mono P yn (by omega) i j
  have := b.2
  refine ⟨P.c x y,i,by omega,?_⟩
  change P.t x (P.c x y)-q≠P.t y (P.c x y)-q
  omega

def bill (k d p : Nat) :=
  box (d-1) p + box (d-1) (k-(p+2)) + 2*box (d-2) k

def cover (p : Nat) :=
  pick N (noRight P) ++ pick N (noLeft P) ++ pick N (small P p) ++ pick N (large P (p+2))

theorem cost (p : Nat) : (cover P p).length ≤ bill k d p := by
  have := small_size P p
  have := large_size P (p+2)
  have := noright_size P
  have := noleft_size P
  simp only [cover,bill,List.length_append]
  omega

theorem covered (p : Nat) (four : Four z N) (xy : x<y) (yn : y<N)
    (sx : P.t x 1=1) (ey : P.t y d=k)
    (clear : ∀ v, x<v → v<y → z x v y=true) :
    x∈cover P p ∨ y∈cover P p := by
  have xn : x<N := by omega
  simp only [cover,List.mem_append,picked]
  by_cases w : ∃ r, Higher P x r
  · by_cases u : ∃ f, Lower P y f
    · obtain ⟨r,hr⟩ := w
      obtain ⟨f,hf⟩ := u
      have b := gap P four xy yn sx ey hr hf clear
      by_cases t : P.t x d ≤ p
      · exact Or.inl (Or.inl (Or.inr ⟨xn,sx,t⟩))
      exact Or.inr (Or.inr ⟨yn,ey,by omega⟩)
    exact Or.inr (Or.inl (Or.inl (Or.inr ⟨yn,ey,u⟩)))
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨xn,sx,w⟩)))

#print axioms covered
#print axioms cost
end
end PrefixETV.Terminal.Turn.Chord

namespace PrefixETV.Terminal.Turn.Chord
noncomputable section
variable {z : Sign} {N k d x y h p q a b c e : Nat}

def make (four : Four z N) (sk : 3≤k) (sd : 2≤d)
    (cup : Short z 0 N (k-1)) (cap : Short (flip z) 0 N d) : Board z N k d :=
  let f := rank (flip z) d
  let g := rank z (k-1)
  have hf : Bound N d f := range_rank (by omega)
  have hg : Bound N (k-1) g := range_rank (by omega)
  have up := growth_rank four (by omega) cup
  have dn := growth_rank (four_flip four) (by omega) cap
  { wide := sd
    c := rev d f, u := g, t := label (rev d f) g k
    gc := rev_bounds hf
    bc := rev_between (between_rank (four_flip four) (by omega))
    bu := between_rank four (by omega)
    grow := up
    good := fun p _ => label_good _ _ (by omega) p
    step := fun ⦃_ _⦄ ab bn => label_step hg up hf dn ab bn }

theorem ends (four : Four z N) (sk : 3≤k) (sd : 2≤d)
    (cup : Short z 0 N (k-1)) (cap : Short (flip z) 0 N d)
    (w : Walk z a b c e (k-1)) (en : e<N) :
    (make four sk sd cup cap).t a 1=1 ∧ (make four sk sd cup cap).t e d=k := by
  let f := rank (flip z) d
  let g := rank z (k-1)
  have hf : Bound N d f := range_rank (by omega)
  have hg : Bound N (k-1) g := range_rank (by omega)
  have dn := growth_rank (four_flip four) (by omega) cap
  have ⟨ab,be,ce,_,_⟩ := w.order
  have bn : b<N := by omega
  change label (rev d f) g k a 1 = 1 ∧ label (rev d f) g k e d = k
  unfold label
  constructor
  · by_cases t : 0<mx (fun r=>∃ x,x<a ∧ rev d f x a≤1 ∧ r=g x a) (k-1)
    · obtain ⟨x,xa,j,_⟩ := mx_get t
      have h : 1≤rev d f a b := (rev_bounds hf ab bn).1
      have := cup (w.front xa (step_rev hf dn xa ab bn (Nat.le_trans j h))) (by omega) en
      omega
    omega
  · let R := fun r=>∃ x,x<e ∧ rev d f x e≤d ∧ r=g x e
    have m : g c e ≤ mx R (k-1) :=
      le_mx (hg ce en).2 ⟨c,ce,(rev_bounds hf ce en).2,rfl⟩
    have u : k-1 ≤ g c e := lower_rank w (Nat.le_refl _)
    have v := mx_le R (k-1)
    change mx R (k-1)+1=k
    omega

def Hits (N k : Nat) (z : Sign) (A : List Nat) :=
  ∀ ⦃a b c e⦄, Walk z a b c e (k-1) → e<N → a∈A ∨ e∈A

theorem transversal (four : Four z N) (sk : 3≤k) (sd : 2≤d)
    (cup : Short z 0 N (k-1)) (cap : Short (flip z) 0 N d)
    (sep : Separate z N (k-1) 2) (p : Nat) :
    ∃ A : List Nat, A.length ≤ bill k d p ∧ Hits N k z A := by
  let P := make four sk sd cup cap
  refine ⟨cover P p,cost P p,?_⟩
  intro a b c e w en
  obtain ⟨sa,ee⟩ := ends four sk sd cup cap w en
  have ⟨ab,be,_,_,_⟩ := w.order
  apply covered P p four (by omega : a<e) en sa ee
  intro v av ve
  cases q : z a v e with
  | true => rfl
  | false => exact False.elim (sep w (.more (.one av) ve (by simp [flip,q])) en)

#print axioms transversal
end
end PrefixETV.Terminal.Turn.Chord

namespace PrefixETV.Terminal.Turn.Chord

theorem remove_set (A V : List Nat) (nd : V.Nodup) :
    ∃ X : List Nat, X.Sublist V ∧ V.length ≤ X.length + A.length ∧ ∀ x∈X,x∉A := by
  induction A generalizing V with
  | nil => exact ⟨V,List.Sublist.refl _,by simp,by simp⟩
  | cons a A ih =>
    obtain ⟨X,s,b,w⟩ := ih (V.erase a) (nd.sublist List.erase_sublist)
    refine ⟨X,s.trans List.erase_sublist,?_,?_⟩
    · simp only [List.length_cons]
      by_cases h : a∈V
      · rw [List.length_erase_of_mem h] at b;omega
      rw [List.erase_of_not_mem h] at b;omega
    intro x u v
    have := (nd.mem_erase_iff.mp (s.subset u)).1
    exact (List.mem_cons.mp v).elim this (w x u)

def pack (X : List Nat) (i : Nat) := if h : i<X.length then X[i] else 0
def pull (z : Sign) (s : Nat → Nat) : Sign := fun a b c => z (s a) (s b) (s c)
def Strict (s : Nat → Nat) (M N : Nat) :=
  (∀ i, i<M → s i<N) ∧ (∀ i j, i<j → j<M → s i<s j)

variable {z : Sign} {N k M a b c e d r : Nat}
variable {s : Nat → Nat}

theorem subindex {X : List Nat} (sub : X.Sublist (List.range N)) :
    Strict (pack X) X.length N := by
  constructor
  · intro i h
    rw [pack,dif_pos h]
    exact List.mem_range.mp (sub.subset (List.getElem_mem h))
  intro i j ij jn
  have inx : i<X.length := by omega
  rw [pack,dif_pos inx,pack,dif_pos jn]
  exact List.pairwise_iff_getElem.mp (List.pairwise_lt_range.sublist sub) _ _ inx jn ij

theorem lifted (g : Strict s M N) (w : Walk (pull z s) a b c e r) (hn : e<M) :
    Walk z (s a) (s b) (s c) (s e) r := by
  induction w with
  | one i => exact .one (g.2 _ _ i hn)
  | more _ j t ih => exact .more (ih (by omega)) (g.2 _ _ j hn) t

theorem restrict_four (g : Strict s M N) (four : Four z N) : Four (pull z s) M := by
  intro a b c d i j l t
  exact four (g.2 _ _ i (by omega)) (g.2 _ _ j (by omega)) (g.2 _ _ l t) (g.1 _ t)

theorem restrict_short (g : Strict s M N) (h : Short z 0 N d) : Short (pull z s) 0 M d := by
  intro a b c e r w _ hn
  exact h (lifted g w hn) (by omega) (g.1 _ hn)

theorem restrict_sep (g : Strict s M N) (h : Separate z N r d) :
    Separate (pull z s) M r d := by
  intro a b c e f l w t hn
  exact h (lifted g w hn) (lifted (z:=flip z) g t hn) (g.1 _ hn)

theorem smaller {A X : List Nat} (sk : 3≤k) (cup : Short z 0 N (k-1))
    (hit : Hits N k z A) (sub : X.Sublist (List.range N)) (w : ∀ x∈X,x∉A) :
    Short (pull z (pack X)) 0 X.length (k-2) := by
  have g := subindex sub
  intro a b c e r t _ hn
  have u := lifted g t hn
  have top := cup u (by omega) (g.1 _ hn)
  by_cases le : r≤k-2
  · exact le
  have eq : r=k-1 := by omega
  rw [eq] at u
  have ⟨ab,be,_,_,_⟩ := t.order
  have safe (i : Nat) (h : i<X.length) : pack X i ∉ A := by
    rw [pack,dif_pos h]
    exact w _ (List.getElem_mem h)
  exact False.elim ((hit u (g.1 _ hn)).elim (safe _ (by omega)) (safe _ hn))

theorem five_cap (four : Four z N) (sk : 4≤k)
    (cup : Short z 0 N (k-1)) (cap : Short (flip z) 0 N 3)
    (ch : Separate z N (k-1) 2) (ap : Separate z N (k-2) 3) (p : Nat) :
    3*N ≤ 3*choose k 3 + choose k 2 + 8*(k-1) - 6 + 3*bill k 3 p := by
  obtain ⟨A,n,h⟩ := transversal four (by omega) (by decide) cup cap ch p
  obtain ⟨X,s,b,w⟩ := remove_set A (List.range N) List.nodup_range
  have g := subindex s
  have t := smaller (by omega) cup h s w
  have u := restrict_sep g ap
  rw [show k-2=k-1-1 by omega] at t u
  have y := four_linear (m:=k-1) (restrict_four g four) (by omega) t (restrict_short g cap) u
  rw [show k-1+1=k by omega] at y
  rw [List.length_range] at b
  omega

#print axioms five_cap
end PrefixETV.Terminal.Turn.Chord

namespace PrefixETV.Terminal.Turn.Chord

theorem b3 (k r s : Nat) (sk : 4≤k) (h : r+s+2=k) :
    bill k 3 r = choose (r+1) 2 + choose (s+1) 2 + 2*k := by
  unfold bill
  have hr : k-(r+2)=s := by omega
  simp only [hr]
  change box 2 r+box 2 s+2*box 1 k=_
  rw [box_val _ _ (by omega),box_val _ _ (by omega),box_val _ _ (by omega)]
  rw [show 2+r-1=r+1 by omega,show 2+s-1=s+1 by omega,show 1+k-1=k by omega,Slice.choose_one]

theorem tally (k : Nat) (sk : 4≤k) :
    bill k 3 ((k-2)/2) = (k-1)*(k-1)/4+2*k := by
  let r := (k-2)/2
  change bill k 3 r=_
  have two := Slice.choose_two (r+1)
  have three := Slice.choose_two (r+1+1)
  simp only [Nat.add_sub_cancel,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at two three
  have opts : r+r+2=k ∨ r+(r+1)+2=k := by unfold r;omega
  rcases opts with a|a
  · rw [b3 _ _ _ sk a,show k-1=r+r+1 by omega]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  · rw [b3 _ _ _ sk a,show k-1=r+r+2 by omega]
    simp only [Nat.add_mul,Nat.mul_add,Nat.two_mul,Nat.mul_two]
    omega

theorem three_layers {z : Sign} {N k : Nat}
    (four : Four z N) (sk : 4≤k)
    (cup : Short z 0 N (k-1)) (cap : Short (flip z) 0 N 3)
    (ch : Separate z N (k-1) 2) (ap : Separate z N (k-2) 3) :
    3*N ≤ 3*choose k 3 + choose k 2 + 8*k - 14 +
      3*((k-1)*(k-1)/4+2*k) := by
  have t := five_cap four sk cup cap ch ap ((k-2)/2)
  rw [tally _ sk] at t
  omega

#print axioms three_layers
end PrefixETV.Terminal.Turn.Chord

