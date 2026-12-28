import Shifted
import ChordCover
/-!
# Overlapping slices in a three-coordinate cup and cap labelling

Lean 4.24.0. Compile LinearBound, then Shifted and ChordCover first.
The hypotheses of double_slice use edge counts for cups and caps.
The proof handles abstract ordered signs satisfying the four-point condition.
The conversion from general position in the plane is separate.
-/

namespace PrefixETV.Terminal.Turn.Chord.DoubleSlice
noncomputable section
open Classical
variable {z : Sign} {N k x y w a b c d e r i j u v l h n : Nat}
variable {P : Board z N k 3}

structure Law (P : Board z N k 3) : Prop where
  size : 4 ≤ k
  four : Four z N
  rise : ∀ ⦃x y w⦄, x<y → y<w → w<N → P.c x y ≤ P.c y w → z x y w=true
  far : Separate z N (k-1) 2
  near : Separate z N (k-2) 3
  ends : ∀ ⦃x b c y⦄, Walk z x b c y (k-1) → y<N → P.t x 1=1 ∧ P.t y 3=k

theorem law_make (four : Four z N) (sk : 4≤k)
    (cup : Short z 0 N (k-1)) (cap : Short (flip z) 0 N 3)
    (ch : Separate z N (k-1) 2) (ap : Separate z N (k-2) 3) :
    Law (make four (by omega : 3≤k) (by decide : 2≤3) cup cap) := by
  refine ⟨sk,four,?_,ch,ap,fun _ _ _ _ w yn => ends four (by omega) (by decide) cup cap w yn⟩
  intro x y w xy yw wn le
  exact step_rev (range_rank (by decide : 1≤3)) (growth_rank (four_flip four) (by decide) cap)
    xy yw wn le

theorem label_order (P : Board z N k 3) (xn : x<N) :
    1≤P.t x 1 ∧ P.t x 1≤P.t x 2 ∧ P.t x 2≤P.t x 3 ∧ P.t x 3≤k :=
  ⟨((P.good x xn).1 1 (by decide) (by decide)).1,
    mono P xn (by decide) (by decide) (by decide),
    mono P xn (by decide) (by decide) (by decide),
    ((P.good x xn).1 3 (by decide) (by decide)).2⟩

theorem split (P : Board z N k 3) (xy : x<y) (yn : y<N) :
    (P.c x y=1 ∧ P.t x 1≤P.u x y ∧ P.u x y<P.t y 1) ∨
    (P.c x y=2 ∧ P.t x 2≤P.u x y ∧ P.u x y<P.t y 2) ∨
    (P.c x y=3 ∧ P.t x 3≤P.u x y ∧ P.u x y<P.t y 3) := by
  have s := P.step xy yn
  have f := P.gc xy yn
  have q : P.c x y=1 ∨ P.c x y=2 ∨ P.c x y=3 := by omega
  rcases q with t|t|t <;> rw [t] at s <;> omega

theorem sorted (P : Board z N k 3) (xn : x<N)
    (f : P.t x 1≤P.t y 1) (g : P.t x 2≤P.t y 2) (h : P.t x 3≤P.t y 3) :
    x≤y := by
  apply Nat.le_of_not_gt
  intro yx
  have := split P yx xn
  omega

theorem labels (P : Board z N k 3) (xn : x<N) (yn : y<N)
    (f : P.t x 1=P.t y 1) (g : P.t x 2=P.t y 2) (h : P.t x 3=P.t y 3) :
    x=y :=
  Nat.le_antisymm (sorted P xn (by omega) (by omega) (by omega))
    (sorted P yn (by omega) (by omega) (by omega))

def Cup (z : Sign) (x y n : Nat) := ∃ b c, Walk z x b c y (n-1)
def Reach (P : Board z N k 3) (T : Nat → Prop) (y i n : Nat) :=
  n=1 ∧ T y ∨ ∃ x b c, T x ∧ Walk z x b c y (n-1) ∧ P.c c y ≤ i

theorem raise {T : Nat → Prop} (w : Reach P T x i n) (ij : i≤j) : Reach P T x j n := by
  rcases w with a|⟨v,p,q,e,t,le⟩
  · exact Or.inl a
  exact Or.inr ⟨v,p,q,e,t,by omega⟩

theorem extend (D : Law P) {T : Nat → Prop} (w : Reach P T x i n) (xy : x<y) (yn : y<N)
    (u : i≤P.c x y) (v : P.c x y≤j) : Reach P T y j (n+1) := by
  right
  rcases w with ⟨rfl,t⟩|⟨s,p,q,e,t,le⟩
  · exact ⟨x,y,x,t,.one xy,v⟩
  have l := t.order
  have g := t.more xy (D.rise l.2.2.1 xy yn (by omega))
  exact ⟨s,p,x,e,by rwa [show n+1-1=n-1+1 by omega],v⟩

theorem covered {T : Nat → Prop} (w : Reach P T y i k) (hk : 4≤k) :
    ∃ x, T x ∧ Cup z x y k := by
  rcases w with a|⟨s,p,q,e,t,_⟩
  · omega
  exact ⟨s,e,p,q,t⟩

theorem noFour (D : Law P) (path : Cup z x w (k-1)) (xy : x<y) (yv : y<v) (vw : v<w)
    (wn : w<N) (f : P.u y v ≤ P.u x y) (g : P.u v w ≤ P.u y v) : False := by
  obtain ⟨a,b,walk⟩ := path
  have one : flip z x y v=true := by
    cases e : z x y v with
    | false => simp [flip,e]
    | true => have := P.grow xy yv (by omega) e;omega
  have two : flip z y v w=true := by
    cases e : z y v w with
    | false => simp [flip,e]
    | true => have := P.grow yv vw wn e;omega
  rw [show k-1-1=k-2 by omega] at walk
  exact D.near walk (((Walk.one xy).more yv one).more vw two) wn

end
end PrefixETV.Terminal.Turn.Chord.DoubleSlice

namespace PrefixETV.Terminal.Turn.Chord.DoubleSlice
noncomputable section
open Classical
variable {z : Sign} {N k x y w a b c d e r i j u v l h n : Nat}
variable {P : Board z N k 3}

def Forward (P : Board z N k 3) (x : Nat) :=
  ∃ r s, r<N ∧ s<N ∧ P.t r 1=P.t x 1 ∧ P.t r 2=P.t x 2 ∧
    P.t x 3<P.t r 3 ∧ P.t r 3<k ∧ P.t s 1=P.t x 1 ∧ P.t s 3=P.t r 3 ∧
    P.t x 2<P.t s 2 ∧ P.t s 2+2≤P.t x 3

def Backward (P : Board z N k 3) (y : Nat) :=
  ∃ f g, f<N ∧ g<N ∧ P.t f 3=P.t y 3 ∧ P.t f 2=P.t y 2 ∧
    P.t f 1<P.t y 1 ∧ 1<P.t f 1 ∧ P.t g 3=P.t y 3 ∧ P.t g 1=P.t f 1 ∧
    P.t g 2<P.t y 2 ∧ P.t y 1+2≤P.t g 2

def Keep (P : Board z N k 3) (x : Nat) :=
  x<N ∧ (P.t x 1≤2 → Forward P x) ∧ (k≤P.t x 3+1 → Backward P x)

theorem wide (D : Law P) (sx : Keep P x) (ey : Keep P y) (path : Cup z x y k) :
    P.t x 3+2≤P.t y 1 := by
  obtain ⟨a,b,W⟩ := path
  have ⟨fst,lst⟩ := D.ends W ey.1
  obtain ⟨r,_,rn,_,f,g,h,_⟩ := sx.2.1 (by omega)
  obtain ⟨t,_,tn,_,m,n,p,_⟩ := ey.2.2 (by omega)
  have a : Higher P x r := by
    refine ⟨rn,by omega,?_,h⟩
    intro i ii ij
    have a : i=1 ∨ i=2 := by omega
    rcases a with rfl|rfl <;> omega
  have b : Lower P y t := by
    refine ⟨tn,by omega,?_,p⟩
    intro i ii ij
    have a : i=2 ∨ i=3 := by omega
    rcases a with rfl|rfl <;> omega
  have o := W.order
  apply gap P D.four (by omega) ey.1 fst lst a b
  intro v xv vy
  cases j : z x v y with
  | true => rfl
  | false => exact False.elim (D.far W (.more (.one xv) vy (by simp [flip,j])) ey.1)

theorem leftPair (P : Board z N k 3) {s : Nat}
    (xn : x<N) (rn : r<N) (sn : s<N)
    (f : P.t r 1=P.t x 1) (g : P.t r 2=P.t x 2) (h : P.t x 3<P.t r 3)
    (i : P.t s 1=P.t x 1) (j : P.t s 3=P.t r 3) (t : P.t x 2<P.t s 2) :
    x<r ∧ r<s ∧ P.c x r=3 ∧ P.c r s=2 ∧ P.t x 3≤P.u x r ∧
      P.t x 2≤P.u r s ∧ P.u r s<P.t s 2 := by
  have xr := sorted P (y:=r) xn (by omega) (by omega) (by omega)
  have rs := sorted P (y:=s) rn (by omega) (by omega) (by omega)
  have vx : x≠r := by intro e;subst x;omega
  have vr : r≠s := by intro e;subst s;omega
  have a := split P (x:=x) (by omega) rn
  have b := split P (x:=r) (by omega) sn
  omega

theorem rightPair (P : Board z N k 3) {s : Nat}
    (yn : y<N) (rn : r<N) (sn : s<N)
    (f : P.t r 3=P.t y 3) (g : P.t r 2=P.t y 2) (h : P.t r 1<P.t y 1)
    (i : P.t s 3=P.t y 3) (j : P.t s 1=P.t r 1) (t : P.t s 2<P.t y 2) :
    s<r ∧ r<y ∧ P.c s r=2 ∧ P.c r y=1 ∧ P.u r y<P.t y 1 ∧
      P.t s 2≤P.u s r ∧ P.u s r<P.t y 2 := by
  have yr := sorted P (y:=y) rn (by omega) (by omega) (by omega)
  have rs := sorted P (y:=r) sn (by omega) (by omega) (by omega)
  have vx : r≠y := by intro e;subst y;omega
  have vr : r≠s := by intro e;subst s;omega
  have a := split P (x:=r) (by omega) yn
  have b := split P (x:=s) (by omega) rn
  omega

end
end PrefixETV.Terminal.Turn.Chord.DoubleSlice

namespace PrefixETV.Terminal.Turn.Chord.DoubleSlice
noncomputable section
open Classical
variable {z : Sign} {N k x y w a b c d e r i j u v l h n : Nat}
variable {P : Board z N k 3}

set_option maxHeartbeats 2000000 in
theorem obstruction (D : Law P) (sx : Keep P x) (ey : Keep P y)
    (path : Cup z x y (k-1)) (lo : P.t x 1≤2) (hi : k≤P.t y 3+1)
    (an : P.t x 2≤P.t y 1+2) (ap : P.t y 1≤P.t x 2+1)
    (bn : P.t x 3≤P.t y 2+2) (bp : P.t y 2≤P.t x 3+1) : False := by
  have xn := sx.1
  have yn := ey.1
  obtain ⟨R,S,rn,sn,r1,r2,r3,rd,s1,s3,s2,si⟩ := sx.2.1 lo
  obtain ⟨F,G,fn,gn,f3,f2,f1,fd,g3,g1,g2,gi⟩ := ey.2.2 hi
  obtain ⟨xr,rs,cr,cs,lr,ls,us⟩ := leftPair P xn rn sn r1 r2 r3 s1 s3 s2
  obtain ⟨gf,fy,cg,cf,uf,lg,ug⟩ := rightPair P yn fn gn f3 f2 f1 g3 g1 g2
  have sy : S<y := by
    have := sorted P (y:=y) sn (by omega) (by omega) (by omega)
    have : S≠y := by intro e;subst S;omega
    omega
  have xg : x<G := by
    have := sorted P (y:=G) xn (by omega) (by omega) (by omega)
    have : x≠G := by intro e;subst G;omega
    omega
  have rf : R<F := by
    have := sorted P (y:=F) rn (by omega) (by omega) (by omega)
    have : R≠F := by intro e;subst F;omega
    omega
  have l : 2≤P.c S y := by
    have a := split P sy yn
    by_cases h : P.c S y=1
    · exact False.elim (noFour D path xr rs sy yn (by omega) (by omega))
    omega
  have h : P.c x G≤2 := by
    have a := split P xg gn
    by_cases h : P.c x G=3
    · exact False.elim (noFour D path xg gf fy yn (by omega) (by omega))
    omega
  have mid : P.c R F=2 := by
    have ll := P.bc rs sy yn
    have lh := P.bc rf fy yn
    have hl := P.bc xg gf fn
    have hh := P.bc xr rf fn
    omega
  have up := P.step rf fn
  rw [mid] at up
  exact noFour D path xr rf fy yn (by omega) (by omega)

end
end PrefixETV.Terminal.Turn.Chord.DoubleSlice

namespace PrefixETV.Terminal.Turn.Chord.DoubleSlice
noncomputable section
open Classical
variable {z : Sign} {N k x y w a b c d e r i j u v l h n : Nat}
variable {P : Board z N k 3}

def cut (k : Nat) := (k-2)/2
def start (P : Board z N k 3) (x : Nat) := Keep P x ∧ P.t x 1=1 ∧ cut k<P.t x 3
def Mark (P : Board z N k 3) (x i : Nat) :=
    Reach P (start P) x i (P.t x i)

theorem horizontal (D : Law P) (xy : x<y) (yn : y<N)
    (c : P.c x y=i) (adj : P.t y i=P.t x i+1)
    (w : Mark P x i) : Mark P y i := by
  unfold Mark
  rw [adj]
  exact extend D w xy yn (by omega) (by omega)

theorem vertical (P : Board z N k 3) (ij : i≤j)
    (eq : P.t x i=P.t x j) (w : Mark P x i) : Mark P x j := by
  unfold Mark
  rw [←eq]
  exact raise w ij

theorem first (P : Board z N k 3) (h : Keep P x) (l : P.t x 1=1)
    (n : ¬ Mark P x 1) : small P (cut k) x := by
  exact ⟨l,Nat.le_of_not_lt (fun u => n (Or.inl ⟨l,h,l,u⟩))⟩

theorem final (D : Law P) (h : Keep P x) (l : P.t x 3=k)
    (n : Mark P x 3) : large P (cut k+2) x := by
  unfold Mark at n
  rw [l] at n
  obtain ⟨s,⟨a,_,b⟩,w⟩ := covered n D.size
  have := wide D a h w
  exact ⟨l,by omega⟩

def Slot (P : Board z N k 3) (r x i : Nat) :=
    1≤i ∧ i≤3 ∧
    ((P.t x i=r ∧ Mark P x i ∧ (∀ j, i<j → j≤3 → r<P.t x j)) ∨
    (P.t x i=r+1 ∧ ¬ Mark P x i ∧ (∀ j, 1≤j → j<i → P.t x j<r+1)))

def Live (P : Board z N k 3) (r x : Nat) := Keep P x ∧ ∃ i, Slot P r x i
def dropAt (P : Board z N k 3) (r x : Nat) :=
    if h : ∃ i, Slot P r x i then Classical.choose h else 1

theorem atSlot (u : Live P r x) : Slot P r x (dropAt P r x) := by
  unfold dropAt;rw [dif_pos u.2];exact Classical.choose_spec u.2

def original (i j : Nat) := if i≤j then j+1 else j
def index (P : Board z N k 3) (r x j : Nat) := original (dropAt P r x) j
def raw (P : Board z N k 3) (r x j : Nat) := P.t x (index P r x j)

theorem idx (P : Board z N k 3) (r x j : Nat) :
    j≤index P r x j ∧ index P r x j≤j+1 := by
  unfold index original;split <;> omega

theorem erase_step (D : Law P) (a : Live P r x) (b : Live P r y) (xy : x<y) :
    ∃ j, 1≤j ∧ j≤2 ∧ raw P r x j < raw P r y j ∧
       index P r x j≤P.c x y ∧ P.c x y≤ index P r y j := by
  have xn := a.1.1
  have yn := b.1.1
  have ⟨xp,xh,xa⟩ := atSlot a
  have ⟨yp,yh,ya⟩ := atSlot b
  have ⟨cp,ch⟩ := P.gc xy yn
  have ⟨v,w⟩ := P.step xy yn
  by_cases l : P.c x y<dropAt P r x
  · let j := P.c x y
    have e : index P r x j=j := if_neg (Nat.not_le.mpr l)
    have s := idx P r y j
    have f := mono P yn cp s.1 (by unfold j at *;omega)
    refine ⟨j,cp,by unfold j;omega,?_,by rw [e];exact Nat.le_refl _,s.1⟩
    unfold raw
    rw [e]
    unfold j at *
    omega
  by_cases h : dropAt P r y<P.c x y
  · let j := P.c x y-1
    have e : index P r y j=P.c x y := by
      unfold index original j;split <;> omega
    have s := idx P r x j
    have t : index P r x j≤P.c x y := by unfold j at *;omega
    have f := mono P xn (by unfold j at *;omega) t ch
    refine ⟨j,by unfold j;omega,by unfold j;omega,?_,t,by rw [e];omega⟩
    unfold raw
    rw [e];omega
  have s := mono P xn xp (Nat.le_of_not_gt l) ch
  have t := mono P yn cp (Nat.le_of_not_gt h) yh
  obtain ⟨bx,mx,ex⟩ := xa.resolve_right (by rintro ⟨_,_,_⟩;omega)
  obtain ⟨by',my,ey⟩ := ya.resolve_left (by rintro ⟨_,_,_⟩;omega)
  have cx : P.c x y=dropAt P r x := by
    by_cases q : dropAt P r x<P.c x y
    · have := ex _ q ch;omega
    omega
  have cy : P.c x y=dropAt P r y := by
    by_cases q : P.c x y<dropAt P r y
    · have := ey _ cp q;omega
    omega
  rw [←cx] at mx bx
  rw [←cy] at my by'
  exact False.elim (my (horizontal D xy yn rfl (by omega) mx))

end
end PrefixETV.Terminal.Turn.Chord.DoubleSlice

namespace PrefixETV.Terminal.Turn.Chord.DoubleSlice
noncomputable section
open Classical
variable {z : Sign} {N k x y w a b c d e r i j u v l h n : Nat}
variable {P : Board z N k 3}

theorem suppressed (a : Live P r x) :
    r≤P.t x (dropAt P r x) ∧ P.t x (dropAt P r x)≤r+1 := by
  have := (atSlot a).2.2
  omega

theorem short (D : Law P) (a : Live P r x) (b : Live P r y) :
    ¬Cup z x y k := by
  intro w
  have := wide D a.1 b.1 w
  have f := atSlot a
  have g := atSlot b
  have sa := suppressed a
  have sb := suppressed b
  have u := mono P a.1.1 f.1 f.2.1 (by decide)
  have v := mono P b.1.1 (by decide) g.1 g.2.1
  omega

def InPath (P : Board z N k 3) (r x i : Nat) :=
    Reach P (Live P r) x (index P r x i) (raw P r x i)

def val (P : Board z N k 3) (r x i : Nat) :=
   if InPath P r x i then raw P r x i else raw P r x i-1

theorem bounds (D : Law P) (a : Live P r x) (lo : 1≤i) (hi : i≤2) :
    1≤val P r x i ∧ val P r x i≤k-1 ∧ val P r x i≤raw P r x i ∧
      raw P r x i≤val P r x i+1 := by
  have l := idx P r x i
  have b : 1 ≤ raw P r x i ∧ raw P r x i≤k :=
    (P.good x a.1.1).1 _ (by omega) (by omega)
  unfold val
  split
  next h =>
    have e : raw P r x i≠k := by
      intro he
      unfold InPath at h
      rw [he] at h
      obtain ⟨u,W,Y⟩ := covered h D.size
      exact short D W a Y
    omega
  next h =>
    have e : raw P r x i≠1 := fun he => h (Or.inl ⟨he,a⟩)
    omega

theorem sorted_raw (a : Live P r x) :
    raw P r x 1≤raw P r x 2 := by
  have c := idx P r x 1
  have d := idx P r x 2
  exact mono P a.1.1 (by omega) (by omega) (by omega)

theorem sorted_val (a : Live P r x) :
    val P r x 1≤val P r x 2 := by
  have t := sorted_raw a
  unfold val
  split <;> split
  · omega
  · rename_i h l
    by_cases j : raw P r x 1=raw P r x 2
    · have c := idx P r x 1
      have d := idx P r x 2
      apply False.elim;apply l
      unfold InPath;rw [←j]
      exact raise h (by omega)
    omega
  · omega
  · omega

theorem moves (D : Law P) (a : Live P r x) (b : Live P r y) (xy : x<y) (lo : 1≤i) (hi : i≤2)
    (step : raw P r x i<raw P r y i) (f : index P r x i≤P.c x y)
    (g : P.c x y≤index P r y i) :
    val P r x i<val P r y i := by
  unfold val
  split <;> split
  · omega
  · rename_i t h
    by_cases w : raw P r y i=raw P r x i+1
    · apply False.elim;apply h
      unfold InPath
      rw [w]
      exact extend D t xy b.1.1 f g
    omega
  · omega
  · have := bounds D a lo hi;omega

def cell (P : Board z N k 3) (r x : Nat) : Nearby.Tag :=
  (val P r x 1-1,val P r x 2-1)

theorem valid (D : Law P) (a : Live P r x) :
    Nearby.Valid (k-1) (cell P r x) := by
  have := bounds D a (by decide : 1≤2) (by decide)
  have := sorted_val a
  unfold cell Nearby.Valid;dsimp only;omega

end
end PrefixETV.Terminal.Turn.Chord.DoubleSlice

namespace PrefixETV.Terminal.Turn.Chord.DoubleSlice
noncomputable section
open Classical
variable {z : Sign} {N k x y w a b c d e r i j u v l h n : Nat}
variable {P : Board z N k 3}

abbrev Loc := Nearby.Tag
def co (col : Bool) := if col then 2 else 1
def Up (P : Board z N k 3) (r x y : Nat) (col : Bool) :=
  x<y ∧ index P r x (co col) ≤ P.c x y ∧ P.c x y ≤ index P r y (co col)

theorem either (D : Law P) (a : Live P r x) (b : Live P r y) (xy : x<y) :
    ((cell P r x).1 < (cell P r y).1 ∧ Up P r x y false) ∨
    ((cell P r x).2 < (cell P r y).2 ∧ Up P r x y true) := by
  obtain ⟨j,l,h,s,f,g⟩ := erase_step D a b xy
  have e := moves D a b xy l h s f g
  have u := bounds D a l h
  have w : j=1 ∨ j=2 := by omega
  rcases w with rfl|rfl
  · exact Or.inl ⟨by unfold cell;dsimp only;omega,xy,f,g⟩
  · exact Or.inr ⟨by unfold cell;dsimp only;omega,xy,f,g⟩

theorem distinct (D : Law P) (a : Live P r x) (b : Live P r y)
    (h : cell P r x=cell P r y) : x=y := by
  rcases Nat.lt_trichotomy x y with w|w|w
  · have := either D a b w;rw [h] at this;omega
  · exact w
  · have := either D b a w;rw [h] at this;omega

def edge (P : Board z N k 3) (r : Nat) (s t : Loc) (c : Bool) :=
  ∃ x y, Live P r x ∧ Live P r y ∧ cell P r x=s ∧ cell P r y=t ∧ Up P r x y c

def panel (D : Law P) (r : Nat) : Nearby.Panel where
  live := fun s => ∃ x, Live P r x ∧ cell P r x=s
  edge := edge P r
  rule := by
    rintro s t ⟨x,a,rfl⟩ ⟨y,b,rfl⟩ ne
    rcases Nat.lt_trichotomy x y with w|w|w
    · rcases either D a b w with ⟨l,c⟩|⟨l,c⟩
      · exact Or.inl ⟨l,x,y,a,b,rfl,rfl,c⟩
      exact Or.inr (Or.inl ⟨l,x,y,a,b,rfl,rfl,c⟩)
    · subst y;contradiction
    rcases either D b a w with ⟨l,c⟩|⟨l,c⟩
    · exact Or.inr (Or.inr (Or.inl ⟨l,y,x,b,a,rfl,rfl,c⟩))
    exact Or.inr (Or.inr (Or.inr ⟨l,y,x,b,a,rfl,rfl,c⟩))

def vertices (P : Board z N k 3) (r : Nat) := pick N (Live P r)
def grid (P : Board z N k 3) (r : Nat) := (vertices P r).map (cell P r)
theorem member {p : Loc} : p∈grid P r ↔ ∃ x, Live P r x ∧ cell P r x=p := by
  constructor
  · intro h
    obtain ⟨x,hx,e⟩ := List.mem_map.mp h
    exact ⟨x,(picked.mp hx).2,e⟩
  rintro ⟨x,hx,e⟩
  exact List.mem_map.mpr ⟨x,picked.mpr ⟨hx.1.1,hx⟩,e⟩

theorem is_grid (D : Law P) (r : Nat) : (grid P r).Nodup := by
  have a : (vertices P r).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  unfold grid List.Nodup
  apply List.pairwise_map.mpr
  apply a.imp_of_mem
  intro x y hx hy le ne
  have i := distinct D (picked.mp hx).2 (picked.mp hy).2 ne
  omega

def decode (P : Board z N k 3) (r : Nat) (s : Loc) : Nat :=
  if e : ∃ x, Live P r x ∧ cell P r x=s then Classical.choose e else 0

theorem read (D : Law P) {s : Loc} (h : (panel D r).live s) :
    Live P r (decode P r s) ∧ cell P r (decode P r s)=s := by
  change ∃ x, Live P r x ∧ cell P r x=s at h
  unfold decode;rw [dif_pos h];exact Classical.choose_spec h

theorem read_edge (D : Law P) {s t : Loc} {col : Bool} (h : (panel D r).edge s t col) :
    Up P r (decode P r s) (decode P r t) col := by
  obtain ⟨x,y,a,b,rfl,rfl,q⟩ := h
  have u := read D (r:=r) (s:=cell P r x) ⟨x,a,rfl⟩
  have v := read D (r:=r) (s:=cell P r y) ⟨y,b,rfl⟩
  rw [distinct D u.1 a u.2,distinct D v.1 b v.2]
  exact q

end
end PrefixETV.Terminal.Turn.Chord.DoubleSlice

namespace PrefixETV.Terminal.Turn.Chord.DoubleSlice
noncomputable section
open Classical
variable {z : Sign} {N k x y w a b c d e r i j u v l h n : Nat}
variable {P : Board z N k 3}

theorem relative (a : Live P r x) :
    (P.t x 1=P.t x (dropAt P r x) ∧ raw P r x 1=P.t x 2 ∧ raw P r x 2=P.t x 3) ∨
    (P.t x 2=P.t x (dropAt P r x) ∧ raw P r x 1=P.t x 1 ∧ raw P r x 2=P.t x 3) ∨
    (P.t x 3=P.t x (dropAt P r x) ∧ raw P r x 1=P.t x 1 ∧ raw P r x 2=P.t x 2) := by
  obtain ⟨p,q,_⟩ := atSlot a
  have z : dropAt P r x=1 ∨ dropAt P r x=2 ∨ dropAt P r x=3 := by omega
  rcases z with e|e|e <;> simp [raw,index,original,e]

theorem before (D : Law P) (lo : 1≤r) (a : Live P r x) (f : (cell P r x).1=0) :
    P.t x 1≤2 ∧ ∃ s, r≤s ∧ s≤r+1 ∧
      P.t x 2=min (raw P r x 2) s ∧ P.t x 3=max (raw P r x 2) s := by
  have b := bounds D a (by decide : 1≤1) (by decide)
  have t : raw P r x 1≤2 := by unfold cell at f;dsimp only at f;omega
  have p := suppressed a
  have w := relative a
  have q := label_order P a.1.1
  refine ⟨by omega,max (raw P r x 1) (P.t x (dropAt P r x)),?_⟩
  omega

theorem after (D : Law P) (hi : r<k) (a : Live P r x)
    (f : (cell P r x).2=k-1-1) :
    k≤P.t x 3+1 ∧ ∃ s, r≤s ∧ s≤r+1 ∧
      P.t x 1=min (raw P r x 1) s ∧ P.t x 2=max (raw P r x 1) s := by
  have b := bounds D a (by decide : 1≤2) (by decide)
  have t : k≤raw P r x 2+1 := by unfold cell at f;dsimp only at f;omega
  have p := suppressed a
  have w := relative a
  have q := label_order P a.1.1
  refine ⟨by omega,min (raw P r x 2) (P.t x (dropAt P r x)),?_⟩
  omega

theorem bad_pair (D : Law P) (lo : 1≤r) (hi : r<k)
    (a : Live P r x) (b : Live P r y)
    (f : (cell P r x).1=0) (g : (cell P r y).2=k-1-1)
    (h : (cell P r y).1=(cell P r x).2 ∨ (cell P r y).1+1=(cell P r x).2) :
    ¬ Cup z x y (k-1) := by
  intro w
  obtain ⟨u,s,lx,rx,p,q⟩ := before D lo a f
  obtain ⟨v,t,ly,ry,q',p'⟩ := after D hi b g
  have h1 := bounds D a (by decide : 1≤2) (by decide)
  have h2 := bounds D b (by decide : 1≤1) (by decide)
  unfold cell at h;dsimp only at h
  apply obstruction D a.1 b.1 w u v <;> omega

end
end PrefixETV.Terminal.Turn.Chord.DoubleSlice

namespace PrefixETV.Terminal.Turn.Chord.DoubleSlice
noncomputable section
open Classical
variable {z : Sign} {N k x y w a b c d e r i j u v l h n : Nat}
variable {P : Board z N k 3}

theorem still {f g : Bool} (P : Board z N k 3) (r x : Nat)
    (le : f=true → g=true) : index P r x (co f) ≤ index P r x (co g) := by
  cases f <;> cases g
  · exact Nat.le_refl _
  · have p := idx P r x 1
    have q := idx P r x 2
    change index P r x 1≤index P r x 2;omega
  · have := le rfl;contradiction
  · exact Nat.le_refl _

theorem exclude (D : Law P) (lo : 1≤r) (hi : r<k)
    {v : Nat → Loc} {c : Nat → Bool}
    (path : (panel D r).LowerPath (k-1) v c) : False := by
  have sk := D.size
  let T := fun i => decode P r (v i)
  have a : ∀ i, i<k-1 → Live P r (T i) ∧ cell P r (T i)=v i :=
    fun i t => read D (path.live i t)
  have b : ∀ i, i+1<k-1 → Up P r (T i) (T (i+1)) (c i) :=
    fun i t => read_edge D (path.step i t).1
  obtain ⟨w,t⟩ := walk_seq (w:=z) T (by omega : 1≤k-1-1)
    (fun i h => (b i (by omega)).1) (by
      intro i h
      obtain ⟨xy,_,c1⟩ := b i (by omega)
      obtain ⟨yw,c2,_⟩ := b (i+1) (by omega)
      have c3 := still P r (T (i+1)) (path.mono i (by omega))
      exact D.rise xy yw (a (i+2) (by omega)).1.1.1 (Nat.le_trans c1 (Nat.le_trans c3 c2)))
  obtain ⟨u,uu⟩ := a 0 (by omega)
  obtain ⟨e,ee⟩ := a (k-1-1) (by omega)
  obtain ⟨p,q,h⟩ := path.ends
  apply bad_pair D lo hi u e (by rw [uu,p]) (by rw [ee,q]) (by rw [ee,uu];exact h)
  exact ⟨w,_,t⟩

def limit (k : Nat) := (k-1)*(k-1-1)/2+1

theorem per_slice (D : Law P) (lo : 1≤r) (hi : r<k) :
    (vertices P r).length ≤ limit k := by
  have sk := D.size
  apply Nat.le_of_not_lt;intro bad
  have l : (grid P r).length=(vertices P r).length := List.length_map _
  rw [←l] at bad
  obtain ⟨v,c,h⟩ := Nearby.Panel.shifted (m:=k-1) (b:=panel D r) (by omega)
    (is_grid D r) (by
      intro p hp
      obtain ⟨x,a,rfl⟩ := member.mp hp
      exact valid D a)
    (fun _ hp => member.mp hp) bad
  exact exclude D lo hi h


end
end PrefixETV.Terminal.Turn.Chord.DoubleSlice

namespace PrefixETV.Terminal.Turn.Chord.DoubleSlice
noncomputable section
open Classical
variable {z : Sign} {N k x y w a b c d e r i j u v l h n : Nat}
variable {P : Board z N k 3}

/-- Sum with ranks numbered from one. -/
def rows (n : Nat) (f : Nat → Nat) := sumN n (fun i => f (i+1))

theorem rle {f g : Nat → Nat} (e : ∀ i, 1≤i → i≤n → f i≤g i) :
    rows n f≤rows n g := sumLe (fun i hi => e (i+1) (by omega) (by omega))

theorem radd (n : Nat) (f g : Nat → Nat) :
    rows n (fun i=>f i+g i) = rows n f + rows n g :=
  sumAdd n (fun i=>f (i+1)) (fun i=>g (i+1))
theorem rconst (n c : Nat) : rows n (fun _ => c) = n*c := sumConst n c
theorem rsucc (n : Nat) (f : Nat → Nat) : rows (n+1) f=rows n f+f (n+1) := rfl

theorem exchange (n m : Nat) (f : Nat → Nat → Nat) :
    sumN n (fun i => rows m (f i))=rows m (fun j=>sumN n (fun i=>f i j)) := by
  induction n with
  | zero => simp only [sumN,rconst,Nat.mul_zero]
  | succ n ih => simp only [sumN,ih,radd]

theorem pick_count (N : Nat) (R : Nat → Prop) :
    sumN N (fun x=>bit (R x))=(pick N R).length := by
  unfold pick
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [sumN,ih,List.range_succ,List.filter_append,List.length_append]
    by_cases h : R N <;> simp [bit,h]

theorem nobit {Q : Prop} (h : ¬ Q) : bit Q=0 := if_neg h
theorem yesbit {Q : Prop} (h : Q) : bit Q=1 := if_pos h
theorem tiny (Q : Prop) : bit Q≤1 := by unfold bit;split <;> omega
theorem single_count {R : Nat → Prop} (unique : ∀ x y, R x → R y → x=y) :
    sumN N (fun x=>bit (R x))≤1 := by
  by_cases q : ∃ x, x<N ∧ R x
  · obtain ⟨x,b,h⟩ := q
    apply Nat.le_trans _ (Nat.le_of_eq (oneSum N x 1 b))
    apply sumLe
    intro i _
    by_cases p : R i
    · rw [if_pos (unique i x p h),yesbit p];omega
    rw [nobit p];omega
  have e : sumN N (fun x=>bit (R x))≤sumN N (fun _=>0) := by
    apply sumLe
    intro i h
    exact Nat.le_of_eq (nobit (fun t=>q ⟨i,h,t⟩))
  rw [sumConst,Nat.mul_zero] at e;omega

theorem one_at {f : Nat → Nat} (lp : 1≤x) (hx : x≤n) (v : 1≤f x) :
    1≤rows n f := by
  have eq := oneSum n (x-1) 1 (by omega)
  apply Nat.le_trans (Nat.le_of_eq eq.symm)
  apply sumLe
  intro i h
  split
  next e => rw [show i+1=x by omega];exact v
  next => omega

theorem two_at {f : Nat → Nat} (lp : 1≤x) (hx : x≤n) (lq : 1≤y) (hy : y≤n)
    (ne : x≠y) (v : 1≤f x) (w : 1≤f y) : 2≤rows n f := by
  have e := oneSum n (x-1) 1 (by omega)
  have h := oneSum n (y-1) 1 (by omega)
  have eq := congr (congrArg (fun a b : Nat => a+b) e) h
  dsimp only at eq
  rw [←sumAdd] at eq
  apply Nat.le_trans (Nat.le_of_eq eq.symm)
  apply sumLe
  intro i _
  by_cases q : i=x-1
  · rw [if_pos q,if_neg (by omega : i≠y-1),show i+1=x by omega];omega
  rw [if_neg q];split
  next u => rw [show i+1=y by omega];omega
  next => omega

end
end PrefixETV.Terminal.Turn.Chord.DoubleSlice

namespace PrefixETV.Terminal.Turn.Chord.DoubleSlice
noncomputable section
open Classical
variable {z : Sign} {N k x y w a b c d e r i j u v l h n : Nat}
variable {P : Board z N k 3}

def Twin (P : Board z N k 3) (w s x : Nat) :=
   Keep P x ∧ P.t x 1=min w s ∧ P.t x 2=s ∧ P.t x 3=max w s
def All (P : Board z N k 3) (s x : Nat) :=
   ∀ i, 1≤i → i≤3 → P.t x i=s → Mark P x i
def NoneAt (P : Board z N k 3) (s x : Nat) :=
   ∀ i, 1≤i → i≤3 → P.t x i=s → ¬ Mark P x i

def Left (P : Board z N k 3) (w s : Nat) := ∃ x, Twin P w s x ∧ All P s x
def Right (P : Board z N k 3) (w s : Nat) := ¬ ∃ x, Twin P w s x ∧ NoneAt P s x

def Once (P : Board z N k 3) (w s x : Nat) :=
   Twin P w s x ∧ (All P s x ∨ NoneAt P s x)
def Jump (P : Board z N k 3) (w s x : Nat) :=
   Keep P x ∧
    ((w≤s ∧ P.t x 1=w ∧ P.t x 2=s ∧ P.t x 3=s+1 ∧ Mark P x 2 ∧ ¬ Mark P x 3) ∨
    (s<w ∧ P.t x 1=s ∧ P.t x 2=s+1 ∧ P.t x 3=w ∧ Mark P x 1 ∧ ¬ Mark P x 2))
def Triple (P : Board z N k 3) (s x : Nat) := Twin P s s x

theorem same_twin (tx : Twin P w r x) (ty : Twin P w r y) : x=y :=
   labels P tx.1.1 ty.1.1 (tx.2.1.trans ty.2.1.symm)
     (tx.2.2.1.trans ty.2.2.1.symm) (tx.2.2.2.trans ty.2.2.2.symm)

theorem same_jump (tx : Jump P w r x) (ty : Jump P w r y) : x=y := by
  apply labels P tx.1.1 ty.1.1 <;> unfold Jump at * <;> omega

theorem left_right (D : Law P) (e : Left P w r) : Right P w (r+1) := by
  obtain ⟨x,tx,m⟩ := e
  rintro ⟨y,ty,n⟩
  have xn := tx.1.1
  have yn := ty.1.1
  obtain ⟨_,a,b,c⟩ := tx
  obtain ⟨_,d,e,f⟩ := ty
  have xy := sorted P (y:=y) xn (by omega) (by omega) (by omega)
  have i : x≠y := by intro h;subst y;omega
  have lt : x<y := by omega
  have ⟨lo,hi⟩ := P.gc lt yn
  have p := split P lt yn
  have u : P.t x (P.c x y)=r ∧ P.t y (P.c x y)=r+1 := by
    rcases p with ⟨z,_,_⟩|⟨z,_,_⟩|⟨z,_,_⟩ <;> rw [z] <;> omega
  exact n _ lo hi u.2 (horizontal D lt yn rfl (by omega) (m _ lo hi u.1))

theorem jump_left (D : Law P) (h : Jump P w r y) : ¬ Left P w r := by
  rintro ⟨x,tx,m⟩
  have xn := tx.1.1
  have yn := h.1.1
  obtain ⟨_,a,b,c⟩ := tx
  obtain ⟨_,p⟩ := h
  have xy := sorted P (y:=y) xn (by omega) (by omega) (by omega)
  have i : x≠y := by intro j;subst y;omega
  have lt : x<y := by omega
  have s := split P lt yn
  rcases p with ⟨_,_,_,_,_,e⟩|⟨_,_,_,_,_,e⟩
  · exact e (horizontal D lt yn (by omega) (by omega) (m 3 (by decide) (by decide) (by omega)))
  · exact e (horizontal D lt yn (by omega) (by omega) (m 2 (by decide) (by decide) (by omega)))

theorem jump_right (D : Law P) (h : Jump P w r x) : Right P w (r+1) := by
  rintro ⟨y,ty,m⟩
  have xn := h.1.1
  have yn := ty.1.1
  obtain ⟨_,a,b,c⟩ := ty
  obtain ⟨_,p⟩ := h
  have xy := sorted P (y:=y) xn (by omega) (by omega) (by omega)
  have i : x≠y := by intro j;subst y;omega
  have lt : x<y := by omega
  have s := split P lt yn
  rcases p with ⟨_,_,_,_,e,_⟩|⟨_,_,_,_,e,_⟩
  · exact m 2 (by decide) (by decide) (by omega)
       (horizontal D lt yn (by omega) (by omega) e)
  · exact m 1 (by decide) (by decide) (by omega)
       (horizontal D lt yn (by omega) (by omega) e)

end
end PrefixETV.Terminal.Turn.Chord.DoubleSlice

namespace PrefixETV.Terminal.Turn.Chord.DoubleSlice
noncomputable section
open Classical
variable {z : Sign} {N k x y w a b c d e r i j u v l h n : Nat}
variable {P : Board z N k 3}

def low (P : Board z N k 3) (w r : Nat) := bit (Left P w r)
def high (P : Board z N k 3) (w r : Nat) := bit (Right P w r)

theorem once_bill (P : Board z N k 3) (w r : Nat) :
    sumN N (fun x=> bit (Once P w r x)) + high P w r ≤ 1 + low P w r := by
  by_cases e : ∃ x, Once P w r x
  · have q : sumN N (fun x=> bit (Once P w r x))≤1 :=
      single_count (fun _ _ h t=>same_twin h.1 t.1)
    obtain ⟨x,h,t⟩ := e
    rcases t with t|t
    · have c : low P w r=1 := yesbit ⟨x,h,t⟩
      have y : high P w r≤1 := tiny _
      omega
    · have c : high P w r=0 := nobit (fun n=>n ⟨x,h,t⟩)
      omega
  have v : sumN N (fun x=> bit (Once P w r x))≤sumN N (fun _=>0) := by
    apply sumLe;intro x _
    exact Nat.le_of_eq (nobit (fun t=>e ⟨x,t⟩))
  have y : high P w r≤1 := tiny _
  rw [sumConst,Nat.mul_zero] at v
  omega

theorem jump_bill (D : Law P) (w r : Nat) :
    sumN N (fun x=> bit (Jump P w r x)) + low P w r ≤ high P w (r+1) := by
  by_cases h : ∃ x, Jump P w r x
  · obtain ⟨x,t⟩ := h
    have a : high P w (r+1)=1 := yesbit (jump_right D t)
    have b : low P w r=0 := nobit (jump_left D t)
    rw [a,b,Nat.add_zero]
    exact single_count (fun _ _ c e=>same_jump c e)
  have v : sumN N (fun x=> bit (Jump P w r x))≤sumN N (fun _=>0) := by
    apply sumLe;intro x _
    exact Nat.le_of_eq (nobit (fun t=>h ⟨x,t⟩))
  have l : low P w r≤high P w (r+1) := bitLe (left_right D)
  rw [sumConst,Nat.mul_zero] at v;omega

def debts (P : Board z N k 3) (x w : Nat) :=
    rows k (fun s=>bit (Once P w s x)) + rows (k-1) (fun s=>bit (Jump P w s x))

theorem along (D : Law P) (w : Nat) :
    sumN N (fun x => debts P x w)≤k := by
  have sk := D.size
  let f := fun r=>sumN N (fun x=>bit (Once P w r x))
  let g := fun r=>sumN N (fun x=>bit (Jump P w r x))
  have m : ∀ n, rows (n+1) f + rows n g + high P w 1 ≤ n+1+low P w (n+1) := by
    intro n
    induction n with
    | zero =>
      have a : f 1 + high P w 1≤1+low P w 1 := once_bill P w 1
      rw [rsucc]
      simp only [rows,sumN,Nat.zero_add,Nat.add_zero] at *
      exact a
    | succ n ih =>
      have a : f (n+1+1) + high P w (n+1+1)≤1+low P w (n+1+1) := once_bill P w (n+1+1)
      have b : g (n+1) + low P w (n+1)≤high P w (n+1+1) := jump_bill D w (n+1)
      rw [rsucc,rsucc n g]
      omega
  have endcut : low P w k≤high P w 1 := by
    unfold low high
    apply bitLe
    rintro ⟨x,tx,all⟩ ⟨y,ty,none⟩
    have cap : k≤P.t x 3+1 := by have := tx.2.2.2;omega
    have := tx.2.2.1
    have := label_order P tx.1.1
    have l : P.t y 1=1 := by have := ty.2.1;have := label_order P ty.1.1;omega
    have := ty.2.2.1
    have := ty.2.2.2
    have eq1 : Mark P x 2 := all 2 (by decide) (by decide) tx.2.2.1
    have eq2 : ¬Mark P y 2 := none 2 (by decide) (by decide) ty.2.2.1
    have c1 := final D tx.1 (by omega)
      (vertical P (by decide : 2≤3) (by omega) eq1)
    have c2 := first P ty.1 l (fun j=>eq2 (vertical P (by decide : 1≤2) (by omega) j))
    unfold small at c2
    unfold large at c1
    have := tx.2.1
    omega
  have t := m (k-1)
  rw [Nat.sub_add_cancel (by omega)] at t
  simp only [debts,sumAdd,exchange]
  change rows k f+rows (k-1) g≤k
  omega

end
end PrefixETV.Terminal.Turn.Chord.DoubleSlice

namespace PrefixETV.Terminal.Turn.Chord.DoubleSlice
noncomputable section
open Classical
variable {z : Sign} {N k x y w a b c d e r i j u v l h n : Nat}
variable {P : Board z N k 3}

def key (P : Board z N k 3) (x i : Nat) := P.t x i-1+bit (Mark P x i)

theorem key_eq (P : Board z N k 3) (x i : Nat) (p : 1≤P.t x i) :
    (key P x i=P.t x i ∧ Mark P x i) ∨
    (key P x i+1=P.t x i ∧ ¬Mark P x i) := by
  unfold key bit;split
  next h => exact Or.inl ⟨by omega,h⟩
  next h => exact Or.inr ⟨by omega,h⟩

theorem key_order (P : Board z N k 3) (xn : x<N) (l : 1≤i) (e : i≤j) (h : j≤3) :
    key P x i≤key P x j := by
  have a := (P.good x xn).1 i l (by omega)
  have b := mono P xn l e h
  have v := key_eq P x i a.1
  have w := key_eq P x j (by omega)
  by_cases q : P.t x i=P.t x j
  · have : Mark P x i → Mark P x j := vertical P e q
    rcases v with ⟨a,c⟩|u
    · have := w.resolve_right (fun t=>t.2 (this c));omega
    omega
  omega

theorem equal_pair (P : Board z N k 3) (xn : x<N) (l : 1≤i) (e : i≤j) (h : j≤3)
    (same : key P x i=key P x j) :
    (P.t x i=P.t x j ∧ ((Mark P x i ∧ Mark P x j) ∨
        (¬Mark P x i ∧ ¬Mark P x j))) ∨
    (P.t x i+1=P.t x j ∧ Mark P x i ∧ ¬Mark P x j) := by
  have a := (P.good x xn).1 i l (by omega)
  have b := mono P xn l e h
  have v := key_eq P x i a.1
  have w := key_eq P x j (by omega)
  rcases v with ⟨p,q⟩|⟨p,q⟩ <;> rcases w with ⟨u,t⟩|⟨u,t⟩
  · exact Or.inl ⟨by omega,Or.inl ⟨q,t⟩⟩
  · exact Or.inr ⟨by omega,q,t⟩
  · omega
  · exact Or.inl ⟨by omega,Or.inr ⟨q,t⟩⟩

theorem debt_once {s : Nat} (p : 1≤s) (h : s≤k) (v : Once P w s x) : 1≤debts P x w :=
  Nat.le_trans (one_at p h (Nat.le_of_eq (yesbit v).symm)) (Nat.le_add_right _ _)
theorem debt_jump {s : Nat} (p : 1≤s) (h : s<k) (v : Jump P w s x) : 1≤debts P x w :=
  Nat.le_trans (one_at p (show s≤k-1 by omega) (Nat.le_of_eq (yesbit v).symm)) (Nat.le_add_left _ _)

theorem equal_left (sx : Keep P x) (diff : P.t x 1<P.t x 3)
    (same : key P x 1=key P x 2) : 1≤debts P x (P.t x 3) := by
  have a := label_order P sx.1
  rcases equal_pair P sx.1 (by decide) (by decide) (by decide) same with ⟨e,t⟩|⟨e,l,h⟩
  · apply debt_once (s:=P.t x 1) (by omega) (by omega)
    refine ⟨⟨sx,by omega,by omega,by omega⟩,?_⟩
    rcases t with ⟨p,q⟩|⟨p,q⟩
    · left;intro i l h y
      have w : i=1 ∨ i=2 := by
        have : i≠3 := by intro j;subst i;omega
        omega
      rcases w with rfl|rfl <;> assumption
    · right;intro i l h y
      have w : i=1 ∨ i=2 := by
        have : i≠3 := by intro j;subst i;omega
        omega
      rcases w with rfl|rfl <;> assumption
  · apply debt_jump (s:=P.t x 1) (by omega) (by omega)
    exact ⟨sx,Or.inr ⟨diff,rfl,e.symm,rfl,l,h⟩⟩

theorem equal_right (sx : Keep P x) (diff : P.t x 1<P.t x 3)
    (same : key P x 2=key P x 3) : 1≤debts P x (P.t x 1) := by
  have a := label_order P sx.1
  rcases equal_pair P sx.1 (by decide) (by decide) (by decide) same with ⟨e,t⟩|⟨e,l,h⟩
  · apply debt_once (s:=P.t x 3) (by omega) (by omega)
    refine ⟨⟨sx,by omega,by omega,by omega⟩,?_⟩
    rcases t with ⟨p,q⟩|⟨p,q⟩
    · left;intro i l h y
      have w : i=2 ∨ i=3 := by
        have : i≠1 := by intro j;subst i;omega
        omega
      rcases w with rfl|rfl <;> assumption
    · right;intro i l h y
      have w : i=2 ∨ i=3 := by
        have : i≠1 := by intro j;subst i;omega
        omega
      rcases w with rfl|rfl <;> assumption
  · apply debt_jump (s:=P.t x 2) (by omega) (by omega)
    exact ⟨sx,Or.inl ⟨a.2.1,rfl,rfl,e.symm,l,h⟩⟩

end
end PrefixETV.Terminal.Turn.Chord.DoubleSlice

namespace PrefixETV.Terminal.Turn.Chord.DoubleSlice
noncomputable section
open Classical
variable {z : Sign} {N k x y w a b c d e r i j u v l h n : Nat}
variable {P : Board z N k 3}

def due (P : Board z N k 3) (x : Nat) :=
  rows k (debts P x) + rows k (fun s=>bit (Triple P s x))

theorem diagonal (sx : Keep P x) (tg : P.t x 1=P.t x 3)
    (same : key P x 1=key P x 3) : 1≤rows k (debts P x) := by
  have a := label_order P sx.1
  apply one_at (x:=P.t x 1) (by omega) (by omega)
  apply debt_once (s:=P.t x 1) (by omega) (by omega)
  refine ⟨⟨sx,by omega,by omega,by omega⟩,?_⟩
  rcases equal_pair P sx.1 (by decide) (by decide) (by decide) same with ⟨_,t⟩|q
  · rcases t with ⟨p,_⟩|⟨_,q⟩
    · left;intro i h _ e;exact vertical P h e.symm p
    · right;intro i _ h e y;exact q (vertical P h (e.trans tg) y)
  omega

theorem rebate (sx : Keep P x) :
    bit (key P x 1=key P x 2)+bit (key P x 2=key P x 3) ≤ due P x := by
  have a := label_order P sx.1
  have ab := tiny (key P x 1=key P x 2)
  have bc := tiny (key P x 2=key P x 3)
  unfold due
  by_cases s : P.t x 1=P.t x 3
  · have t : Triple P (P.t x 1) x := ⟨sx,by omega,by omega,by omega⟩
    have v : 1≤rows k (fun r=>bit (Triple P r x)) :=
      one_at a.1 (by omega) (Nat.le_of_eq (yesbit t).symm)
    by_cases h : key P x 1=key P x 2
    · by_cases q : key P x 2=key P x 3
      · have := diagonal sx s (h.trans q);omega
      rw [nobit q];omega
    rw [nobit h];omega
  have d : P.t x 1<P.t x 3 := by omega
  by_cases h : key P x 1=key P x 2
  · have u := equal_left sx d h
    by_cases q : key P x 2=key P x 3
    · have v : 2≤rows k (debts P x) :=
        two_at (by omega) a.2.2.2 a.1 (by omega) (by omega) u (equal_right sx d q)
      omega
    have v : 1≤rows k (debts P x) := one_at (by omega) a.2.2.2 u
    rw [nobit q];omega
  rw [nobit h]
  by_cases q : key P x 2=key P x 3
  · have v : 1≤rows k (debts P x) := one_at a.1 (by omega) (equal_right sx d q)
    omega
  rw [nobit q];omega

theorem rebate_total (D : Law P) : sumN N (due P) ≤ k*k+k := by
  unfold due
  rw [sumAdd,exchange,exchange]
  have a := rle (n:=k) (f:=fun w=>sumN N (fun x=>debts P x w)) (g:=fun _=>k)
    (fun w _ _=>along D w)
  have b := rle (n:=k) (f:=fun w=>sumN N (fun x=>bit (Triple P w x))) (g:=fun _=>1)
    (fun _ _ _=>single_count (fun _ _ tx ty =>same_twin tx ty))
  rw [rconst] at a
  rw [rconst,Nat.mul_one] at b
  exact Nat.add_le_add a b

end
end PrefixETV.Terminal.Turn.Chord.DoubleSlice

namespace PrefixETV.Terminal.Turn.Chord.DoubleSlice
noncomputable section
open Classical
variable {z : Sign} {N k x y w a b c d e r i j u v l h n : Nat}
variable {P : Board z N k 3}

theorem higher_slot (P : Board z N k 3) (xn : x<N) (lo : 1≤i) (hi : i≤3)
    (tr : P.t x i=r) (good : Mark P x i) : ∃ j, Slot P r x j := by
  have y := label_order P xn
  by_cases e : P.t x 3=r
  · exact ⟨3,by decide,by decide,Or.inl ⟨e,vertical P hi (tr.trans e.symm) good,
       fun _ _ _=>by omega⟩⟩
  have p : i≤2 := by
    by_cases a : i=3
    · subst i;contradiction
    omega
  have t := mono P xn lo p (by decide)
  by_cases f : P.t x 2=r
  · refine ⟨2,by decide,by decide,Or.inl ⟨f,vertical P p (tr.trans f.symm) good,?_⟩⟩
    intro j h k
    rw [show j=3 by omega];omega
  have u : i=1 := by
    by_cases a : i=2
    · subst i;contradiction
    omega
  subst i
  refine ⟨1,by decide,by decide,Or.inl ⟨tr,good,?_⟩⟩
  intro j l h
  have : j=2 ∨ j=3 := by omega
  rcases this with rfl|rfl <;> omega

theorem lower_slot (P : Board z N k 3) (xn : x<N) (lo : 1≤i) (hi : i≤3)
    (tr : P.t x i=r+1) (good : ¬Mark P x i) : ∃ j, Slot P r x j := by
  have y := label_order P xn
  by_cases e : P.t x 1=r+1
  · exact ⟨1,by decide,by decide,Or.inr ⟨e,fun w=> good (vertical P lo (e.trans tr.symm) w),
       fun _ _ _=>by omega⟩⟩
  have p : 2≤i := by
    by_cases a : i=1
    · subst i;contradiction
    omega
  have t := mono P xn (by decide) p hi
  by_cases f : P.t x 2=r+1
  · refine ⟨2,by decide,by decide,Or.inr ⟨f,fun w=> good (vertical P p (f.trans tr.symm) w),?_⟩⟩
    intro j h k
    rw [show j=1 by omega];omega
  have u : i=3 := by
    by_cases a : i=2
    · subst i;contradiction
    omega
  subst i
  refine ⟨3,by decide,by decide,Or.inr ⟨tr,good,?_⟩⟩
  intro j l h
  have : j=1 ∨ j=2 := by omega
  rcases this with rfl|rfl <;> omega

def entry (P : Board z N k 3) (x r : Nat) :=
  if r=0 then bit (small P (cut k) x) else
  if r=k then bit (large P (cut k+2) x) else bit (Live P r x)

theorem enter (D : Law P) (sx : Keep P x) (lo : 1≤i) (hi : i≤3) :
    key P x i ≤ k ∧ 1 ≤ entry P x (key P x i) := by
  have xn := sx.1
  have g := (P.good x xn).1 _ lo hi
  have w := key_eq P x i g.1
  refine ⟨by omega,?_⟩
  unfold entry
  split
  next e =>
    obtain ⟨u,v⟩ := w.resolve_left (by omega)
    have p := label_order P xn
    have q := mono P xn (by decide) lo hi
    have t := first P sx (by omega) (fun b=> v (vertical P lo (by omega) b))
    rw [yesbit t];omega
  next =>
    split
    next e =>
      obtain ⟨u,v⟩ := w.resolve_right (by omega)
      have p := label_order P xn
      have q := mono P xn lo hi (by decide)
      have t := final D sx (by omega) (vertical P hi (by omega) v)
      rw [yesbit t];omega
    next =>
      have l : Live P (key P x i) x := by
        refine ⟨sx,?_⟩
        rcases w with ⟨t,u⟩|⟨t,u⟩
        · exact higher_slot P xn lo hi t.symm u
        exact lower_slot P xn lo hi t.symm u
      rw [yesbit l];omega

end
end PrefixETV.Terminal.Turn.Chord.DoubleSlice

namespace PrefixETV.Terminal.Turn.Chord.DoubleSlice
noncomputable section
open Classical
variable {z : Sign} {N k x y w a b c d e r i j u v l h n : Nat}
variable {P : Board z N k 3}

theorem partial_sum (f : Nat → Nat) (le : x≤y) :
    sumN x f ≤ sumN y f := by
  induction y with
  | zero => rw [show x=0 by omega];omega
  | succ y ih =>
    by_cases e : x=y+1
    · rw [e];omega
    rw [sumN];have := ih (by omega);omega

theorem pass (f : Nat → Nat) (le : x≤y) (v : 1≤f y) :
    sumN (x+1) f+1 ≤ sumN (y+1) f + bit (x=y) := by
  by_cases q : x=y
  · rw [q,yesbit (Eq.refl y)];omega
  have e := partial_sum (x:=x+1) (y:=y) f (by omega)
  have d : sumN (y+1) f=sumN y f+f y := rfl
  omega

theorem entry_global (D : Law P) (sx : Keep P x) :
    3≤sumN (k+1) (entry P x)+due P x := by
  have a := enter D sx (by decide : 1≤1) (by decide)
  have b := enter D sx (by decide : 1≤2) (by decide)
  have c := enter D sx (by decide : 1≤3) (by decide)
  have u := key_order P sx.1 (by decide : 1≤1) (by decide : 1≤2) (by decide)
  have v := key_order P sx.1 (by decide : 1≤2) (by decide : 2≤3) (by decide)
  have j := pass _ u b.2
  have l := pass _ v c.2
  have z := partial_sum (x:=key P x 3+1) (y:=k+1) (entry P x) (by omega)
  have t : 1≤sumN (key P x 1+1) (entry P x) := by rw [sumN];omega
  have := rebate sx
  omega

theorem entries (D : Law P) (sx : Keep P x) :
    3≤bit (small P (cut k) x)+bit (large P (cut k+2) x)+
         rows (k-1) (fun r=>bit (Live P r x))+due P x := by
  have t := entry_global D sx
  have sk := D.size
  rw [sumN] at t
  have e : sumN (k-1+1) (entry P x)=entry P x 0+rows (k-1) (fun i=>entry P x i) :=
    Slice.sum_head _ _
  have eq : sumN (k-1+1) (entry P x)=sumN k (entry P x) := congrArg (fun i => sumN i (entry P x)) (by omega : k-1+1=k)
  have A : rows (k-1) (fun i=>entry P x i)≤rows (k-1) (fun i=>bit (Live P i x)) := by
    apply rle;intro i a b
    rw [entry,if_neg (by omega),if_neg (by omega)];omega
  have B : entry P x 0=bit (small P (cut k) x) := by rw [entry,if_pos rfl]
  have C : entry P x k=bit (large P (cut k+2) x) := by rw [entry,if_neg (by omega),if_pos rfl]
  omega

theorem total_live (D : Law P) :
    sumN N (fun x=> rows (k-1) (fun r=>bit (Live P r x))) ≤ (k-1)*limit k := by
  rw [exchange,←rconst]
  apply rle
  intro i lo hi
  rw [pick_count]
  exact per_slice D lo (by have := D.size;omega)

theorem total_border (D : Law P) :
    sumN N (fun x=>bit (small P (cut k) x))+sumN N (fun x=>bit (large P (cut k+2) x)) ≤
      (k-1)*(k-1)/4 := by
  rw [pick_count,pick_count]
  have a := small_size P (cut k)
  have b := large_size P (cut k+2)
  have c := tally k D.size
  change box 2 (cut k) + box 2 (k-(cut k+2)) + 2*box 1 k = _ at c
  rw [Slice.onebox] at c
  change _≤box 2 (cut k) at a
  change _≤box 2 (k-(cut k+2)) at b
  omega

def bound (k : Nat) := (k-1)*(k-1)/4+(k-1)*limit k+k*k+k

theorem aggregate (D : Law P) :
    3*(pick N (Keep P)).length ≤ bound k := by
  have h := sumLe (n:=N) (f:=fun x=>bit (Keep P x)+bit (Keep P x)+bit (Keep P x))
      (g:=fun x=>bit (small P (cut k) x)+bit (large P (cut k+2) x)+
         rows (k-1) (fun r=>bit (Live P r x))+due P x) (by
    intro x _
    dsimp only
    by_cases q : Keep P x
    · rw [yesbit q];exact entries D q
    rw [nobit q];omega)
  simp only [sumAdd] at h
  rw [←pick_count]
  have := total_border D
  have := total_live D
  have := rebate_total D
  unfold bound
  omega


end
end PrefixETV.Terminal.Turn.Chord.DoubleSlice

namespace PrefixETV.Terminal.Turn.Chord.DoubleSlice
noncomputable section
open Classical
variable {z : Sign} {N k x y w a b c d e r i j u v l h n : Nat}
variable {P : Board z N k 3}

open Slice
variable {L : List Row} {s : Nat}
def Hook (L : List Row) (f : Row) :=
  ∃ g∈L, ∃ h∈L, g 1=f 1 ∧ f 2<g 2 ∧ h 2=g 2 ∧ g 1<h 1 ∧ h 1≤f 2

theorem rectangle (ls : l≤s) (sr : s≤r)
    (nd : L.Pairwise (Diff 2))
    (range : ∀ f∈L, l<f 1 ∧ f 1≤s ∧ s<f 2 ∧ f 2≤r)
    (avoid : ∀ f∈L, ¬ Hook L f) :
    L.length ≤ r-l := by
  let A := stay L 2 1 true
  let B := stay A 1 2 true
  have subA : ∀ f∈A, f∈L := fun _ h => (keep.mp h).1
  have aa : A.Pairwise (Diff 2) := pair nd
  have q1 : L.length ≤ A.length + (r-s) :=
    Slice.short (Or.inr ⟨rfl,rfl⟩) nd (fun f h => by have := range f h;omega)
  have q2 : A.length ≤ B.length + (s-l) :=
    Slice.short (Or.inl ⟨rfl,rfl⟩) aa (fun f h => by have := range f (subA _ h);omega)
  have zero : B.length=0 := by
    apply Classical.byContradiction;intro pos
    obtain ⟨f,hf⟩ := List.exists_mem_of_ne_nil B (show B≠[] by intro e;rw [e] at pos;simp at pos)
    obtain ⟨fa,g,hg,ga,gb⟩ := keep.mp hf
    obtain ⟨_,h,hh,ha,hb⟩ := keep.mp hg
    have := range h hh
    have := range f (subA _ fa)
    exact avoid f (subA _ fa) ⟨g,subA _ hg,h,hh,ga,gb,ha,hb,by omega⟩
  omega

theorem restrict_hook {M : List Row} (avoid : ∀ f∈L, ¬ Hook L f) (sub : ∀ f∈M, f∈L) :
    ∀ f∈M, ¬ Hook M f := by
  rintro f v ⟨g,w,h,u,a,b,c,d,e⟩
  exact avoid f (sub _ v) ⟨g,sub _ w,h,sub _ u,a,b,c,d,e⟩

theorem dyadic (nd : L.Pairwise (Diff 2))
    (all : ∀ f∈L, l<f 1 ∧ f 1≤f 2 ∧ f 2≤r)
    (avoid : ∀ f∈L, ¬ Hook L f)
    (lr : l≤r) (rn : r-l≤2^n) : L.length ≤ (r-l)*(n+1) := by
  induction n generalizing L l r with
  | zero =>
    have a := count_line (l:=l) (r:=r) (p:=fun f => f 1) nd
      (fun f hf => by have := all f hf;dsimp only; omega) (by
      intro f hf g hg ne
      have := all f hf
      have := all g hg
      dsimp only
      obtain ⟨b,pb,bd,bad⟩ := ne
      have e : b=1 ∨ b=2 := by omega
      rcases e with rfl|rfl <;> omega)
    simpa using a
  | succ n ih =>
    let s := l + (r-l)/2
    have ls : l≤s := by unfold s;omega
    have sr : s≤r := by unfold s;omega
    rw [Nat.pow_succ] at rn
    let A := takeIf L (fun f => f 2≤s)
    let B := takeIf L (fun f => ¬f 2≤s)
    let C := takeIf B (fun f => f 1≤s)
    let D := takeIf B (fun f => ¬f 1≤s)
    have len : A.length+B.length=L.length := splitLen L (fun f => f 2≤s)
    have len' : C.length+D.length=B.length := splitLen B (fun f => f 1≤s)
    have nb : B.Pairwise (Diff 2) := pair nd
    have a : A.length ≤ (s-l)*(n+1) := by
      apply ih (pair nd) _ (restrict_hook avoid (fun _ f => (Terminal.member.mp f).1)) ls (by unfold s;omega)
      intro f hf
      have := all f (Terminal.member.mp hf).1
      exact ⟨this.1,this.2.1,(Terminal.member.mp hf).2⟩
    have dd : D.length ≤ (r-s)*(n+1) := by
      apply ih (pair nb) _ (restrict_hook avoid (fun _ f => (Terminal.member.mp (Terminal.member.mp f).1).1))
        sr (by unfold s;omega)
      intro f hf
      obtain ⟨b,ps⟩ := Terminal.member.mp hf
      exact ⟨by omega,(all f (Terminal.member.mp b).1).2⟩
    have cc : C.length≤r-l := by
      apply rectangle ls sr (pair nb) _ (restrict_hook avoid (fun _ f => (Terminal.member.mp (Terminal.member.mp f).1).1))
      intro f hf
      obtain ⟨b,ps⟩ := Terminal.member.mp hf
      obtain ⟨x,y⟩ := Terminal.member.mp b
      have := all f x
      omega
    have e : (r-l)*(n+1+1)=(s-l)*(n+1)+(r-s)*(n+1)+(r-l) := by
      rw [← Nat.add_mul,show s-l+(r-s)=r-l by omega,Nat.mul_succ]
    rw [e];omega

end
end PrefixETV.Terminal.Turn.Chord.DoubleSlice

namespace PrefixETV.Terminal.Turn.Chord.DoubleSlice
noncomputable section
open Classical
variable {z : Sign} {N k x y w a b c d e r i j u v l h n : Nat}
variable {P : Board z N k 3}

variable {A L : Nat → Nat} {R : Nat → Prop}

structure Sparse (N k : Nat) (A L : Nat → Nat) (R : Nat → Prop) : Prop where
  ord : ∀ x, x<N → R x → 1≤A x ∧ A x≤L x ∧ L x≤k
  inj : ∀ x y, x<N → y<N → R x → R y → A x=A y → L x=L y → x=y
  avoid : ∀ x r s, x<N → r<N → s<N → R x → R r → R s → A r=A x →
    L x<L r → L r<k → L s=L r → A x<A s → A s+2≤L x → False

def Narrow (k : Nat) (A L : Nat → Nat) (R : Nat → Prop) (x : Nat) :=
  R x ∧ A x+2≤L x ∧ L x<k

theorem thin (H : Sparse N k A L R) (kn : k≤2^n) :
    sumN N (fun x=>bit (Narrow k A L R x))≤k*(n+1) := by
  let T := pick N (Narrow k A L R)
  let W := fun (x i : Nat) => if i=1 then A x else L x-2
  let M := T.map W
  have ok : ∀ x∈T, x<N ∧ R x ∧ 1≤A x ∧ A x+2≤L x ∧ L x<k := by
    intro x t
    obtain ⟨xn,xr,lo,hi⟩ := picked.mp t
    exact ⟨xn,xr,(H.ord x xn xr).1,lo,hi⟩
  have nd : M.Pairwise (Diff 2) := by
    apply List.pairwise_map.mpr
    have a : T.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    apply a.imp_of_mem
    intro x y u v xy
    have i := ok x u
    have j := ok y v
    by_cases eq : A x=A y
    · have ne := H.inj x y i.1 j.1 i.2.1 j.2.1 eq
      refine ⟨2,by decide,by decide,?_⟩
      simp only [W,show (2:Nat)≠1 by decide,if_false];omega
    exact ⟨1,by decide,by decide,by simpa [W] using eq⟩
  have all : ∀ f∈M, 0<f 1 ∧ f 1≤f 2 ∧ f 2≤k := by
    intro f hf
    obtain ⟨x,xx,rfl⟩ := List.mem_map.mp hf
    have := ok x xx
    simp [W];omega
  have avoid : ∀ f∈M, ¬ Hook M f := by
    rintro f hf ⟨g,hg,h,hh,a,b,c,d,e⟩
    obtain ⟨x,xx,rfl⟩ := List.mem_map.mp hf
    obtain ⟨r,rr,rfl⟩ := List.mem_map.mp hg
    obtain ⟨s,ss,rfl⟩ := List.mem_map.mp hh
    have i := ok x xx
    have j := ok r rr
    have m := ok s ss
    simp [W] at a b c d e
    apply H.avoid x r s i.1 j.1 m.1 i.2.1 j.2.1 m.2.1 <;> omega
  have a := dyadic nd all avoid (by omega) (n:=n) (by omega)
  rw [pick_count]
  simpa only [M,List.length_map,Nat.sub_zero] using a

theorem thread (H : Sparse N k A L R) (S : Nat → Prop)
    (lock : ∀ x y, R x → R y → S x → S y → A x=A y → L x=L y) :
    sumN N (fun x=>bit (R x ∧ S x))≤k := by
  rw [pick_count]
  have a := Chord.size (N:=N) (fun x => R x ∧ S x) (fun x _ => A x) 1 k (by
    intro x xn h
    have := H.ord x xn h.1
    exact ⟨fun _ _ _ => by exact (show 1≤A x ∧ A x≤k by omega),fun _ _ _ _ _ => Nat.le_refl _⟩)
    (by
      intro x y xy yn p q
      refine ⟨1,by decide,by decide,?_⟩
      intro eq
      have e := H.inj x y (by omega) yn p.1 q.1 eq (lock x y p.1 q.1 p.2 q.2 eq)
      omega)
  rwa [Slice.onebox] at a

theorem sheet (H : Sparse N k A L R) (kn : k≤2^n) :
    sumN N (fun x=>bit (R x))≤k*(n+4) := by
  have e := sumLe (n:=N) (f:=fun x=>bit (R x))
    (g:=fun x=>bit (Narrow k A L R x)+bit (R x ∧ L x=k)+bit (R x ∧ L x=A x)+
       bit (R x ∧ L x=A x+1)) (by
      intro x xn
      dsimp only
      by_cases p : R x
      · have := H.ord x xn p
        rw [yesbit p]
        by_cases t : L x=k
        · rw [yesbit (And.intro p t)];omega
        by_cases t' : L x=A x
        · rw [yesbit (And.intro p t')];omega
        by_cases t'' : L x=A x+1
        · rw [yesbit (And.intro p t'')];omega
        rw [yesbit (show Narrow k A L R x from ⟨p,by omega,by omega⟩)];omega
      rw [nobit p];omega)
  simp only [sumAdd] at e
  have := thin H kn
  have bb := thread H (fun x=>L x=k) (by intros;omega)
  dsimp only at bb
  have bb := thread H (fun x=>L x=A x) (by intros;omega)
  dsimp only at bb
  have bb := thread H (fun x=>L x=A x+1) (by intros;omega)
  dsimp only at bb
  rw [show n+4=n+1+1+1+1 by omega,Nat.mul_succ,Nat.mul_succ,Nat.mul_succ]
  omega

end
end PrefixETV.Terminal.Turn.Chord.DoubleSlice

namespace PrefixETV.Terminal.Turn.Chord.DoubleSlice
noncomputable section
open Classical
variable {z : Sign} {N k x y w a b c d e r i j u v l h n : Nat}
variable {P : Board z N k 3}

def west (P : Board z N k 3) (d x : Nat) := P.t x 1=d ∧ ¬Forward P x
def east (P : Board z N k 3) (e x : Nat) := P.t x 3=e ∧ ¬Backward P x

theorem west_le (P : Board z N k 3) (d : Nat) (kn : k≤2^n) :
    sumN N (fun x=>bit (west P d x))≤k*(n+4) := by
  apply sheet (A:=fun x=>P.t x 2) (L:=fun x=>P.t x 3) _ kn
  constructor
  · intro x xn _
    have := label_order P xn
    omega
  · rintro x y xn yn ⟨a,_⟩ ⟨b,_⟩ u v
    exact labels P xn yn (a.trans b.symm) u v
  · rintro x r s xn rn sn ⟨a,h⟩ ⟨b,_⟩ ⟨c,_⟩ i j l m p q
    exact h ⟨r,s,rn,sn,b.trans a.symm,i,j,l,c.trans a.symm,m,p,q⟩

theorem east_le (P : Board z N k 3) (e : Nat) (kn : k≤2^n) :
    sumN N (fun x=>bit (east P e x))≤k*(n+4) := by
  apply sheet (A:=fun x=>k+1-P.t x 2) (L:=fun x=>k+1-P.t x 1) _ kn
  constructor
  · intro x xn _
    have := label_order P xn
    omega
  · rintro x y xn yn ⟨a,_⟩ ⟨b,_⟩ u v
    have := label_order P xn
    have := label_order P yn

    exact labels P xn yn (by omega) (by omega) (a.trans b.symm)
  · rintro x r s xn rn sn ⟨a,h⟩ ⟨b,_⟩ ⟨c,_⟩ i j l m p q
    have := label_order P xn
    have := label_order P rn
    have := label_order P sn

    apply h
    refine ⟨r,s,rn,sn,b.trans a.symm,?_,?_,?_,c.trans a.symm,?_,?_,?_⟩ <;> omega

theorem all_le (P : Board z N k 3) (kn : k≤2^n) :
    N≤(pick N (Keep P)).length+4*(k*(n+4)) := by
  have m := sumLe (n:=N) (f:=fun _=>1) (g:=fun x=>
    bit (Keep P x)+bit (west P 1 x)+bit (west P 2 x)+bit (east P k x)+bit (east P (k-1) x)) (by
      intro x xn
      dsimp only
      have := label_order P xn
      by_cases u : P.t x 1≤2 → Forward P x
      · by_cases v : k≤P.t x 3+1 → Backward P x
        · rw [yesbit (show Keep P x from ⟨xn,u,v⟩)];omega
        have hi : k≤P.t x 3+1 := Classical.byContradiction (fun h => v (fun j => (h j).elim))
        have bad : ¬ Backward P x := fun h => v (fun _=>h)
        by_cases eq : P.t x 3=k
        · rw [yesbit (show east P k x from ⟨eq,bad⟩)];omega
        rw [yesbit (show east P (k-1) x from ⟨by omega,bad⟩)];omega
      have lo : P.t x 1≤2 := Classical.byContradiction (fun h => u (fun j => (h j).elim))
      have bad : ¬ Forward P x := fun h => u (fun _=>h)
      by_cases eq : P.t x 1=1
      · rw [yesbit (show west P 1 x from ⟨eq,bad⟩)];omega
      rw [yesbit (show west P 2 x from ⟨by omega,bad⟩)];omega)
  simp only [sumAdd,sumConst,Nat.mul_one] at m
  rw [←pick_count]
  have := west_le P 1 kn
  have := west_le P 2 kn
  have := east_le P k kn
  have := east_le P (k-1) kn
  omega

theorem double_slice (four : Four z N) (sk : 4≤k)
    (cup : Short z 0 N (k-1)) (cap : Short (flip z) 0 N 3)
    (ch : Separate z N (k-1) 2) (ap : Separate z N (k-2) 3) (kn : k≤2^n) :
    3*N≤bound k+12*(k*(n+4)) := by
  have h := aggregate (law_make four sk cup cap ch ap)
  have g := all_le (make four (by omega : 3≤k) (by decide : 2≤3) cup cap) kn
  omega

#print axioms double_slice

end
end PrefixETV.Terminal.Turn.Chord.DoubleSlice

