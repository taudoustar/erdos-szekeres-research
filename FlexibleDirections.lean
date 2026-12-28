import TwoDirections
/-!
# Choosing new directions at a subtree

Lean 4.24.0, Std. See 递归中重选方向.md.
The counting assumptions are the measurements and split certificates in TwoDirections.
The last sections check the numerical recurrences of the extremal example and the
six-point obstruction to cutting in horizontal order. The planar realization and
the lower bound for arbitrary decomposition trees are in the note.
-/

/- One model for both axes -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}

variable {P L R : Frame} {v' : Int}

def cornerFrame (m : Nat) (x y : Int) : Frame :=
  ⟨C m x y, min (↑m) (x+y), x,x,y,y,x,0,y,0⟩

theorem corner_sane (hx : 0≤x) (hy : 0≤y) (xm : x≤m) (ym : y≤m) :
    Sane (cornerFrame m x y) := by
  unfold cornerFrame
  constructor <;> dsimp only <;> omega

theorem split_C (hx : 1≤x) (hy : 1≤y) (xm : x≤m) :
    ∃ j : Int, 0≤j ∧ j<y ∧ x-1+j<min (↑m) (x+y) ∧
      C m x y = C m (x-1) y + C m x j := by
  by_cases z : x+y≤m
  · exact ⟨y-1,by omega,by omega,by omega,C_Pascal hx hy z⟩
  refine ⟨↑m-x,by omega,by omega,by omega,?_⟩
  rw [C_wide (by omega),C_wide (by omega),C_wide (by omega)]
  have t := B_pair (m:=m) (p:=x-1) (q:=↑m-x) (by omega)
  omega

theorem diagonal_inside (w : Sane L) (h : Bounds L m i i j j i 0 j 0)
    (ix : i≤x) (jy : j≤y) : Inside L (cornerFrame m x y) := by
  have f := w.lk
  cases h
  unfold cornerFrame
  constructor <;> dsimp only <;> omega

theorem diagonal_join (s : Sane L) (r : Sane R)
    (u : Bounds L m (x-1) (x-1) y y (x-1) 0 y 0) (v : Bounds R m x x j j x 0 j 0)
    (jy : j<y) (e : x-1+j<min (↑m) (x+y)) (z : C m x y=L.size+R.size) :
    Branch L R (cornerFrame m x y) := by
  have a := diagonal_inside (x:=x) s u (by omega) (Int.le_refl y)
  have b := diagonal_inside (y:=y) r v (Int.le_refl x) (by omega)
  have f := u.hl
  have g := u.ha
  have h := u.hd
  have k := v.hk
  have l := v.hb
  have n := v.hc
  refine ⟨z,a,b,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [cornerFrame] <;> omega

end Rotation.Axes


/- A lower bound on the score -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}

variable {P L R : Frame} {v' : Int}

/-- Synthetic records for the fixed-projection extremal construction.
    The dimension and all actual measurements are bounded, even
    when one of the two chain bounds is zero. -/
theorem diagonal (hx : 0≤x) (hy : 0≤y) (xm : x≤m) (ym : y≤m) :
    ∃ P : Frame, Two P ∧ P.size=C m x y ∧ Bounds P m x x y y x 0 y 0 := by
  suffices ∀ n : Nat, ∀ s t : Int, 0≤s → 0≤t → s≤m → t≤m → s+t<n →
      ∃ P : Frame, Two P ∧ P.size=C m s t ∧ Bounds P m s s t t s 0 t 0 from
    this (x+y+1).toNat x y hx hy xm ym (by omega)
  intro n
  induction n with
  | zero => intros;omega
  | succ n ih =>
    intro i j h g u v p
    by_cases f : i=0 ∨ j=0
    · refine ⟨leaf,Two.one,?_,?_⟩
      · change 1=G m i j 0
        rcases f with f|f
        · rw [f,G_inner g (Int.le_refl _),B_zero]
        · rw [f,G_other h (Int.le_refl _),B_zero]
      · unfold leaf;constructor <;> dsimp only <;> omega
    obtain ⟨z,z0,zj,w,j1⟩ := split_C (x:=i) (y:=j) (by omega) (by omega) u
    obtain ⟨L,l1,l2,l3⟩ := ih (i-1) j (by omega) g (by omega) v (by omega)
    obtain ⟨R,r1,r2,r3⟩ := ih i z h z0 u (by omega) (by omega)
    refine ⟨cornerFrame m i j, Two.join l1 r1 (corner_sane h g u v) ?_,rfl,?_⟩
    · exact diagonal_join l1.sane r1.sane l3 r3 zj w (by rw [l2,r2,j1])
    · unfold cornerFrame;constructor <;> dsimp only <;> omega

theorem Q_floor (w : Reg m l p k q a b c d)
    (x0 : 0≤x) (y0 : 0≤y) (xm : x≤m) (ym : y≤m)
    (xl : x≤l) (xp : x≤p) (xa : x≤a)
    (yk : y≤k) (yq : y≤q) (yc : y≤c) (b0 : 0≤b) (d0 : 0≤d) :
    C m x y ≤ Q m l p k q a b c d := by
  obtain ⟨P,t,f,h⟩ := diagonal x0 y0 xm ym
  rw [← f]
  apply t.bound w
  cases h;constructor <;> omega

theorem C_dim (h : n≤m) : C n x y ≤ C m x y := by
  induction m with
  | zero => rw [show n=0 by omega];omega
  | succ m ih =>
    by_cases z : n=m+1
    · rw [z];omega
    exact Int.le_trans (ih (by omega)) (G_dim (Int.le_refl 0))

end Rotation.Axes


/- Changing measurements -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}

variable {P L R : Frame} {v' : Int}

/-- The sum of the binomial coefficients in the range m-k through l. -/
theorem Works.fixed (f : Works P) (w : Sane P) (v : P.dim≤m)
    (hl : P.l≤l) (hk : P.k≤k) (e : m≤l+k) :
    P.size≤B m l+B m k-T m := by
  obtain ⟨r,h0,h1,h2,a,b,c,d⟩ := loose P m l k
  have l0 := Int.le_trans w.l0 hl
  have k0 := Int.le_trans w.k0 hk
  have t : Reg m l m k m r r r r := by constructor <;> omega
  have s := f t ⟨v,hl,Int.le_trans w.ph v,hk,Int.le_trans w.qh v,a,b,c,d⟩
  unfold Q at s
  rw [G_big (by omega),G_symm (p:=m) (l:=k),G_big (p:=k) (by omega),
    G_symm (p:=m) (l:=l),G_big (p:=l) (by omega),B_all (Int.le_refl _)] at s
  omega

theorem Works.price (f : Works P) (w : Sane P) :
    P.size≤C P.dim.toNat P.l P.k := by
  have z := w.l0
  have y := w.lh
  have e := w.lk
  have d : P.dim.toNat≤P.l+P.k := by omega
  rw [C_wide d]
  exact f.fixed w (by omega) (Int.le_refl _) (Int.le_refl _) d

/-- A single pair of opposite sectors can pay for the entire set. -/
theorem restore (s : Sane P) (x0 : 0≤x) (y0 : 0≤y)
    (xl : x≤P.l) (xp : x≤P.p) (xa : x≤P.a)
    (yk : y≤P.k) (yq : y≤P.q) (yc : y≤P.c)
    (e : P.size≤C P.dim.toNat x y) : Works P := by
  intro m l p k q a b c d w h
  have v := h.dim
  have t := Int.le_trans e (C_dim (m:=m) (by omega))
  have xm := Int.le_trans (Int.le_trans xl s.lh) v
  have ym := Int.le_trans (Int.le_trans yk s.kh) v
  exact Int.le_trans t (Q_floor w x0 y0 xm ym (Int.le_trans xl h.hl)
    (Int.le_trans xp h.hp) (Int.le_trans xa h.ha) (Int.le_trans yk h.hk)
    (Int.le_trans yq h.hq) (Int.le_trans yc h.hc)
    (Int.le_trans s.b0 h.hb) (Int.le_trans s.d0 h.hd))

theorem Works.replace (g : Works R) (r : Sane R) (s : Sane P)
    (z : P.size≤R.size) (v : R.dim≤P.dim)
    (xl : R.l≤P.l) (xp : R.l≤P.p) (xa : R.l≤P.a)
    (yk : R.k≤P.k) (yq : R.k≤P.q) (yc : R.k≤P.c) : Works P := by
  exact restore s r.l0 r.k0 xl xp xa yk yq yc
    (Int.le_trans z (Int.le_trans (g.price r) (C_dim (by omega))))

theorem Works.dominate (f : Works R) (h : Inside R P) (z : P.size≤R.size) : Works P :=
  fun s w => Int.le_trans z (f s (h.sub w))

theorem Works.turn (f : Works P) : Works P.turn := by
  intro m l p k q a b c d w h
  rw [Axes.turn,Axes.half]
  exact f w.turn.turn.turn h.turn.turn.turn

theorem Works.mirror (f : Works P) : Works P.mirror := by
  intro m l p k q a b c d w h
  rw [Axes.mirror]
  exact f w.mirror h.mirror

end Rotation.Axes


/- Recursion with local changes of axes -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}

variable {P L R : Frame} {v' : Int}

/-- A direction may be replaced locally.  In a reopen step the
    previous directions need only to share two longest chains.
    The critical interleaving case still uses the Through certificate. -/
inductive Flexible : Frame → Prop
| base {P : Frame} : Two P → Flexible P
| turn {P : Frame} : Flexible P → Flexible P.turn
| mirror {P : Frame} : Flexible P → Flexible P.mirror
| join {L R P : Frame} : Flexible L → Flexible R → Sane P →
    Branch L R P → Flexible P
| compare {R P : Frame} : Flexible R → Sane P → Inside R P →
    P.size≤R.size → Flexible P
| reopen {R P : Frame} : Flexible R → Sane P → P.size≤R.size → R.dim≤P.dim →
    R.l≤P.l → R.l≤P.p → R.l≤P.a → R.k≤P.k → R.k≤P.q → R.k≤P.c → Flexible P

theorem Flexible.correct (f : Flexible P) : Sane P ∧ Works P := by
  induction f with
  | base g => exact ⟨g.sane,g.bound⟩
  | turn _ i => exact ⟨i.1.turn,Works.turn i.2⟩
  | mirror _ i => exact ⟨i.1.mirror,Works.mirror i.2⟩
  | join _ _ s b g h => exact ⟨s,b.combine g.1 h.1 g.2 h.2⟩
  | compare _ s h z i => exact ⟨s,Works.dominate i.2 h z⟩
  | reopen _ s z v a b c d e g i =>
    exact ⟨s,Works.replace i.2 i.1 s z v a b c d e g⟩

theorem Flexible.sane (f : Flexible P) : Sane P := f.correct.1

theorem Flexible.bound (f : Flexible P) : Works P := f.correct.2

theorem Flexible.price (f : Flexible P) : P.size≤C P.dim.toNat P.l P.k :=
  Works.price f.bound f.sane

theorem Flexible.fixed (f : Flexible P) (v : P.dim≤m)
    (hl : P.l≤l) (hk : P.k≤k) (e : m≤l+k) :
    P.size≤B m l+B m k-T m :=
  Works.fixed f.bound f.sane v hl hk e

theorem Flexible.es (f : Flexible P) (v : P.dim≤m) : P.size≤2^m := by
  have s := f.fixed v (Int.le_trans f.sane.lh v) (Int.le_trans f.sane.kh v) (by omega)
  rw [B_all (Int.le_refl _)] at s
  unfold T at s
  omega

end Rotation.Axes

/- Accounting for the six children -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}

variable {P L R : Frame} {v' : Int}

/-- Values contributed by the six children. The strict increase of the
    inter-group slopes along a cup allows more than one point only in
    the final group. For a cap it is the initial group. -/
theorem price_six (hp : 2≤p) (hq : 2≤q) :
    path p q =
        path p (q-2) + 2*path (p-1) (q-2) + 2*path (p-2) (q-1) + path (p-2) q := by
  have t := path_split (s:=p) (t:=q) (by omega)
  have x := path_split (s:=p-1) (t:=q) (by omega)
  have y := path_split (s:=p) (t:=q-1) (by omega)
  have u := path_split (s:=p-1) (t:=q-1) (by omega)
  rw [show p-1-1=p-2 by omega] at x u
  rw [show q-1-1=q-2 by omega] at y u
  omega

theorem price_layer (e : p+q=m) : path p q=B m p-B m (p-1) := by
  unfold path
  rw [show (p+q).toNat=m by omega,F_opp (by omega)]
  have := B_pair (m:=m) (p:=p-1) (q:=q) (by omega)
  omega

/-- Sum the first n+1 entries of row m. -/
def rowSum (m : Nat) : Nat → Int
  | 0 => path 0 m
  | n+1 => rowSum m n + path (↑(n+1:Nat)) (↑m-↑(n+1:Nat))

theorem rowSum_B : rowSum m n=B m n := by
  induction n with
  | zero => rw [rowSum,Int.natCast_zero,path_l0 (by omega),B_zero]
  | succ n ih =>
    rw [rowSum,ih,price_layer (m:=m) (by omega),show ↑(n+1:Nat)-1=(n:Int) by omega]
    omega

theorem full_size : rowSum m m=2^m := by
  rw [rowSum_B,B_all (by omega)];rfl

end Rotation.Axes


/- Counting the required projections -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}

variable {P L R : Frame} {v' : Int}

/-- Number of expanded six-way vertices. Values outside the first
    quadrant are taken as zero. -/
structure Recurs (F : Int → Int → Int) : Prop where
  empty : ∀ {x y : Int}, x<2 ∨ y<2 → F x y=0
  step : ∀ {x y : Int}, 2≤x → 2≤y →
    F x y=1+F x (y-2)+2*F (x-1) (y-2)+2*F (x-2) (y-1)+F (x-2) y

def line (F : Int → Int → Int) (x y : Int) : Nat → Int
  | 0 => 0
  | n+1 => F x y+line F (x+1) (y-1) n

def diag (F : Int → Int → Int) (n : Nat) := line F 0 n (n+1)

variable {F : Int → Int → Int}

theorem line_end : line F x y (n+1)=line F x y n+F (x+n) (y-n) := by
  induction n generalizing x y with
  | zero => simp [line]
  | succ n ih =>
    change F x y+line F (x+1) (y-1) (n+1)=
      F x y + line F (x+1) (y-1) n+F (x+↑(n+1:Nat)) (y-↑(n+1:Nat))
    rw [ih (x:=x+1) (y:=y-1),
        show x+1+↑n=x+↑(n+1:Nat) by omega,show y-1-↑n=y-↑(n+1:Nat) by omega]
    omega

theorem line_drop (f : Recurs F) (g : y<↑n+2) :
    line F x y (n+1)=line F x y n := by
  rw [line_end,f.empty (by omega),Int.add_zero]

theorem line_skip (f : Recurs F) (g : x<2) :
    line F x y (n+1)=line F (x+1) (y-1) n := by
  rw [line,f.empty (by omega),Int.zero_add]

theorem line_step (f : Recurs F) (h : 2≤x) (g : ↑n+1≤y) :
    line F x y n=↑n+line F x (y-2) n + 2*line F (x-1) (y-2) n +
      2*line F (x-2) (y-1) n+line F (x-2) y n := by
  induction n generalizing x y with
  | zero => simp [line]
  | succ n ih =>
    simp only [line]
    have q := ih (x:=x+1) (y:=y-1) (by omega) (by omega)
    rw [show y-1-2=y-2-1 by omega,show x+1-1=x-1+1 by omega,
      show x+1-2=x-2+1 by omega] at q
    have z := f.step h (y:=y) (by omega)
    omega

end Rotation.Axes


/- Summing over the layers -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}

variable {P L R : Frame} {v' : Int}
variable {F : Int → Int → Int}

theorem diag_step (f : Recurs F) :
    diag F (n+4)=↑n+1+2*diag F (n+2)+4*diag F (n+1) := by
  have x : diag F (n+4)=line F 2 (↑n+2) (n+1) := by
    rw [diag,line_skip f (by omega),line_skip f (by omega),
        line_drop f (by omega),line_drop f (by omega),
        show ↑(n+4:Nat)-1-1=↑n+(2:Int) by omega]
    rfl
  have y : diag F (n+2)=line F 2 (↑n) (n+1) := by
    rw [diag,line_skip f (by omega),line_skip f (by omega),
        show ↑(n+2:Nat)-1-1=(n:Int) by omega]
    rfl
  have z : diag F (n+2)=line F 0 (↑n+2) (n+1) := by
    rw [diag,line_drop f (by omega),line_drop f (by omega),
        show ↑(n+2:Nat)=↑n+(2:Int) by omega]
  have a : diag F (n+1)=line F 1 (↑n) (n+1) := by
    rw [diag,line_skip f (by omega),show ↑(n+1:Nat)-1=(n:Int) by omega]
    rfl
  have b : diag F (n+1)=line F 0 (↑n+1) (n+1) := by
    rw [diag,line_drop f (by omega),Int.natCast_succ]
  have w := line_step (x:=2) (y:=↑n+2) (n:=n+1) f (by omega) (by omega)
  rw [show ↑n+(2:Int)-2=(n:Int) by omega,show ↑n+(2:Int)-1=↑n+1 by omega,
      show (2:Int)-2=0 by omega,show (2:Int)-1=1 by omega] at w
  omega

theorem diag_base (f : Recurs F) :
    diag F 0=0 ∧ diag F 1=0 ∧ diag F 2=0 ∧ diag F 3=0 := by
  have h3 : ∀ a b : Int, a+b<4 → F a b=0 := by
    intro a b e;exact f.empty (by omega)
  simp only [diag,line]
  repeat rw [h3 _ _ (by omega)]
  omega

end Rotation.Axes


/- Exact remainder term -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}

variable {P L R : Frame} {v' : Int}
variable {F : Int → Int → Int}

def errorTerm (F : Int → Int → Int) (n : Nat) : Int :=
  50*diag F n-5*T n+10*↑n+2

theorem error_init (f : Recurs F) :
    errorTerm F 0= -3 ∧ errorTerm F 1=2 ∧ errorTerm F 2=2 ∧ errorTerm F 3= -8 := by
  obtain ⟨x,y,z,w⟩ := diag_base f
  simp only [errorTerm,x,y,z,w,T]
  decide

theorem error_step (f : Recurs F) :
    errorTerm F (n+4)=2*errorTerm F (n+2)+4*errorTerm F (n+1) := by
  have h := diag_step (n:=n) f
  have x := T_step (m:=n+1)
  have y := T_step (m:=n+2)
  have z := T_step (m:=n+3)
  change T (n+2)=T (n+1)+T (n+1) at x
  change T (n+3)=T (n+2)+T (n+2) at y
  change T (n+4)=T (n+3)+T (n+3) at z
  unfold errorTerm
  omega

theorem error_reduce (f : Recurs F) :
    errorTerm F (n+2)+2*errorTerm F (n+1)+2*errorTerm F n=0 := by
  induction n with
  | zero =>
    change errorTerm F 2+2*errorTerm F 1+2*errorTerm F 0=0
    have := error_init f;omega
  | succ n ih =>
    cases n with
    | zero =>
      change errorTerm F 3+2*errorTerm F 2+2*errorTerm F 1=0
      have := error_init f;omega
    | succ n =>
      change errorTerm F (n+3)+2*errorTerm F (n+2)+2*errorTerm F (n+1)=0 at ih
      change errorTerm F (n+4)+2*errorTerm F (n+3)+2*errorTerm F (n+2)=0
      have t := error_step (n:=n) f
      omega

theorem error_cycle (f : Recurs F) :
    errorTerm F (n+4) = -4*errorTerm F n := by
  have a := error_reduce (n:=n) f
  have b := error_reduce (n:=n+1) f
  have c := error_reduce (n:=n+2) f
  change errorTerm F (n+3)+2*errorTerm F (n+2)+2*errorTerm F (n+1)=0 at b
  change errorTerm F (n+4)+2*errorTerm F (n+3)+2*errorTerm F (n+2)=0 at c
  omega

theorem error_exact (f : Recurs F) (k : Nat) :
    errorTerm F (n+4*k) = (-4)^k * errorTerm F n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,error_cycle f,ih,Int.pow_succ,Int.mul_assoc,
      Int.mul_left_comm (-4)]

end Rotation.Axes


/- Checking the small pattern -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}

variable {P L R : Frame} {v' : Int}

namespace Template

def X : Nat → Int
  | 0 => 0
  | 1 => 32768
  | 2 => 32769
  | 3 => 32801
  | 4 => 32802
  | _ => 33826

def Y : Nat → Int
  | 0 => 0
  | 1 => 65536
  | 2 => 65540
  | 3 => 65572
  | 4 => 65577
  | _ => 68649

def label (i j : Nat) : Int :=
  if i=0 then 2 else if j=5 then 3 else if i≤2 ∧ 3≤j then 1
  else if i=1 then 4 else 5

def up : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 3 => 1
  | _ => 2

def down : Nat → Nat
  | 5 => 0
  | 2 => 1
  | 4 => 1
  | _ => 2

theorem slopes : ∀ i j : Fin 6, i<j →
    let dx := X j-X i
    let dz := Y j-Y i-label i j*dx
    (-7)*dx < 32*dz ∧ 32*dz < 7*dx := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem triples : ∀ i j k : Fin 6, i<j → j<k →
    label i j≠label j k ∧
    (label i j<label j k → 2≤up k) ∧ (label i j>label j k → 2≤down i) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem fours : ∀ i j k l : Fin 6, i<j → j<k → k<l →
    (label i j<label j k → label k l<label j k) ∧
    (label i j>label j k → label k l>label j k) := by
  decide +kernel

/-- Equality of two adjusted signs would be necessary for a cut.
    Both triples witnessing failure can omit the label 2. -/
def plus (i j k t : Nat) : Prop := (label i j<label j k ↔ j<t)

theorem blocked {t : Nat} (g : 1≤t) (v : t≤5) :
    ¬ ∃ b : Prop, ∀ i j k : Nat, i<j → j<k → k≤5 →
      i≠2 → j≠2 → k≠2 → i<t → t≤k → (plus i j k t ↔ b) := by
  rintro ⟨b,h⟩
  have a := h 0 1 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) g v
  by_cases l : t≤3
  · have d := h 0 1 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) g l
    simp [plus,label] at a d
    grind
  by_cases w : t≤4
  · have d := h 0 1 4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) g w
    simp [plus,label] at a d
    grind
  have d := h 3 4 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by omega) v
  simp [plus,label,show 1<t by omega,show 4<t by omega] at a d
  grind

end Template

end Rotation.Axes

