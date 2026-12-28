import Std
/-!
# Counting after a change of projection

Lean 4.24.0, Std. See 旋转方向与二进制球.md. The geometry supplies
Tree, including the common-cut certificate in the interleaved case.
The counting from these data is formalized below.
-/

/- Two ball counts -/

namespace Rotation
variable {m u d : Nat} {p l k a b i j t s x y r q : Int}

/-- The size of the whole cube. -/
def T (m : Nat) : Int := 2^m

theorem T_step : T (m+1) = T m + T m := by
  simp only [T, Int.pow_succ]
  omega

/-- Size of a Hamming ball, computed by fixing one bit. -/
def B : Nat → Int → Int
  | 0, p => if 0 ≤ p then 1 else 0
  | m+1, p => B m p + B m (p-1)

theorem B_step : B (m+1) p = B m p + B m (p-1) := by rw [B]

theorem B_pos : 0 ≤ B m p := by
  induction m generalizing p with
  | zero => simp only [B];split <;> omega
  | succ m ih => rw [B_step];exact Int.add_nonneg ih ih

theorem B_empty (e : p < 0) : B m p = 0 := by
  induction m generalizing p with
  | zero => simp [B,show ¬0 ≤ p by omega]
  | succ m ih => rw [B_step,ih e,ih (by omega)];omega

theorem B_all (e : m ≤ p) : B m p = T m := by
  induction m generalizing p with
  | zero => simp [B,T,show 0 ≤ p by omega]
  | succ m ih => rw [B_step, T_step,ih (by omega),ih (by omega)]

theorem B_zero : B m 0 = 1 := by
  induction m with
  | zero => simp [B]
  | succ m ih => rw [B_step,ih,B_empty (by omega)];omega

theorem B_mono (e : p ≤ q) : B m p ≤ B m q := by
  induction m generalizing p q with
  | zero => simp only [B];split <;> split <;> omega
  | succ m ih => rw [B_step,B_step];exact Int.add_le_add (ih e) (ih (by omega))

theorem B_pair (e : p+q+1=m) : B m p + B m q = T m := by
  induction m generalizing p q with
  | zero => simp only [B,T,Int.pow_zero];split <;> split <;> omega
  | succ m ih =>
    have := ih (p:=p-1) (q:=q) (by omega)
    have := ih (p:=p) (q:=q-1) (by omega)
    rw [B_step,B_step,T_step]
    omega

def Opp : Nat → Int → Int → Int
  | 0, p, l => if 0 ≤ p ∧ 0 ≤ l then 1 else 0
  | d+1, p, l => Opp d (p-1) l + Opp d p (l-1)

/-- Number of strings at distances at most p and l from two centers.
The centers agree in u coordinates and disagree in d. -/
def F : Nat → Nat → Int → Int → Int
  | 0, d, p, l => Opp d p l
  | u+1, d, p, l => F u d p l + F u d (p-1) (l-1)

theorem F0 : F 0 0 p l = if 0 ≤ p ∧ 0 ≤ l then 1 else 0 := by rw [F,Opp]

theorem alike : F (u+1) d p l = F u d p l + F u d (p-1) (l-1) := by rw [F]

theorem apart : F u (d+1) p l = F u d (p-1) l + F u d p (l-1) := by
  induction u generalizing p l with
  | zero => simp only [F,Opp]
  | succ u ih => rw [alike,ih,ih,alike,alike];omega

theorem F_induct {P : Nat → Nat → Int → Int → Prop}
    (empty : ∀ p l, P 0 0 p l)
    (same : ∀ u d p l, P u d p l → P u d (p-1) (l-1) → P (u+1) d p l)
    (diff : ∀ d p l, P 0 d (p-1) l → P 0 d p (l-1) → P 0 (d+1) p l) :
    P u d p l := by
  induction u generalizing p l with
  | zero =>
    induction d generalizing p l with
    | zero => apply empty
    | succ d ih => exact diff _ _ _ ih ih
  | succ u ih => exact same _ _ _ _ ih ih

theorem F_nonneg : 0 ≤ F u d p l := by
  apply F_induct (P:=fun u d p l => 0 ≤ F u d p l)
  · intros;rw [F0];split <;> omega
  · intros;rw [alike];omega
  · intros;rw [apart];omega

theorem F_symm : F u d p l = F u d l p := by
  apply F_induct (P:=fun u d p l => F u d p l = F u d l p)
  · intros;rw [F0,F0];split <;> split <;> omega
  · intros;rw [alike,alike];omega
  · intros;rw [apart,apart];omega

end Rotation

/- Symmetry and complements -/

namespace Rotation
variable {m u d : Nat} {p l k a b i j t s x y r q : Int}

theorem F_min (e : p+l<d) : F u d p l = 0 := by
  revert e
  apply F_induct (P:=fun u d p l => p+l<d → F u d p l = 0)
  · intros;rw [F0];split <;> omega
  · intro u d p l a b h
    rw [alike,a h,b (by omega)];omega
  · intro d p l a b h
    rw [apart,a (by omega),b (by omega)];omega

theorem F_minus (hp : p<0) : F u d p l = 0 := by
  revert hp
  apply F_induct (P:=fun u d p l => p<0 → F u d p l = 0)
  · intros;rw [F0];split <;> omega
  · intro u d p l a b h
    rw [alike,a h,b (by omega)];omega
  · intro d p l a b h
    rw [apart,a (by omega),b h];omega

theorem F_opp (e : d ≤ p+l+1) : F 0 d p l = B d p + B d l - T d := by
  induction d generalizing p l with
  | zero => simp only [F0,B,T,Int.pow_zero];split <;> split <;> split <;> omega
  | succ d ih => rw [apart,ih (by omega),ih (by omega),B_step,B_step,T_step];omega

theorem F_contain (e : p+d ≤ l) : F u d p l = B (u+d) p := by
  revert e
  apply F_induct (P:=fun u d p l => p+d ≤ l → F u d p l = B (u+d) p)
  · intros;rw [F0,Nat.zero_add,B];split <;> split <;> omega
  · intro u d p l a b h
    rw [alike,a h,b (by omega),Nat.succ_add,B_step]
  · intro d p l a b h
    rw [apart,a (by omega),b (by omega),Nat.zero_add,Nat.zero_add,B_step];omega

theorem F_comp (e : l+r+1 = (u:Int)+d) :
    F u d p l + F d u p r = B (u+d) p := by
  induction u generalizing p l r with
  | zero =>
    induction d generalizing p l r with
    | zero => rw [F0,F0,Nat.zero_add,B];split <;> split <;> split <;> omega
    | succ d ih =>
      have A := ih (p:=p-1) (l:=l) (r:=r-1) (by omega)
      have D := ih (p:=p) (l:=l-1) (r:=r) (by omega)
      rw [apart,alike,Nat.add_succ,B_step];omega
  | succ u ih =>
    have A := ih (p:=p-1) (l:=l-1) (r:=r) (by omega)
    have D := ih (p:=p) (l:=l) (r:=r-1) (by omega)
    rw [alike,apart,Nat.succ_add,B_step];omega

def corner (u d : Nat) (p l : Int) : Int :=
  F u d p l - F u d (p-1) l - F u d p (l-1) + F u d (p-1) (l-1)

theorem cor_a : corner (u+1) d p l =
    corner u d p l + corner u d (p-1) (l-1) := by
  simp only [corner,alike];omega

theorem cor_b : corner u (d+1) p l =
    corner u d (p-1) l + corner u d p (l-1) := by
  simp only [corner,apart];omega

theorem cor_nn : 0 ≤ corner u d p l := by
  apply F_induct (P:=fun u d p l => 0 ≤ corner u d p l)
  · intros;simp only [corner,F0]
    split <;> split <;> split <;> split <;> omega
  · intros;rw [cor_a];omega
  · intros;rw [cor_b];omega

theorem cor_even (e : (p+l-d)%2≠0) : corner u d p l = 0 := by
  revert e
  apply F_induct (P:=fun u d p l => (p+l-d)%2≠0 → corner u d p l = 0)
  · intros;simp only [corner,F0]
    split <;> split <;> split <;> split <;> omega
  · intro u d p l a b h
    rw [cor_a,a h,b (by omega)];omega
  · intro d p l a b h
    rw [cor_b,a (by omega),b (by omega)];omega

theorem nearer : F (u+1) d p l = F u (d+1) p l + corner u d p l := by
  rw [alike,apart,corner];omega

end Rotation


/- Variation of the center distance -/

namespace Rotation
variable {m u d : Nat} {p l k a b i j t s x y r q : Int}

/-- Raise a center distance by one and leave all other bits fixed. -/
def ball (m : Nat) (x p l : Int) : Int :=
  let d := min m x.toNat
  F (m-d) d p l

theorem posball (e : x = d) (w : m = u+d) : ball m x p l = F u d p l := by
  unfold ball
  have t : min m x.toNat = d := by omega
  dsimp only;rw [t,show m-d=u by omega]

theorem capped (e : m≤x) : ball m x p l = F 0 m p l := by
  unfold ball
  dsimp only;rw [show min m x.toNat=m by omega,Nat.sub_self]

theorem outset (e : x≤0) : ball m x p l = F m 0 p l := by
  unfold ball
  dsimp only;rw [show min m x.toNat=0 by omega,Nat.sub_zero]

theorem move_center (h : 0≤x) (g : x<m) :
    ball m x p l = ball m (x+1) p l + corner (m-x.toNat-1) x.toNat p l := by
  let d := x.toNat
  let u := m-d-1
  rw [posball (d:=d) (u:=u+1) (by unfold d;omega) (by unfold u d;omega),
      posball (d:=d+1) (u:=u) (by unfold d;omega) (by unfold u d;omega),nearer]

theorem ball_step : ball m (x+1) p l ≤ ball m x p l := by
  by_cases h : x<0
  · rw [outset (by omega),outset (by omega)];omega
  by_cases g : m≤x
  · rw [capped (by omega),capped g];omega
  rw [move_center (x:=x) (by omega) (by omega)]
  exact Int.le_add_of_nonneg_right cor_nn

theorem trans_int {f : Int → Int} (step : ∀ x, f x ≤ f (x+1)) (h : x≤y) : f x≤f y := by
  suffices ∀ n : Nat, f x≤f (x+n) from by
    have u := this (y-x).toNat
    rwa [show x+↑(y-x).toNat=y by omega] at u
  intro n
  induction n with
  | zero => simp only [Int.natCast_zero,Int.add_zero,Int.le_refl]
  | succ n ih =>
    rw [Int.natCast_succ,← Int.add_assoc]
    exact Int.le_trans ih (step _)

theorem closer (e : x≤y) : ball m y p l ≤ ball m x p l := by
  have z := trans_int (f:=fun t => -ball m t p l)
    (fun _ => Int.neg_le_neg ball_step) e
  dsimp only at z
  omega

theorem parity (e : (p+l-x)%2=0) : ball m x p l = ball m (x-1) p l := by
  by_cases h : x≤0
  · rw [outset h,outset (by omega)]
  by_cases g : m<x
  · rw [capped (by omega),capped (by omega)]
  rw [move_center (x:=x-1) (by omega) (by omega),cor_even (by omega),
      show x-1+1=x by omega,Int.add_zero]

def G (m : Nat) (p l a : Int) := ball m (p+l-2*a) p l

theorem G_symm : G m p l a = G m l p a := by
  unfold G ball
  rw [Int.add_comm l p]
  exact F_symm

theorem G_a (e : a≤b) : G m p l a ≤ G m p l b :=
  closer (by omega)

theorem G_prev : G m p l a = ball m (p+l-2*a-1) p l :=
  parity (by omega)

theorem G_add (e : p+l-2*a<m) (h : 2*a≤p+l) :
    G m p l a = G (m-1) p l a + G (m-1) (p-1) (l-1) (a-1) := by
  let x := p+l-2*a
  let d := x.toNat
  let u := m-d-1
  have xd : x=d := by unfold d x;omega
  have eq : m-1=u+d := by unfold u x at *;omega
  unfold G
  rw [show p-1+(l-1)-2*(a-1)=x by unfold x;omega,
      posball (u:=u+1) xd (by omega),posball xd eq,posball xd eq,alike]

end Rotation


/- Adding the last Hamming layer -/

namespace Rotation
variable {m u d : Nat} {p l k a b i j t s x y r q : Int}

theorem comp (z : x+y=m) (e : l+r+1=m) :
    ball m x p l + ball m y p r = B m p := by
  let d := min m x.toNat
  let u := min m y.toNat
  have hd : m-d=u := by unfold d u;omega
  have hu : m-u=d := by unfold d u;omega
  have hs : u+d=m := by unfold d u;omega
  change F (m-d) d p l + F (m-u) u p r = _
  rw [hd,hu,F_comp (by omega),hs]

/-- Formula (5). -/
theorem split_ball (h : l+r+1=m) (z : a+b+1=p) :
    G m p l a + G m p r b = B m p := by
  rw [G_prev]
  exact comp (by omega) h

def shell (u d : Nat) (p l : Int) := F u d p l - F u d (p-1) l

theorem shell_nn : 0≤shell u d p l := by
  apply F_induct (P:=fun u d p l => 0≤shell u d p l)
  · intros;simp only [shell,F0];split <;> split <;> omega
  · intros;simp only [shell,alike] at *;omega
  · intros;simp only [shell,apart] at *;omega

theorem shell_step : shell u d p l ≤ shell u d p (l+1) := by
  have h := cor_nn (u:=u) (d:=d) (p:=p) (l:=l+1)
  rw [corner,show l+1-1=l by omega] at h
  unfold shell;omega

theorem shell_far : shell (u+1) d p l ≤ shell u (d+1) p (l+1) := by
  have a := shell_step (u:=u) (d:=d) (p:=p-1) (l:=l-1)
  rw [show l-1+1=l by omega] at a
  have b := shell_step (u:=u) (d:=d) (p:=p-1) (l:=l)
  simp only [shell,alike,apart,show l+1-1=l by omega] at *
  omega

def S (m : Nat) (x p l : Int) := ball m x p l - ball m x (p-1) l

theorem S_eq :
    S m x p l = shell (m-min m x.toNat) (min m x.toNat) p l := rfl

theorem S_far : S m x p l ≤ S m (x+1) p (l+1) := by
  rw [S_eq,S_eq]
  by_cases w : x<0 ∨ m≤x
  · rw [show min m (x+1).toNat=min m x.toNat by omega]
    exact shell_step
  rw [show min m (x+1).toNat=min m x.toNat+1 by omega]
  conv => lhs;rw [show m-min m x.toNat=m-(min m x.toNat+1)+1 by omega]
  exact shell_far

theorem S_grow (e : x≤y) (z : l+(y-x)≤k) : S m x p l ≤ S m y p k := by
  have a := trans_int (f:=fun v => S m v p (l+(v-x)))
    (by intro v;dsimp only;rw [show l+(v+1-x)=l+(v-x)+1 by omega];exact S_far) e
  dsimp only at a
  rw [show l+(x-x)=l by omega] at a
  apply Int.le_trans a
  exact trans_int (f:=fun v => S m y p v)
    (by intro v;dsimp only;rw [S_eq,S_eq];exact shell_step) z

theorem G_up : G m p l a - G m (p-1) l a = S m (p+l-2*a-1) p l := by
  rw [G_prev,S,show p+l-2*a-1=p-1+l-2*a by omega]
  rfl

theorem G_p (e : p≤q) : G m p l a ≤ G m q l a := by
  apply trans_int (f:=fun t => G m t l a) _ e
  intro v
  dsimp only
  have h := G_up (p:=v+1) (l:=l) (a:=a) (m:=m)
  rw [show v+1-1=v by omega,S_eq] at h
  have b : 0≤G m (v+1) l a-G m v l a := h.symm ▸ shell_nn
  omega

theorem G_l (e : l≤k) : G m p l a ≤ G m p k a := by
  rw [G_symm,G_symm (l:=k)];exact G_p e

def U (m : Nat) (p l k a b : Int) : Int :=
  G m p l a + G m p k b - B m p

theorem U_symm : U m p l k a b = U m p k l b a := by unfold U;omega

/-- The one extra unit permitted by (6). -/
theorem U_one (e : a+b+1=p) (t : m≤l+k) :
    U m (p-1) l k a b ≤ U m p l k a b := by
  let x := p+l-2*a-1
  let y := p+k-2*b-1
  let r := (m:Int)-l-1
  have g := S_grow (m:=m) (p:=p) (l:=r) (k:=k) (x:=(m:Int)-x) (y:=y)
    (by unfold x y;omega) (by unfold r x y;omega)
  have c1 := comp (m:=m) (x:=x) (y:=(m:Int)-x) (p:=p) (l:=l) (r:=r)
    (by omega) (by unfold r;omega)
  have c2 := comp (m:=m) (x:=x) (y:=(m:Int)-x) (p:=p-1) (l:=l) (r:=r)
    (by omega) (by unfold r;omega)
  have d1 : G m p l a - G m (p-1) l a = S m x p l := G_up
  have d2 : G m p k b - G m (p-1) k b = S m y p k := G_up
  unfold S at d1 d2 g
  unfold U;omega

end Rotation


/- Boundary cases -/

namespace Rotation
variable {m u d : Nat} {p l k a b i j t s x y r q : Int}

theorem G_inner (e : p≤l) (h : p≤a) : G m p l a = B m p := by
  unfold G ball
  dsimp only
  rw [F_contain (by omega),Nat.sub_add_cancel (by omega)]

theorem G_other (e : l≤p) (h : l≤a) : G m p l a = B m l := by
  rw [G_symm,G_inner e h]

theorem G_bound : G m p l a ≤ B m p := by
  let z := max p (max l a)
  have h : G m p z z = B m p := G_inner (by unfold z;omega) (by unfold z;omega)
  rw [← h]
  exact Int.le_trans (G_l (k:=z) (by unfold z;omega)) (G_a (by unfold z;omega))

theorem G_union : B m p+B m l-T m ≤ G m p l a := by
  by_cases h : m≤p+l+1
  · have z : ball m (m:Int) p l ≤ G m p l a := by
      by_cases hw : p+l-2*a≤m
      · exact closer hw
      unfold G
      rw [capped (by omega),capped (by omega)];omega
    rw [capped (by omega),F_opp h] at z
    exact z
  have r := B_pair (m:=m) (p:=p) (q:=(m:Int)-p-1) (by omega)
  have g := B_mono (m:=m) (p:=l) (q:=(m:Int)-p-1) (by omega)
  have c : 0≤G m p l a := F_nonneg
  omega

theorem U_below : U m p l k a b ≤ G m p l a := by
  have := G_bound (m:=m) (p:=p) (l:=k) (a:=b)
  unfold U;omega

theorem U_bound : U m p l k a b ≤ B m p := Int.le_trans U_below G_bound

theorem U_trivial (h : l≤p) (z : l≤a) : B m l+B m k-T m ≤ U m p l k a b := by
  have := G_union (m:=m) (p:=p) (l:=k) (a:=b)
  rw [U,G_other h z];omega

theorem U_increase (a' : i≤a) (b' : j≤b) : U m p l k i j ≤ U m p l k a b := by
  have := G_a (m:=m) (p:=p) (l:=l) a'
  have := G_a (m:=m) (p:=p) (l:=k) b'
  unfold U;omega

theorem allot (low : x≤i) (hi : y≤j) (start : x+y≤r) (fin : r≤i+j) :
    ∃ t s : Int, x≤t ∧ t≤i ∧ y≤s ∧ s≤j ∧ t+s=r := by
  exact ⟨max x (r-j),r-max x (r-j),by omega,by omega,by omega,by omega,by omega⟩

theorem U_single (hp : 0≤p) (hl : 0≤l) (hk : 0≤k) (ha : 0≤a) (hb : 0≤b)
    (w : p≤a+b+1) (f : m≤l+k) : 1 ≤ U m p l k a b := by
  suffices ∀ d : Nat, ∀ i j : Int, 0≤i → 0≤j → d≤i+j+1 → 1≤U m d l k i j by
    have u := this p.toNat a b ha hb (by omega)
    rwa [show (p.toNat:Int)=p by omega] at u
  intro d
  induction d with
  | zero =>
    intro i j rx ry _
    rw [U,Int.natCast_zero,G_inner hl rx,G_inner hk ry,B_zero];omega
  | succ d ih =>
    intro i j rx ry rr
    obtain ⟨t,s,h₁,h₂,h₃,h₄,h₅⟩ := allot rx ry (r:=(d:Int)) (by omega) (by omega)
    have u := ih t s h₁ h₃ (by omega)
    have g := U_one (p:=(d+1:Nat)) (a:=t) (b:=s) (by omega) f
    rw [show ((d+1:Nat):Int)-1=d by omega] at g
    exact Int.le_trans u (Int.le_trans g (U_increase h₂ h₄))

end Rotation


/- Pascal identities -/

namespace Rotation
variable {m u d : Nat} {p l k a b i j t s x y r q : Int}

/-- Fixed-direction capacity, formula (4). -/
def C (m : Nat) (l k : Int) := G m l k 0

theorem C_symm : C m l k = C m k l := G_symm

theorem C_inc (u : i≤l) (v : j≤k) : C m i j ≤ C m l k :=
  Int.le_trans (G_p u) (G_l v)

theorem C_wide (h : m≤l+k) : C m l k = B m l+B m k-T m := by
  unfold C G
  rw [capped (by omega),F_opp (by omega)]

theorem cap_sphere (h : p+l=d) : F u d p l = F 0 d p l := by
  induction u with
  | zero => rfl
  | succ u ih => rw [alike,F_min (p:=p-1) (by omega),Int.add_zero,ih]

theorem C_tight (h : 0≤p+l) (z : p+l≤m) :
    C m p l = F 0 (p+l).toNat p l := by
  unfold C G
  rw [posball (d:=(p+l).toNat) (u:=m-(p+l).toNat) (by omega) (by omega),
    cap_sphere (by omega)]

theorem C_Pascal (h : 1≤l) (g : 1≤k) (z : l+k≤m) :
    C m l k = C m (l-1) k + C m l (k-1) := by
  rw [C_tight (by omega) z,C_tight (by omega) (by omega),
    C_tight (by omega) (by omega),
    show (l+k).toNat=(l-1+k).toNat+1 by omega,
    show (l+(k-1)).toNat=(l-1+k).toNat by omega,apart]

theorem fill (u : i<l) (v : j<k) (t : i+j<m) (w : m<l+k) :
    ∃ x y : Int, i≤x ∧ x<l ∧ j≤y ∧ y<k ∧ x+y+1=m := by
  obtain ⟨x,y,b,c,d,e,f⟩ := allot (x:=i) (y:=j) (i:=l-1) (j:=k-1)
    (r:=(m:Int)-1) (by omega) (by omega) (by omega) (by omega)
  exact ⟨x,y,b,by omega,d,by omega,by omega⟩

theorem fixed_join (hi : 0≤i) (hj : 0≤j) (u : i<l) (v : j<k) (t : i+j<m) :
    C m i k + C m l j ≤ C m l k := by
  by_cases h : l+k≤m
  · rw [C_Pascal (by omega) (by omega) h]
    exact Int.add_le_add (C_inc (by omega) (by omega)) (C_inc (by omega) (by omega))
  obtain ⟨x,y,b,c,d,e,f⟩ := fill u v t (by omega)
  have z := Int.add_le_add (C_inc (m:=m) b (Int.le_refl k)) (C_inc (m:=m) (Int.le_refl l) d)
  rw [C_wide (l:=x) (by omega),C_wide (k:=y) (by omega)] at z
  rw [C_wide (l:=l) (k:=k) (by omega)]
  have := B_pair f
  omega

theorem C_one (hl : 0≤l) (hk : 0≤k) : 1≤C m l k := by
  have e : C m 0 0 = 1 := by unfold C;rw [G_inner (by omega) (by omega),B_zero]
  have := C_inc (m:=m) hl hk
  omega

/-- Gain from admitting one edge in the common angular sector. -/
theorem cor_min (e : p+l=d) :
    corner 0 d p l = F 0 d p l := by
  rw [corner,F_min (p:=p-1) (by omega),F_min (l:=l-1) (by omega),
      F_min (p:=p-1) (by omega)]
  omega

theorem cor_lower : corner 0 d p l ≤ corner u d p l := by
  induction u with
  | zero => omega
  | succ u ih =>
    rw [cor_a]
    exact Int.le_trans ih (Int.le_add_of_nonneg_right cor_nn)

theorem plus_one (hp : 1≤p) (hl : 1≤l) (e : p+l≤m) :
    C m p l + C m (p-1) (l-1) ≤ G m p l 1 := by
  let d := (p-1+(l-1)).toNat
  let u := m-d-2
  have hd : p+l-2=d := by unfold d;omega
  have hu : m=u+2+d := by unfold u;omega
  have h1 : C m p l = F (u+1) (d+1) p l := by
    unfold C
    rw [G_prev,posball (d:=d+1) (u:=u+1) (by omega) (by omega)]
  have h2 : C m (p-1) (l-1) = corner 0 d (p-1) (l-1) := by
    rw [C_tight (by omega) (by omega),cor_min (by omega)]
  rw [h1,h2,G,posball (d:=d) (u:=u+2) (by omega) hu,nearer (u:=u+1) (d:=d),cor_a]
  have a := cor_nn (u:=u) (d:=d) (p:=p) (l:=l)
  have b := cor_lower (d:=d) (p:=p-1) (l:=l-1) (u:=u)
  omega

end Rotation


/- The common cut -/

namespace Rotation
variable {m u d : Nat} {p l k a b i j t s x y r q : Int}

/-- Left and right capacities giving equality in (9). -/
def qcut (m : Nat) (l p : Int) := min (l-1) (↑m-p)

def J (m : Nat) (l p : Int) := C m l (p-1) + C m (qcut m l p) (p-1)

theorem J_sharp (hl : 1≤l) (hp : 1≤p) (z : p≤m) :
    let i := qcut m l p
    0≤i ∧ 0≤p-1 ∧ i<l ∧ i+(p-1)<m ∧
    C m i (p-1)+C m l (p-1) = J m l p := by
  unfold J qcut;dsimp only;omega

theorem J_one (hl : 0≤l) (hp : 1≤p) : 1≤J m l p := by
  have h := C_one (m:=m) (l:=l) (k:=p-1) hl (by omega)
  have j : 0≤C m (qcut m l p) (p-1) := F_nonneg
  unfold J;omega

theorem cut_between (hi : 0≤i) (hj : 0≤j) (w : i<l) (z : j<p)
    (t : i+j<m) :
    C m i (p-1)+C m l j ≤ J m l p := by
  unfold J
  by_cases b : i≤qcut m l p
  · have := C_inc (m:=m) b (Int.le_refl (p-1))
    have := C_inc (m:=m) (Int.le_refl l) (show j≤p-1 by omega)
    omega
  unfold qcut at b
  have := fixed_join hi hj w (show j<p-1 by omega) t
  have : 0≤C m (qcut m l p) (p-1) := F_nonneg
  omega

theorem cut_inside (hi : 0≤i) (hj : 0≤j) (w : i<l) (z : j<p-1)
    (t : i+j<m) :
    J m i p+C m l j ≤ J m l p := by
  have := fixed_join hi hj w z t
  have := C_inc (m:=m) (i:=qcut m i p) (l:=qcut m l p)
    (by unfold qcut;omega) (Int.le_refl (p-1))
  unfold J;omega

/-- One of the two crossing directions falls on each side of the new
cut. All longest caps in the right part must meet a common cut. -/
theorem cut_sum (hi : 0≤i) (hp : 1≤p) (w : i<l) (t : i+p<m)
    (ha : 1≤a) :
    C m i p+J m l p ≤ G m p l a := by
  have gx := G_a (m:=m) (p:=p) (l:=l) ha
  unfold J
  by_cases z : l+p≤m
  · have g := plus_one hp (show 1≤l by omega) (show p+l≤m by omega)
    rw [C_symm (l:=p) (k:=l),C_symm (l:=p-1) (k:=l-1),
        C_Pascal (by omega) hp z] at g
    rw [show qcut m l p=l-1 by unfold qcut;omega]
    have := C_inc (m:=m) (show i≤l-1 by omega) (Int.le_refl p)
    omega
  have h := C_inc (m:=m) (show i≤(m:Int)-1-p by omega) (Int.le_refl p)
  rw [show qcut m l p=(m:Int)-p by unfold qcut;omega]
  have c := C_Pascal (l:=(m:Int)-p) (by omega) hp (m:=m) (by omega)
  rw [show (m:Int)-p-1=(m:Int)-1-p by omega,
    C_wide (l:=(m:Int)-p) (k:=p) (by omega)] at c
  have d := B_pair (m:=m) (p:=(m:Int)-p) (q:=p-1) (by omega)
  rw [C_wide (l:=l) (k:=p-1) (by omega)]
  have := G_union (m:=m) (p:=p) (l:=l) (a:=a)
  omega

end Rotation


/- Merging upper bounds -/

namespace Rotation
variable {m u d : Nat} {p l k a b i j t s x y r q : Int}

/-- The split in either dimension. -/
theorem U_join (f : i+j+1=m) (g : t+s+1=p) :
    U m p i k t b + U m p l j a s = U m p l k a b := by
  have := split_ball f g
  unfold U;omega

theorem U_lift (e : l+k=m) (ha : 1≤a) (hb : 1≤b) (ap : a≤p)
    (bp : b≤p) (al : a<l) (bk : b<k) (z : p≤a+b) :
    U (m-1) p l k a b ≤ U m p l k a b := by
  let n := m-1
  have ne : n+1=m := by unfold n;omega
  have d : B m p = B n p+B n (p-1) := by rw [← ne,B_step]
  have b1 := G_add (m:=m) (l:=l) (p:=p) (a:=a) (by omega) (by omega)
  have b2 := G_add (m:=m) (l:=k) (p:=p) (a:=b) (by omega) (by omega)
  have g : B (m-1) (p-1) ≤ G (m-1) (p-1) (l-1) (a-1) +
      G (m-1) (p-1) (k-1) (b-1) := by
    by_cases h : p=1
    · rw [h,show (1:Int)-1=0 by omega,G_inner (by omega) (by omega),
        G_inner (by omega) (by omega),B_zero];omega
    obtain ⟨t,s,_,h₁,_,h₂,r⟩ :=
      allot (x:=0) (y:=0) (i:=a-1) (j:=b-1) (r:=p-2)
        (by omega) (by omega) (by omega) (by omega)
    have q := split_ball (m:=m-1) (l:=l-1) (r:=k-1)
      (a:=t) (b:=s) (p:=p-1) (by omega) (by omega)
    rw [← q]
    exact Int.add_le_add (G_a h₁) (G_a h₂)
  change B m p = B (m-1) p+B (m-1) (p-1) at d
  unfold U;omega

/-- A legal state, with possibly non-sharp upper bounds. -/
structure State (m : Nat) (p l k a b : Int) : Prop where
  pl : 0≤p
  ll : 0≤l
  kl : 0≤k
  al : 0≤a
  bl : 0≤b
  pm : p≤m
  lm : l≤m
  km : k≤m
  cover : m≤l+k
  sum : p≤a+b+1

theorem State.flip (w : State m p l k a b) : State m p k l b a := by
  cases w;constructor <;> omega

theorem State.one (w : State m p l k a b) : 1≤U m p l k a b :=
  U_single w.pl w.ll w.kl w.al w.bl w.sum w.cover

/-- The main inductive case. Actual i and j are the exposed chain
lengths, x and y are lengths measured in the two sectors. -/
theorem rotate_split (w : State m p l k a b)
    (ap : a≤p) (bp : b≤p) (al : a<l) (bk : b<k)
    (ha : 1≤a) (hb : 1≤b) (z : p≤a+b)
    (hi : 0≤i) (hj : 0≤j) (il : i<l) (jk : j<k) (f : i+j<m)
    (hx : 0≤x) (hy : 0≤y) (xa : x<a) (yb : y≤b) (g : x+y<p) :
    ∃ (d : Nat) (u v t s : Int), m-1≤d ∧ d≤m ∧ (d=m ∨ l+k=m) ∧ i≤u ∧ j≤v ∧ x≤t ∧ y≤s ∧
      State d p u k t b ∧ State d p l v a s ∧
      U d p u k t b + U d p l v a s ≤ U m p l k a b := by
  obtain ⟨t,s,xt,ta,ys,sb,r⟩ := allot (x:=x) (y:=y) (i:=a-1) (j:=b)
    (r:=p-1) (by omega) yb (by omega) (by omega)
  by_cases h : m<l+k
  · obtain ⟨u,v,iu,ul,jv,vk,q⟩ := fill il jk f h
    refine ⟨m,u,v,t,s,by omega,by omega,.inl rfl,iu,jv,xt,ys,?_,?_,?_⟩
    · cases w;constructor <;> omega
    · cases w;constructor <;> omega
    · exact Int.le_of_eq (U_join q (by omega))
  have e : l+k=m := by have := w.cover;omega
  refine ⟨m-1,l-1,k-1,t,s,by omega,by omega,.inr e,by omega,by omega,xt,ys,?_,?_,?_⟩
  · cases w;constructor <;> omega
  · cases w;constructor <;> omega
  · rw [U_join (by omega) (by omega)]
    exact U_lift e ha hb ap bp al bk z

end Rotation


/- Point counts and actual measurements -/

namespace Rotation
variable {m u d : Nat} {p l k a b i j t s x y r q : Int}

/-- The recorded values are size, maximum convex size minus one,
and the five actual chain lengths. -/
structure Row where
  size : Int
  dim : Int
  cup : Int
  cap : Int
  rot : Int
  fst : Int
  snd : Int

variable {L R P : Row}

def Row.flip (P : Row) : Row :=
  ⟨P.size,P.dim,P.cap,P.cup,P.rot,P.snd,P.fst⟩

def point : Row := ⟨1,0,0,0,0,0,0⟩

structure Valid (P : Row) : Prop where
  cl : 0≤P.cup
  ch : P.cup≤P.dim
  dl : 0≤P.cap
  dh : P.cap≤P.dim
  rh : P.rot≤P.dim
  fl : 0≤P.fst
  sl : 0≤P.snd
  fh : P.fst≤P.rot
  sh : P.snd≤P.rot
  sum : P.rot≤P.fst+P.snd
  height : P.dim≤P.cup+P.cap
  noA : P.fst=0 → P.rot=P.cap
  noD : P.snd=0 → P.rot=P.cup

theorem Valid.flip (h : Valid P) : Valid P.flip := by
  cases h;constructor <;> simp only [Row.flip] <;> omega

theorem point_valid : Valid point := by
  constructor <;> simp [point]

/-- Cross slopes are higher than the internal slopes. -/
structure Join (L R P : Row) : Prop where
  size : P.size=L.size+R.size
  u : L.cup<P.cup
  v : R.cap<P.cap
  a : R.cup≤P.cup
  b : L.cap≤P.cap
  d : L.dim≤P.dim
  e : R.dim≤P.dim
  cost : L.cup+R.cap<P.dim

inductive Fixed : Row → Prop
| one : Fixed point
| flip {P : Row} : Fixed P → Fixed P.flip
| join {L R P : Row} : Fixed L → Fixed R → Valid P → Join L R P → Fixed P

theorem Fixed.valid (h : Fixed P) : Valid P := by
  induction h with
  | one => exact point_valid
  | flip _ v => exact v.flip
  | join _ _ v _ => exact v

theorem Fixed.bound (h : Fixed P) (d : P.dim≤m) (u : P.cup≤l) (v : P.cap≤k) :
    P.size≤C m l k := by
  induction h generalizing l k with
  | one =>
    simp only [point] at *
    exact C_one u v
  | flip _ ih =>
    rw [C_symm]
    exact ih d v u
  | @join L R P g h _ z lft rgt =>
    have a := g.valid.cl
    have b := h.valid.dl
    cases z
    have q := lft (by omega) (Int.le_refl L.cup) (k:=k) (by omega)
    have r := rgt (by omega) (l:=l) (by omega) (Int.le_refl R.cap)
    have s := fixed_join (m:=m) (l:=l) (k:=k) a b (by omega) (by omega) (by omega)
    omega

/-- Certificate that the cap bound is p and a cut meets every p-edge cap.
We can reflect left to right in a separate decomposition for this test. -/
inductive Through : Row → Int → Prop
| short {P : Row} {p : Int} : Fixed P → P.cap<p → Through P p
| between {L R P : Row} {p : Int} : Fixed L → Fixed R → Join L R P → L.cap<p → R.cap<p → Through P p
| inside {L R P : Row} {p : Int} : Fixed L → Fixed R → Join L R P → Through L p → R.cap<p-1 → Through P p

theorem Through.bound (h : Through P p) (d : P.dim≤m) (u : P.cup≤l) :
    P.size≤J m l p := by
  induction h generalizing l with
  | @short _ p f lt =>
    have g := f.bound d u (k:=p-1) (by omega)
    have : 0≤C m (qcut m l p) (p-1) := F_nonneg
    unfold J;omega
  | @between L R P p f g z a b =>
    have h1 := f.valid.cl
    have h2 := g.valid.dl
    cases z
    have q := f.bound (m:=m) (by omega) (Int.le_refl L.cup) (k:=p-1) (by omega)
    have r := g.bound (m:=m) (by omega) (l:=l) (by omega) (Int.le_refl R.cap)
    have s := cut_between (m:=m) (l:=l) h1 h2 (by omega) b (by omega)
    omega
  | @inside L R P p f g z _ b ih =>
    have h1 := f.valid.cl
    have h2 := g.valid.dl
    cases z
    have q := ih (by omega) (Int.le_refl L.cup)
    have r := g.bound (m:=m) (by omega) (l:=l) (by omega) (Int.le_refl R.cap)
    have s := cut_inside (m:=m) (l:=l) h1 h2 (by omega) b (by omega)
    omega

end Rotation


/- Reduction to active constraints -/

namespace Rotation
variable {m u d : Nat} {p l k a b i j t s x y r q : Int}

variable {L R P : Row}

structure Covers (P : Row) (m : Nat) (p l k a b : Int) : Prop where
  dim : P.dim≤m
  cub : P.cup≤l
  cap : P.cap≤k
  rot : P.rot≤p
  fst : P.fst≤a
  snd : P.snd≤b

theorem Covers.flip (c : Covers P m p l k a b) : Covers P.flip m p k l b a :=
  ⟨c.dim,c.cap,c.cub,c.rot,c.snd,c.fst⟩

def Fits (P : Row) : Prop := ∀ {m : Nat} {p l k a b : Int},
  State m p l k a b → Covers P m p l k a b → P.size ≤ U m p l k a b

structure Active (p l k a b : Int) : Prop where
  ap : a≤p
  bp : b≤p
  al : a<l
  bk : b<k
  ha : 1≤a
  hb : 1≤b
  z : p≤a+b

theorem aligned_case (fp : Fixed P) (st : State m p l k a b)
    (cv : Covers P m p l k a b) (u : l≤p) (v : l≤a) :
    P.size ≤ U m p l k a b := by
  have s := fp.bound cv.dim cv.cub cv.cap
  rw [C_wide st.cover] at s
  exact Int.le_trans s (U_trivial u v)

theorem empty_case (fp : Fixed P) (cv : Covers P m p l k 0 p) (h : p≤k) :
    P.size ≤ U m p l k 0 p := by
  have f := fp.valid
  have o := f.noA (by have := cv.fst;have := f.fl;omega)
  have g : P.cap≤p := by have := cv.rot;omega
  have j := fp.bound cv.dim cv.cub g
  rw [C_symm] at j
  rw [U,G_inner h (Int.le_refl p),Int.add_sub_cancel]
  exact j

theorem narrow (fp : Fixed P)
    (work : ∀ {m : Nat} {p l k a b : Int},
      State m p l k a b → Covers P m p l k a b → Active p l k a b →
      P.size ≤ U m p l k a b)
    (st : State m p l k a b) (cv : Covers P m p l k a b)
    (ap : a≤p) (bp : b≤p) (z : p≤a+b) :
    P.size ≤ U m p l k a b := by
  by_cases h : l≤a
  · exact aligned_case fp st cv (by omega) h
  by_cases g : k≤b
  · rw [U_symm];exact aligned_case (P:=P.flip) fp.flip st.flip cv.flip (by omega) g
  have t := st.al
  have r := st.bl
  by_cases m1 : a=0
  · have := show b=p by omega
    subst a b
    exact empty_case fp cv (by omega)
  by_cases m2 : b=0
  · have := show a=p by omega
    subst b a
    rw [U_symm]
    exact empty_case (P:=P.flip) fp.flip cv.flip (by omega)
  exact work st cv ⟨ap,bp,by omega,by omega,by omega,by omega,z⟩

theorem normalize (fp : Fixed P)
    (work : ∀ {m : Nat} {p l k a b : Int},
      State m p l k a b → Covers P m p l k a b → Active p l k a b →
      P.size ≤ U m p l k a b) : Fits P := by
  intro m p l k a b st cv
  let x := min a p
  let y := min b p
  have ax : x≤p := by unfold x;omega
  have by' : y≤p := by unfold y;omega
  have s : State m p l k x y := by
    cases st;unfold x y;constructor <;> omega
  have c : Covers P m p l k x y := by
    have f := fp.valid.fh
    have g := fp.valid.sh
    cases cv;unfold x y;constructor <;> omega
  refine Int.le_trans (b:=U m p l k x y) ?_ (U_increase (by unfold x;omega) (by unfold y;omega))
  by_cases e : p≤x+y
  · exact narrow fp work s c ax by' e
  have g : x+y+1=p := by have := s.sum;omega
  have h1 := s.al
  have h2 := s.bl
  have z : State m (p-1) l k x y := by cases s;constructor <;> omega
  have f : Covers P m (p-1) l k x y := by
    have f := fp.valid.sum
    cases c;constructor <;> omega
  exact Int.le_trans (narrow fp work z f (by omega) (by omega) (by omega)) (U_one g s.cover)

end Rotation


/- The rotated recurrence -/

namespace Rotation
variable {m u d : Nat} {p l k a b i j t s x y r q : Int}

variable {L R P : Row}

/-- Inequalities inherited from a high split. The second alternative
records the interleaved case, including its auxiliary cut certificate. -/
structure View (L R P : Row) : Prop where
  base : Join L R P
  x : L.fst<P.fst ∨ L.fst=0
  y : R.snd≤P.snd
  dl : L.snd≤P.snd
  ar : R.fst≤P.fst
  left : L.rot≤P.rot
  right : R.rot≤P.rot
  bridge : L.fst+R.snd<P.rot ∨
    (L.fst=0 ∧ R.snd=P.rot ∧ R.cap=P.rot ∧ L.cap≤P.rot ∧ Through R P.rot)

inductive Tree : Row → Prop
| one : Tree point
| flip {P : Row} : Tree P → Tree P.flip
| join {L R P : Row} : Tree L → Tree R → Valid P → View L R P → Tree P

theorem Tree.fixed (h : Tree P) : Fixed P := by
  induction h with
  | one => exact .one
  | flip _ a => exact .flip a
  | join _ _ v r a b => exact .join a b v r.base

theorem View.cross (f : Fixed L) (z : View L R P)
    (cv : Covers P m p l k a b) (ac : Active p l k a b) (g : p≤L.fst+R.snd) :
    P.size≤U m p l k a b := by
  have u := cv.rot
  rcases z.bridge with e | ⟨e,r,v,t,s⟩
  · omega
  have a1 := cv.cub
  have b1 := cv.cap
  have c1 := cv.dim
  have r1 := z.y
  have r2 := cv.snd
  have w := z.base
  have w1 := w.u
  have w2 := w.v
  have w3 := w.cost
  have h1 := f.valid.cl
  have e1 : P.rot=p := by omega
  rw [e1] at s
  have c := f.bound (m:=m) (by have := w.d;omega)
    (Int.le_refl L.cup) (k:=p) (by omega)
  have d := s.bound (m:=m) (by have := w.e;omega) (l:=l) (by have := w.a;omega)
  have g1 := cut_sum h1 (p:=p) (l:=l) (m:=m) (by have := ac.ha;have := ac.ap;omega)
    (by omega) (by omega) ac.ha
  rw [U,G_inner (l:=k) (by omega) (by omega),Int.add_sub_cancel,w.size]
  exact Int.le_trans (Int.add_le_add c d) g1

theorem View.combine (f : Fixed L) (h : Fixed R) (z : View L R P)
    (lf : Fits L) (rf : Fits R)
    (st : State m p l k a b) (cv : Covers P m p l k a b)
    (ac : Active p l k a b) : P.size≤U m p l k a b := by
  by_cases g : p≤L.fst+R.snd
  · exact z.cross f cv ac g
  have u := z.base
  have d := f.valid
  have e := h.valid
  obtain ⟨n,i,j,t,s,h₁,h₂,dimcase,il,jr,tx,sy,r1,r2,r3⟩ :=
    rotate_split st ac.ap ac.bp ac.al ac.bk ac.ha ac.hb ac.z
      d.cl e.dl (by have := u.u;have := cv.cub;omega)
      (by have := u.v;have := cv.cap;omega)
      (by have := u.cost;have := cv.dim;omega)
      d.fl e.sl (by have := z.x;have := ac.ha;have := cv.fst;omega)
      (by have := z.y;have := cv.snd;omega) (by omega)
  have uk : L.cap≤k := Int.le_trans u.b cv.cap
  have ul : R.cup≤l := Int.le_trans u.a cv.cub
  have d1 : L.dim≤n := by
    have := d.height
    have := u.d
    have := cv.dim
    have := u.u
    have := cv.cub
    have := st.cover
    omega
  have d2 : R.dim≤n := by
    have := e.height
    have := u.e
    have := cv.dim
    have := u.v
    have := cv.cap
    have := st.cover
    omega
  have x := lf r1 ⟨d1,il,uk,Int.le_trans z.left cv.rot,tx,Int.le_trans z.dl cv.snd⟩
  have y := rf r2 ⟨d2,ul,jr,Int.le_trans z.right cv.rot,Int.le_trans z.ar cv.fst,sy⟩
  rw [u.size]
  exact Int.le_trans (Int.add_le_add x y) r3

end Rotation


/- Conclusions -/

namespace Rotation
variable {m u d : Nat} {p l k a b i j t s x y r q : Int}

variable {L R P : Row}

/-- Bound (2), for the numerical data of a decomposition. -/
theorem Tree.rotated (q : Tree P) : Fits P := by
  induction q with
  | one =>
    intro _ _ _ _ _ _ st _
    exact st.one
  | @flip P _ ih =>
    intro m p l k a b st h
    rw [U_symm]
    exact ih st.flip h.flip
  | @join L R P g h v z x y =>
    exact normalize (Fixed.join g.fixed h.fixed v z.base)
      (fun st cv ac => z.combine g.fixed h.fixed x y st cv ac)

/-- A single rotated measurement with one of the two original
hemispheres. No bound is imposed on the opposite hemisphere. -/
theorem Tree.pair (q : Tree P) (d : P.dim≤m) :
    P.size≤G m P.rot P.cup P.fst := by
  have h := q.fixed.valid
  have w : State m P.rot P.cup m P.fst P.rot := by
    cases h;constructor <;> omega
  have c : Covers P m P.rot P.cup m P.fst P.rot := by
    cases h;constructor <;> omega
  exact Int.le_trans (q.rotated w c) U_below

/-- Bound (1) for a single arbitrary measurement. -/
theorem Tree.one_side (q : Tree P) (d : P.dim≤m) : P.size≤B m P.rot :=
  Int.le_trans (q.pair d) G_bound

/-- Two independently aligned sets. -/
theorem external_join (f : Tree L) (g : Tree R) (u : L.dim≤m) (v : R.dim≤m)
    (t : L.rot+R.rot<m) : L.size+R.size≤2^m := by
  have e := Int.add_le_add (f.one_side u) (g.one_side v)
  have w := B_mono (m:=m) (p:=R.rot) (q:=(m:Int)-1-L.rot) (by omega)
  have x := B_pair (m:=m) (p:=L.rot) (q:=(m:Int)-1-L.rot) (by omega)
  unfold T at x
  omega

end Rotation

