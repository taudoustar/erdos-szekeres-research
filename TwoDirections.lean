import RotationBalls
/-!
# Alternating between two directions

Lean 4.24.0, Std. See 两个方向的交替二分.md.

The input is a certificate Two, consisting of integer records of the actual
measurements, the inequalities at each split and, in the exceptional case,
the common-cut data from RotationBalls. The planar arguments producing
these certificates are in the note. No bound on the number of changes
of direction, the depth or the radii is imposed by the counting proof.
-/

/- Lattice path counts -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}

/-- A lattice path from (0,0) using s and t steps of the two types. -/
def path (s t : Int) := F 0 (s+t).toNat s t

theorem left_neg (g : s<0) : path s t = 0 := F_minus g

theorem path_swap : path s t = path t s := by
  rw [path,path,Int.add_comm t s,F_symm]

theorem right_neg (g : t<0) : path s t = 0 := by rw [path_swap,left_neg g]

theorem path_nn : 0≤path s t := F_nonneg

theorem path_split (h : 0<s+t) : path s t = path (s-1) t + path s (t-1) := by
  unfold path
  rw [show (s+t).toNat=(s-1+t).toNat+1 by omega,
    show s+(t-1)=s-1+t by omega,apart]

theorem path_l0 (h : 0≤t) : path 0 t=1 := by
  unfold path
  rw [F_contain (by omega),B_zero]

theorem path_r0 (h : 0≤s) : path s 0=1 := by rw [path_swap,path_l0 h]

theorem climb {P : Int → Prop} (a : P x) (h : x≤y)
    (step : ∀ i, x≤i → i<y → P i → P (i+1)) : P y := by
  suffices ∀ n : Nat, x+n≤y → P (x+n) by
    have w := this (y-x).toNat (by omega)
    rwa [show x+↑(y-x).toNat=y by omega] at w
  intro n
  induction n with
  | zero => intro;simpa using a
  | succ n ih =>
    intro u
    rw [Int.natCast_succ,← Int.add_assoc]
    exact step _ (by omega) (by omega) (ih (by omega))

theorem path_mono (h : s≤t) : path s y ≤ path t y := by
  by_cases u : s<0
  · rw [left_neg u];exact path_nn
  by_cases v : y<0
  · rw [right_neg v,right_neg v];omega
  apply climb (P:=fun i => path s y ≤ path i y) (Int.le_refl _) h
  intro i g _ ih
  rw [path_split (s:=i+1) (by omega),show i+1-1=i by omega]
  have := path_nn (s:=i+1) (t:=y-1)
  omega

theorem path_pos (a : 0≤s) (b : 0≤t) : 0<path s t := by
  have c := path_mono (y:=t) a
  rw [path_l0 b] at c
  omega

theorem cor_pure (h : p+l≠n) : corner 0 n p l=0 := by
  rcases Int.lt_or_gt_of_ne h with z | z
  · unfold corner
    rw [F_min (by omega), F_min (by omega), F_min (by omega),F_min (by omega)]
    omega
  · unfold corner
    rw [F_opp (by omega),F_opp (by omega),F_opp (by omega),F_opp (by omega)]
    omega

theorem rectangle (h : p=x+y) (g : l=x+(n:Int)-y) :
    corner m n p l = path x (m-x)*path y (n-y) := by
  induction m generalizing x p l with
  | zero =>
    by_cases e : x=0
    · have f : p+l=n := by omega
      rw [cor_min f,e,show ((0:Nat):Int)-0=0 by omega,
          path_l0 (by omega),Int.one_mul,path,
          show (y+(↑n-y)).toNat=n by omega,show y=p by omega,
          show (n:Int)-p=l by omega]
    · rw [cor_pure (by omega)]
      rcases Int.lt_or_gt_of_ne e with i | i
      · rw [left_neg i,Int.zero_mul]
      · rw [right_neg (by omega),Int.zero_mul]
  | succ m ih =>
    rw [cor_a,ih h g,ih (x:=x-1) (by omega) (by omega),
        path_split (s:=x) (t:=↑(m+1:Nat)-x) (by omega),
        show (m:Int)-(x-1)=↑(m+1:Nat)-x by omega,
        show ↑(m+1:Nat)-x-1=(m:Int)-x by omega,Int.add_mul]
    omega

end Rotation.Axes


/- The ratio inequality -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}

theorem path_balance (hs : 0≤s) (ht : 0≤t) :
    t*path s t=(s+t)*path s (t-1) := by
  suffices ∀ n : Nat, ∀ i j : Int, 0≤i → 0≤j → i+j=n →
      j*path i j=(i+j)*path i (j-1) from
    this (s+t).toNat s t hs ht (by omega)
  intro n
  induction n with
  | zero =>
    intro i j a b e
    rw [show i=0 by omega,show j=0 by omega];simp
  | succ n ih =>
    intro i j a b e
    by_cases z : j=0
    · rw [z,right_neg (t:=0-1) (s:=i) (by omega)];simp
    by_cases y : i=0
    · rw [y,path_l0 b,path_l0 (by omega),Int.zero_add]
    have q := ih (i-1) j (by omega) b (by omega)
    have r := ih i (j-1) a (by omega) (by omega)
    rw [show i-1+j=i+j-1 by omega] at q
    rw [show i+(j-1)=i+j-1 by omega,Int.sub_mul j 1,
      Int.one_mul] at r
    have f : (i+j-1)*path i (j-1) = (i+j-1)*(path (i-1) (j-1)+path i (j-1-1)) := by
      rw [path_split (s:=i) (t:=j-1) (by omega)]
    rw [Int.mul_add] at f
    rw [path_split (s:=i) (t:=j) (by omega),Int.mul_add]
    rw [Int.sub_mul (i+j) 1, Int.one_mul] at f
    omega

theorem ratio_step (hu : 0≤u) (uv : u≤z) (hs : 0≤s) :
    path u (s+1)*path z s ≤ path u s*path z (s+1) := by
  have l1 := path_balance hu (t:=s+1) (by omega)
  have l2 := path_balance (s:=z) (by omega) (t:=s+1) (by omega)
  rw [show s+1-1=s by omega] at l1 l2
  apply Int.le_of_mul_le_mul_left _ (show 0<s+1 by omega)
  rw [← Int.mul_assoc,l1,Int.mul_left_comm (s+1) (path u s),l2,
    Int.mul_assoc,Int.mul_left_comm (path u s) (z+(s+1))]
  exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.mul_nonneg path_nn path_nn)

theorem ratio (hu : 0≤u) (uv : u≤z) (hs : 0≤s) (st : s≤t) :
    path u t*path z s ≤ path u s*path z t := by
  apply climb (P:=fun j => path u j*path z s ≤ path u s*path z j) (Int.le_refl _) st
  intro j a _ ih
  have h := ratio_step hu uv (s:=j) (by omega)
  have r := Int.mul_le_mul_of_nonneg_right h (path_nn (s:=z) (t:=s))
  have q := Int.mul_le_mul_of_nonneg_right ih (path_nn (s:=z) (t:=j+1))
  apply Int.le_of_mul_le_mul_right _ (path_pos (s:=z) (t:=j) (by omega) (by omega))
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at r q ⊢
  exact Int.le_trans r q

end Rotation.Axes


/- A prefix count at fixed weight -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}


def layer (m : Nat) (r : Int) := B m r-B m (r-1)

theorem S_comp (h : x+y=m) (g : l+k+1=m) :
    S m x r l + S m y r k = layer m r := by
  have a := comp (p:=r) h g
  have b := comp (p:=r-1) h g
  unfold layer S
  omega

theorem S_exact (w : m=n+e) (h : d=e) :
    S m d r l = shell n e r l := by
  unfold S shell
  rw [posball h w,posball h w]

theorem S_skip (h : 0≤d) (g : d≤m) (z : (r+l-d)%2≠0) :
    S m d r l=S m d r (l-1) := by
  have eq : m=m-d.toNat+d.toNat := by omega
  have h' : d=d.toNat := by omega
  rw [S_exact eq h',S_exact eq h']
  have c := cor_even (u:=m-d.toNat) (d:=d.toNat) (p:=r) (l:=l) (by omega)
  unfold shell
  unfold corner at c
  omega

theorem S_full (g : m≤r+l) (z : 2*(m:Int)≤r+l+d) :
    S m d r l = layer m r := by
  by_cases h : m≤d
  · unfold S layer
    rw [capped h,capped h,F_opp (by omega),F_opp (by omega)]
    omega
  have w := S_comp (r:=r) (x:=d) (y:=↑m-d) (l:=l) (k:=↑m-1-l)
    (m:=m) (by omega) (by omega)
  have c : S m (↑m-d) r (↑m-1-l)=0 := by
    rw [S_eq]
    unfold shell
    rw [F_symm,F_symm (p:=r-1),F_contain (by omega),F_contain (by omega)]
    omega
  omega

/-- Words with m-k ones, at most x of them among the first x+a positions.
    We use it for x≥0, a≤k and x+k≤m. -/
def count (m : Nat) (k x a : Int) := S m (↑m-x-a) (↑m-k) (k+x-a)

theorem count_up (x0 : 0≤x) (xu : x+k≤m) (ak : a≤k) :
    S m (↑m-x-a) (↑m-k) (k+x-a+1)=count m k x a := by
  unfold count
  by_cases j : (m:Int)-x-a≤m
  · rw [S_skip (l:=k+x-a+1) (by omega) j (by omega),show k+x-a+1-1=k+x-a by omega]
  · rw [S_full (by omega) (by omega), S_full (by omega) (by omega)]

theorem count_all (x0 : 0≤x) (a0 : a≤0) :
    count m k x a = layer m (↑m-k) :=
  S_full (by omega) (by omega)

theorem count_more (h : x+a≤m) :
    count m k x a ≤ count (m+1) k x a := by
  let d := min m (↑m-x-a).toNat
  have e : m+1-min (m+1) (↑(m+1:Nat)-x-a).toNat=m-d := by unfold d;omega
  have f : min (m+1) (↑(m+1:Nat)-x-a).toNat=d+1 := by unfold d;omega
  unfold count
  rw [S_eq,S_eq,e,f]
  have p := shell_nn (u:=m-d) (d:=d) (p:=↑(m+1:Nat)-k) (l:=k+x-a-1)
  unfold shell at *
  rw [apart,apart,show ↑(m+1:Nat)-k-1=↑m-k by omega]
  rw [show ↑(m+1:Nat)-k-1=↑m-k by omega] at p
  unfold d at *
  omega

theorem count_dim (h : x+a≤e) (g : e≤m) :
    count e k x a ≤ count m k x a := by
  induction m with
  | zero => rw [show e=0 by omega];omega
  | succ m ih =>
    by_cases z : e=m+1
    · rw [z];omega
    · exact Int.le_trans (ih (by omega)) (count_more (by omega))

end Rotation.Axes


/- Moving a prefix boundary -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}


theorem turn_eq (g : (r+l-e)%2≠0) :
    shell n (e+1) r l-shell (n+1) e r (l-1) = corner n e (r-1) l ∧
    shell (n+1) e r (l+1)-shell n (e+1) r l = corner n e r (l+1) := by
  have h := cor_even (u:=n) (p:=r-1) (l:=l-1) (d:=e) (by omega)
  have z := cor_even (u:=n) g
  unfold shell
  simp only [alike,apart,show l+1-1=l by omega]
  unfold corner at *
  rw [show l+1-1=l by omega]
  omega

theorem count_turn (h : 0≤x+a) (z : x+a<m) :
    count m k x a-count m k x (a+1) =
      path x a * path (↑m-k-x-1) (k-a) ∧
    count m k (x+1) a-count m k x a =
      path (x+1) (a-1) * path (↑m-k-x-1) (k-a) := by
  let n := (x+a).toNat
  let e := (↑m-x-a-1).toNat
  have hn : x+a=n := by unfold n;omega
  have he : ↑m-x-a-1=e := by unfold e;omega
  have g := turn_eq (n:=n) (e:=e) (r:=↑m-k) (l:=k+x-a) (by omega)
  rw [rectangle (x:=x) (y:=↑m-k-x-1) (by omega) (by omega),
    rectangle (x:=x+1) (y:=↑m-k-x-1) (by omega) (by omega),
    show (n:Int)-x=a by omega,show (n:Int)-(x+1)=a-1 by omega,
    show (e:Int)-(↑m-k-x-1)=k-a by omega] at g
  unfold count
  rw [S_exact (n:=n) (e:=e+1) (by omega) (by omega),
    S_exact (n:=n+1) (e:=e) (by omega) (by omega),
    S_exact (n:=n+1) (e:=e) (by omega) (by omega),
    show k+x-(a+1)=k+x-a-1 by omega,
    show k+(x+1)-a=k+x-a+1 by omega]
  exact g

theorem count_balance (hs : x+k≤m) (h : 0≤x) (b : a≤k) :
    count m k x a+count m k (↑m-k-x-1) (k-a+1)=layer m (↑m-k) := by
  rw [← count_up h hs b]
  unfold count
  apply S_comp <;> omega

theorem count_base (f : ↑e=x+u+k) (x0 : 0≤x) (u0 : 0≤u)
    (h0 : 0≤h) (hk : h≤k) :
    count e k x h+count e k u (k-h)-layer e (↑e-k)=path x h*path u (k-h) := by
  let n := (x+h).toNat
  let w := (u+k-h).toNat
  have hn : x+h=n := by unfold n;omega
  have hw : u+k-h=w := by unfold w;omega
  have b := S_comp (m:=e) (r:=↑e-k) (x:=↑e-x-h) (y:=↑e-u-(k-h))
    (l:=k+x-h-1) (k:=k+u-(k-h)) (by omega) (by omega)
  unfold count
  rw [← b,S_exact (n:=n) (e:=w) (by omega) (by omega),
    S_exact (l:=k+x-h-1) (n:=n) (e:=w) (by omega) (by omega)]
  have j := rectangle (m:=n) (n:=w) (p:=↑e-k) (l:=k+x-h) (x:=x) (y:=u)
    (by omega) (by omega)
  rw [show (n:Int)-x=h by omega,show (w:Int)-u=k-h by omega] at j
  unfold shell
  unfold corner at j
  omega

end Rotation.Axes


/- Intermediate cuts -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}


def net (m : Nat) (k x u a h : Int) :=
  count m k x a + count m k u (k-h) - layer m (↑m-k)

/-- Sum the costs of the intermediate cuts, charging them all the
    largest left factor.  The right factors telescope. -/
theorem costs (x0 : 0≤x) (h0 : 0≤h) (hk : h<k) (xz : x≤z)
    (ze : z+k<m) :
    count m k z (h+1)-count m k x (h+1) ≤
      path z h * (path (↑m-k-x-1) (k-h)-path (↑m-k-z-1) (k-h)) := by
  apply climb (P:=fun i => count m k i (h+1)-count m k x (h+1) ≤
      path z h * (path (↑m-k-x-1) (k-h)-path (↑m-k-i-1) (k-h)))
    (by simp) xz
  intro i g j ih
  have t := (count_turn (m:=m) (x:=i) (a:=h+1) (k:=k)
    (by omega) (by omega)).2
  rw [show h+1-1=h by omega,show k-(h+1)=k-h-1 by omega] at t
  have p := Int.mul_le_mul_of_nonneg_right (path_mono (y:=h) (s:=i+1) (t:=z)
    (by omega)) (path_nn (s:=↑m-k-i-1) (t:=k-h-1))
  have f := path_split (s:=↑m-k-i-1) (t:=k-h) (by omega)
  rw [show ↑m-k-i-1-1=↑m-k-(i+1)-1 by omega] at f
  have w := congrArg (fun v => path z h*v) f
  dsimp only at w
  rw [Int.mul_add] at w
  rw [Int.mul_sub] at ih ⊢
  omega

theorem net_base (f : ↑e=x+u+k) (em : e<m) (x0 : 0≤x) (u0 : 0≤u)
    (h0 : 0≤h) (hk : h<k) (a : z=↑m-k-u-1) (b : j=↑m-k-x-1) :
    path j (k-h) * net e k x u h h ≤
    path u (k-h) * net m k x u h h +
      (path j (k-h)-path u (k-h))*(path z h*path u (k-h)) := by
  have b0 := count_base f x0 u0 h0 (Int.le_of_lt hk)
  have c := costs (m:=m) (z:=z) x0 h0 hk (by omega) (by omega)
  have t := (count_turn (m:=m) (k:=k) (x:=x) (a:=h) (by omega) (by omega)).1
  have d := count_balance (m:=m) (k:=k) (x:=z) (a:=h+1)
    (by omega) (by omega) (by omega)
  rw [show ↑m-k-z-1=u by omega,show k-(h+1)+1=k-h by omega] at d
  rw [← b,show ↑m-k-z-1=u by omega] at c
  rw [← b] at t
  have v : path x h*path j (k-h) ≤
      net m k x u h h + path z h*(path j (k-h)-path u (k-h)) := by
    unfold net
    omega
  have l := Int.mul_le_mul_of_nonneg_left v (path_nn (s:=u) (t:=k-h))
  rw [Int.mul_add] at l
  unfold net at *
  rw [b0]
  simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at l ⊢
  exact l

end Rotation.Axes


/- Two adjacent choices -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}


theorem net_step (f : ↑e=x+u+k) (em : e<m) (x0 : 0≤x) (u0 : 0≤u)
    (a0 : 0≤a) (ah : a<h) (hk : h<k) (b : j=↑m-k-x-1) :
    path j (k-h)*(net e k x u a h-net e k x u (a+1) h) ≤
    path u (k-h)*(net m k x u a h-net m k x u (a+1) h) := by
  have r := ratio (z:=j) (s:=k-h) (t:=k-a) u0 (by omega) (by omega) (by omega)
  have d := Int.mul_le_mul_of_nonneg_right (path_mono (s:=↑e-k-x-1) (t:=u) (y:=k-a)
    (by omega)) (path_nn (s:=j) (t:=k-h))
  have l := Int.mul_le_mul_of_nonneg_left (Int.le_trans d r) (path_nn (s:=x) (t:=a))
  have y (n : Nat) (en : e≤n) :
      net n k x u a h-net n k x u (a+1) h =
      path x a*path (↑n-k-x-1) (k-a) := by
    have := (count_turn (m:=n) (k:=k) (x:=x) (a:=a) (by omega) (by omega)).1
    unfold net
    omega
  rw [y e (by omega),y m (by omega),← b]
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at l ⊢
  exact l

theorem net_bound (f : ↑e=x+u+k) (em : e<m) (x0 : 0≤x) (u0 : 0≤u)
    (a0 : 0≤a) (ah : a≤h) (hk : h<k) (g : z=↑m-k-u-1) (b : j=↑m-k-x-1) :
    path j (k-h)*net e k x u a h ≤
    path u (k-h)*net m k x u a h +
      (path j (k-h)-path u (k-h))*(path z h*path u (k-h)) := by
  have bs := net_base f em x0 u0 (h:=h) (by omega) hk g b
  let P (v : Int) := path j (k-h)*net e k x u (-v) h ≤
      path u (k-h)*net m k x u (-v) h +
        (path j (k-h)-path u (k-h))*(path z h*path u (k-h))
  suffices P (-a) by simpa [P] using this
  apply climb (x:=-h) (P:=P) (by simpa [P] using bs) (by omega)
  intro i g1 g2 ih
  have v := net_step f em x0 u0 (a:=-(i+1)) (by omega) (by omega) hk b
  rw [show -(i+1)+1 = -i by omega,Int.mul_sub,Int.mul_sub] at v
  unfold P at *
  omega

theorem two_choices (f : ↑e=x+u+k) (em : e<m) (x0 : 0≤x) (u0 : 0≤u)
    (h0 : 0≤h) (ak : a≤k) (ah : a≤h) (g : z=↑m-k-u-1) :
    net e k x u a h ≤ net m k x u a h ∨
    (e+1<m ∧ h<k ∧ net e k x u a h ≤ path z h*path u (k-h)) := by
  by_cases c : a≤0
  · left
    have := count_dim (k:=k) (x:=u) (a:=k-h) (e:=e) (m:=m) (by omega) (by omega)
    unfold net
    rw [count_all x0 c, count_all x0 c]
    omega
  by_cases d : k≤h
  · left
    have := count_dim (k:=k) (x:=x) (a:=a) (e:=e) (m:=m) (by omega) (by omega)
    unfold net
    rw [count_all (x:=u) u0 (by omega),count_all (x:=u) u0 (by omega)]
    omega
  let j := (m:Int)-k-x-1
  have t := net_bound f em x0 u0 (by omega) ah (by omega) g (j:=j) rfl
  have m1 : u≤j := by unfold j;omega
  have w := path_mono (y:=k-h) m1
  have p := path_pos (t:=k-h) u0 (by omega)
  by_cases y : net e k x u a h ≤ net m k x u a h
  · exact Or.inl y
  right
  have v := Int.mul_lt_mul_of_pos_left (Int.lt_of_not_ge y) p
  have u1 : u<j := by
    apply Classical.byContradiction
    intro hh
    rw [show j=u by omega,Int.sub_self,Int.zero_mul] at t
    omega
  refine ⟨by unfold j at u1;omega, by omega, ?_⟩
  apply Classical.byContradiction
  intro i
  have l := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt (Int.lt_of_not_ge i))
    (show 0≤path j (k-h)-path u (k-h) by omega)
  rw [Int.sub_mul _ _ (net e k x u a h)] at l
  omega

end Rotation.Axes


/- Dimensional increments and the circular score -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}


theorem G_delta (g : 0≤a) :
    G (m+1) p l a = G m p l a + G m (p-1) (l-1) (a-1) := by
  by_cases h : p+l-2*a≤0
  · unfold G
    rw [outset h,outset h,outset (by omega),alike]
  by_cases f : m+1≤p+l-2*a
  · unfold G
    rw [capped (by omega),capped (by omega),capped (by omega),
      F_opp (by omega),F_opp (by omega),F_opp (by omega),B_step,B_step,T_step]
    omega
  · exact G_add (by omega) (by omega)

theorem G_dim (g : 0≤a) : G m p l a ≤ G (m+1) p l a := by
  rw [G_delta g]
  have t : 0≤G m (p-1) (l-1) (a-1) := F_nonneg
  omega

theorem G_compare (e0 : e≤m) (g : 0≤a) (h : a≤b) :
    G m p l a-G e p l a ≤ G m p l b-G e p l b := by
  induction m with
  | zero => rw [show e=0 by omega];omega
  | succ m ih =>
    by_cases u : e=m+1
    · rw [u];omega
    have t := ih (by omega)
    have s := G_a (m:=m) (p:=p-1) (l:=l-1) (a:=a-1) (b:=b-1) (by omega)
    rw [G_delta g,G_delta (m:=m) (a:=b) (by omega)]
    omega

theorem U_dim (e : l+k=↑(m+1:Nat)) (a0 : 0≤a) (b0 : 0≤b) (h : p≤a+b) :
    U m p l k a b ≤ U (m+1) p l k a b := by
  have s := split_ball (m:=m) (p:=p-1) (l:=l-1) (r:=k-1)
    (a:=a-1) (b:=p-a-1) (by omega) (by omega)
  have z := G_a (m:=m) (p:=p-1) (l:=k-1) (a:=p-a-1) (b:=b-1) (by omega)
  unfold U
  rw [G_delta a0,G_delta (a:=b) b0,B_step]
  omega

/-- The four semicircles l,p,k,q alternate around the circle.
    Their successive overlaps have bounds a,b,c,d. -/
def Q (m : Nat) (l p k q a b c d : Int) :=
  T m + (G m l p a + G m p k b + G m k q c + G m q l d)
     - (B m l+B m p+B m k+B m q)

theorem turn : Q m l p k q a b c d = Q m p k q l b c d a := by unfold Q;omega

theorem half : Q m l p k q a b c d = Q m k q l p c d a b := by unfold Q;omega

theorem mirror : Q m l p k q a b c d = Q m l q k p d c b a := by
  unfold Q
  rw [G_symm (p:=l) (l:=p),G_symm (p:=p) (l:=k),G_symm (p:=k) (l:=q),
      G_symm (p:=q) (l:=l)]
  omega

theorem Q_U : Q m l p k q a b c d = U m p l k a b + U m q k l c d -
    (B m l+B m k-T m) := by
  unfold Q U
  rw [G_symm (p:=l) (l:=p),G_symm (p:=k) (l:=q)]
  omega

theorem Q_one (g : a+d+1=l) (w : m≤p+q) :
    Q m (l-1) p k q a b c d ≤ Q m l p k q a b c d := by
  have t := U_one (m:=m) (l:=p) (k:=q) g w
  unfold Q
  unfold U at t
  rw [G_symm (p:=q) (l:=l-1),G_symm (p:=q) (l:=l)]
  omega

theorem Q_dim (e : l+k=↑(m+1:Nat)) (a0 : 0≤a) (b0 : 0≤b) (c0 : 0≤c)
    (d0 : 0≤d) (h : p≤a+b) (g : q≤c+d) :
    Q m l p k q a b c d ≤ Q (m+1) l p k q a b c d := by
  rw [Q_U,Q_U,B_step,B_step,T_step]
  have t := U_dim e a0 b0 h
  have v := U_dim (m:=m) (l:=k) (k:=l) (by omega) c0 d0 g
  have r := B_pair (m:=m) (p:=l-1) (q:=k-1) (by omega)
  omega

end Rotation.Axes


/- Recovering the word model from the score -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}


theorem Q_net (x0 : 0≤x) (b0 : 0≤b) (xu : x+k≤m)
    (y : x+b+1=p) (f : u+h=q) :
    Q m (↑m-k) p k q x b h u = net m k x u (k-b) h := by
  let r := (m:Int)-k
  have w := split_ball (m:=m) (p:=p) (l:=r-1) (r:=k)
    (a:=x) (b:=b) (by unfold r;omega) y
  have t := split_ball (m:=m) (p:=q) (l:=r-1) (r:=k)
    (a:=u-1) (b:=h) (by unfold r;omega) (by omega)
  rw [G_symm (l:=r-1)] at w
  rw [G_symm (l:=r-1),G_symm (l:=k)] at t
  have s := B_pair (m:=m) (p:=r-1) (q:=k) (by unfold r;omega)
  have a : G m r p x-G m (r-1) p x=count m k x (k-b) := by
    rw [G_up,← count_up x0 xu (a:=k-b) (by omega),
      show r+p-2*x-1=↑m-x-(k-b) by unfold r;omega,show p=k+x-(k-b)+1 by omega]
  have z : G m r q u-G m (r-1) q (u-1)=count m k u (k-h) := by
    rw [G_prev (p:=r-1)]
    unfold count S G
    rw [show r-1+q-2*(u-1)-1=r+q-2*u by omega,
      show r+q-2*u=↑m-u-(k-h) by unfold r;omega,show q=k+u-(k-h) by omega]
  unfold r at *
  unfold net layer Q
  rw [G_symm (p:=q) (l:=↑m-k)]
  omega

theorem Q_alt (u0 : 0≤u) (h0 : 0≤h) (hk : h<k) (zu : u+k<m)
    (y : x+b+1=p) (f : u+h=q) :
    Q m (↑m-k-1) p k q x b h u = path (↑m-k-u-1) h*path u (k-h) := by
  let r := (m:Int)-k-1
  let D := r+q-2*u
  have rd : r+k+1=m := by unfold r;omega
  have d0 : 0≤D := by unfold D;omega
  have dm : D<m := by unfold D;omega
  have w := split_ball (m:=m) (p:=p) (l:=r) (r:=k) rd y
  have t := split_ball (m:=m) (p:=q) (l:=r) (r:=k)
    (a:=u-1) (b:=h) rd (by omega)
  rw [G_symm (l:=r)] at w
  rw [G_symm (l:=r),G_symm (l:=k)] at t
  have s := B_pair (m:=m) (p:=r) (q:=k) rd
  have z : G m r q u-G m r q (u-1) = path (↑m-k-u-1) h*path u (k-h) := by
    rw [G_prev (a:=u-1),show r+q-2*(u-1)-1=D+1 by unfold D;omega]
    change ball m D r q - _ = _
    rw [move_center d0 dm,rectangle (x:=u) (y:=↑m-k-u-1) (by omega)
      (by unfold D at *;omega),
      show (↑(m-D.toNat-1):Int)-u=k-h by unfold D at *;omega,
      show (D.toNat:Int)-(↑m-k-u-1)=h by unfold D at *;omega,Int.mul_comm]
    omega
  unfold Q
  rw [G_symm (p:=q) (l:=↑m-k-1)]
  unfold r at *
  omega

theorem Q_compare (g : e≤m) (b0 : 0≤i) (c0 : 0≤j) (bi : i≤b) (cj : j≤c) :
    Q m l p k q x i j u-Q e t p k q x i j u ≤
    Q m l p k q x b c u-Q e t p k q x b c u := by
  have w := G_compare (p:=p) (l:=k) g b0 bi
  have z := G_compare (p:=k) (l:=q) g c0 cj
  unfold Q
  omega

end Rotation.Axes


/- An overrun in a semicircle bound -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}


/-- The two adjacent choices for the first radius in (6). -/
theorem Q_gap (f : ↑e=x+u+k) (em : e<m) (x0 : 0≤x) (u0 : 0≤u)
    (wide : m≤p+q) (px : x<p) (qu : u<q) (bp : p≤x+b+1) (cq : q≤u+c) :
    Q e (x+u) p k q x b c u ≤ Q m (↑m-k) p k q x b c u ∨
    (e+1<m ∧ Q e (x+u) p k q x b c u ≤ Q m (↑m-k-1) p k q x b c u) := by
  let i := p-1-x
  let h := q-u
  have y : x+i+1=p := by unfold i;omega
  have g : u+h=q := by unfold h;omega
  have b0 : 0≤i := by omega
  have c0 : 0≤h := by omega
  have ib : i≤b := by omega
  have hc : h≤c := by omega
  have t := two_choices f em x0 u0 c0 (a:=k-i) (by omega) (by omega)
    (z:=↑m-k-u-1) rfl
  rw [← Q_net (m:=e) (k:=k) x0 b0 (by omega) y g,
      ← Q_net (m:=m) (k:=k) x0 b0 (by omega) y g, show ↑e-k=x+u by omega] at t
  rcases t with t | ⟨t,r,w⟩
  · have j := Q_compare (k:=k) (x:=x) (u:=u) (p:=p) (q:=q) (l:=↑m-k)
      (t:=x+u) (Nat.le_of_lt em) b0 c0 ib hc
    left;omega
  · rw [← Q_alt (m:=m) u0 c0 r (by omega) y g] at w
    have j := Q_compare (k:=k) (x:=x) (u:=u) (p:=p) (q:=q) (l:=↑m-k-1)
      (t:=x+u) (Nat.le_of_lt em) b0 c0 ib hc
    right;omega

theorem G_cover (u0 : 0≤u) (e : ↑m+u≤p+l) :
    G m p l u = B m p+B m l-T m := by
  have w := comp (m:=m) (x:=p+l-2*u) (y:=↑m-(p+l-2*u)) (p:=p)
    (l:=l) (r:=↑m-l-1) (by omega) (by omega)
  have q := B_pair (m:=m) (p:=l) (q:=↑m-l-1) (by omega)
  unfold ball at w
  rw [F_symm (l:=↑m-l-1),F_contain (p:=↑m-l-1) (by omega),
      Nat.sub_add_cancel (Nat.min_le_left m _)] at w
  unfold G ball
  omega

theorem Q_short (h : l+k=m) (u0 : 0≤u) (px : p≤x) (xl : x≤l)
    (t : k+u≤q) (kc : k≤c) :
    Q m l p k q x b c u=G m p k b := by
  unfold Q
  rw [G_other (by omega) px,G_inner (p:=k) (by omega) kc,
      G_cover (p:=q) u0 (by omega)]
  omega

theorem Q_reduce (e : l+k=↑(m+1:Nat)) (sum : x+u+1=l) (h : ↑(m+1:Nat)≤p+q)
    (x0 : 0≤x) (u0 : 0≤u) (b0 : 0≤b) (c0 : 0≤c)
    (pb : p≤x+b) (qc : q≤u+c) :
    Q m (l-1) p k q x b c u ≤ Q (m+1) l p k q x b c u := by
  by_cases g : p≤x
  · rw [Q_short (by omega) u0 g (by omega) (by omega) (by omega),
        Q_short e u0 g (by omega) (by omega) (by omega)]
    exact G_dim b0
  by_cases r : q≤u
  · rw [mirror,mirror (m:=m+1),Q_short (by omega) x0 r (by omega) (by omega) (by omega),
        Q_short e x0 r (by omega) (by omega) (by omega)]
    exact G_dim c0
  have f := Q_gap (e:=m) (m:=m+1) (k:=k) (b:=b) (by omega) (by omega)
    x0 u0 h (by omega) (by omega) (by omega) qc
  rw [show x+u=l-1 by omega,show ↑(m+1:Nat)-k=l by omega] at f
  omega

end Rotation.Axes


/- The numerical data -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}


/-- Numerical data of a point set. The dimension is the maximum
    number of points in convex position, minus one. -/
structure Frame where
  size : Int
  dim : Int
  l : Int
  p : Int
  k : Int
  q : Int
  a : Int
  b : Int
  c : Int
  d : Int

def Frame.turn (P : Frame) : Frame :=
  ⟨P.size,P.dim,P.p,P.k,P.q,P.l,P.b,P.c,P.d,P.a⟩

def Frame.half (P : Frame) : Frame :=
  ⟨P.size,P.dim,P.k,P.q,P.l,P.p,P.c,P.d,P.a,P.b⟩

def Frame.mirror (P : Frame) : Frame :=
  ⟨P.size,P.dim,P.l,P.q,P.k,P.p,P.d,P.c,P.b,P.a⟩

def leaf : Frame := ⟨1,0,0,0,0,0,0,0,0,0⟩

structure Sane (P : Frame) : Prop where
  l0 : 0≤P.l
  p0 : 0≤P.p
  k0 : 0≤P.k
  q0 : 0≤P.q
  a0 : 0≤P.a
  b0 : 0≤P.b
  c0 : 0≤P.c
  d0 : 0≤P.d
  lh : P.l≤P.dim
  ph : P.p≤P.dim
  kh : P.k≤P.dim
  qh : P.q≤P.dim
  ls : P.l≤P.d+P.a
  ps : P.p≤P.a+P.b
  ks : P.k≤P.b+P.c
  qs : P.q≤P.c+P.d
  lk : P.dim≤P.l+P.k
  pq : P.dim≤P.p+P.q

structure Reg (m : Nat) (l p k q a b c d : Int) : Prop where
  lk : m≤l+k
  pq : m≤p+q
  ls : l≤d+a
  ps : p≤a+b
  ks : k≤b+c
  qs : q≤c+d

structure Bounds (P : Frame) (m : Nat) (l p k q a b c d : Int) : Prop where
  dim : P.dim≤m
  hl : P.l≤l
  hp : P.p≤p
  hk : P.k≤k
  hq : P.q≤q
  ha : P.a≤a
  hb : P.b≤b
  hc : P.c≤c
  hd : P.d≤d

/-- Induction hypothesis for the budget strictly below t. -/
def Below (P : Frame) (t : Int) :=
  ∀ {m : Nat} {l p k q a b c d : Int}, a+b+c+d<t →
    Reg m l p k q a b c d → Bounds P m l p k q a b c d →
    P.size≤Q m l p k q a b c d

variable {P L R : Frame}

theorem Sane.turn (h : Sane P) : Sane P.turn := by
  cases h;unfold Frame.turn;constructor <;> dsimp only <;> omega

theorem Sane.half (h : Sane P) : Sane P.half := h.turn.turn

theorem Sane.mirror (h : Sane P) : Sane P.mirror := by
  cases h;unfold Frame.mirror;constructor <;> dsimp only <;> omega

theorem Below.half (h : Below P t) : Below P.half t := by
  intro m l p k q a b c d r s f
  rw [Axes.half]
  have v : Reg m k q l p c d a b := by cases s;constructor <;> omega
  exact h (by omega) v ⟨f.dim,f.hk,f.hq,f.hl,f.hp,f.hc,f.hd,f.ha,f.hb⟩

theorem leaf_sane : Sane leaf := by
  unfold leaf;constructor <;> dsimp only <;> omega

end Rotation.Axes


/- Adjusting one child -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}

variable {P L R : Frame} {v' : Int}

/-- Information for one side after dividing the sector budgets. -/
structure Wing (P : Frame) (t : Int) (m : Nat) (p k q x b c u : Int) : Prop where
  sane : Sane P
  small : Below P t
  strict : x+b+c+u<t
  cv : Bounds P m (x+u) p k q x b c u
  pq : m≤p+q
  ps : p≤x+b+1
  ks : k≤b+c
  qs : q≤c+u

theorem Wing.tight (w : Wing P t m p k q x b c u) (il : P.l≤i)
    (it : i≤x+u) (ik : m≤i+k) : P.size ≤ Q m i p k q x b c u := by
  have sr := w.sane
  have f := w.cv
  have g : Below P t := w.small
  have v := w.strict
  have y := w.pq
  have z := w.ps
  have h := w.ks
  have j := w.qs
  by_cases e : p≤x+b
  · exact g v ⟨ik,y,by omega,e,h,j⟩ {f with hl:=il}
  have pp : P.p≤p-1 := by have := sr.ps;have := f.ha;have := f.hb;omega
  have r : ∀ n : Nat, P.dim≤n → n≤m → n≤p-1+q →
        P.size≤Q n i (p-1) k q x b c u := by
    intro n dn nm pn
    exact g v ⟨by omega,pn,by omega,by omega,h,j⟩ {f with dim:=dn,hl:=il,hp:=pp}
  by_cases b1 : m≤p-1+q
  · have d := r m f.dim (Nat.le_refl _) b1
    rw [turn] at d ⊢
    exact Int.le_trans d (Q_one (by omega) (by omega))
  cases m with
  | zero =>
    have := sr.p0;have := sr.q0;have := f.hq
    omega
  | succ m =>
    have sm := sr.pq
    have sq := f.hq
    have d := r m (by omega) (by omega) (by omega)
    rw [turn] at d ⊢
    apply Int.le_trans d
    have a0 := sr.a0
    have b0 := sr.b0
    have c0 := sr.c0
    have u0 := sr.d0
    have xa := f.ha
    have xb := f.hb
    have xc := f.hc
    have xd := f.hd
    apply Q_reduce <;> omega

theorem Wing.high (w : Wing P t m p k q x b c u)
    (en : m≤x+u+k) (il : P.l≤i) (it : i≤x+u+1) (ik : m≤i+k) :
    P.size≤Q m i p k q x b c u := by
  by_cases h : i≤x+u
  · exact w.tight il h ik
  have d := w.tight w.cv.hl (Int.le_refl _) en
  have z := Q_one (a:=x) (d:=u) (l:=i) (b:=b) (c:=c) (k:=k) (by omega) w.pq
  rw [show i-1=x+u by omega] at z
  exact Int.le_trans d z

theorem Wing.low (w : Wing P t m p k q x b c u)
    (en : x+u+k<m) (px : x<p) (qu : u<q) :
    P.size≤Q m (↑m-k) p k q x b c u ∨
    (x+u+k+1<m ∧ P.size≤Q m (↑m-k-1) p k q x b c u) := by
  let e := (x+u+k).toNat
  have fk := w.cv.hk
  have fl := w.cv.hl
  have kl := w.sane.lk
  have x0 := Int.le_trans w.sane.a0 w.cv.ha
  have u0 := Int.le_trans w.sane.d0 w.cv.hd
  have ge := Int.le_trans w.sane.k0 fk
  have r : ↑e=x+u+k := by unfold e;omega
  have s : Wing P t e p k q x b c u :=
    {w with cv:={w.cv with dim:=by omega}, pq:=by have := w.pq;omega}
  have d := s.tight fl (Int.le_refl _) (by omega)
  have v := Q_gap (c:=c) r (by omega) x0 u0 w.pq px qu w.ps (by have := w.qs;omega)
  omega

end Rotation.Axes


/- Sharing the first pair of radii -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}

variable {P L R : Frame} {v' : Int}

theorem Q_join (f : i+j+1=m) (g : x+y+1=p) (h : u+v'+1=q) :
    Q m i p k q x b c u + Q m j q l p v' d a y = Q m l p k q a b c d := by
  have z := split_ball (m:=m) f g
  have w := split_ball (m:=m) f h
  have t := B_pair (m:=m) f
  rw [G_symm (p:=p) (l:=i)] at z
  rw [G_symm (p:=q) (l:=j)] at w
  unfold Q
  omega

theorem scarce (w : Wing L t m p k q x b c u) (s : Wing R t m q l p v' d a y)
    (g : x+y+1=p) (h : u+v'+1=q) (big : m<l+k) (rk : R.l<k) (lo : x+u+k<m) :
    L.size+R.size≤Q m l p k q a b c d := by
  have v0 := Int.le_trans s.sane.a0 s.cv.ha
  have y0 := Int.le_trans s.sane.d0 s.cv.hd
  have pq := w.pq
  have z : m≤v'+y+l := by omega
  rcases w.low lo (by omega) (by omega) with b1 | ⟨b2,b1⟩
  · have r := s.high (i:=k-1) z (by omega) (by omega) (by omega)
    have f := Int.add_le_add b1 r
    rw [Q_join (by omega) g h] at f
    exact f
  · have r := s.high (i:=k) z (by omega) (by omega) (by omega)
    have f := Int.add_le_add b1 r
    rw [Q_join (by omega) g h] at f
    exact f

theorem divide (w : Wing L t m p k q x b c u) (s : Wing R t m q l p v' d a y)
    (g : x+y+1=p) (h : u+v'+1=q) (big : m<l+k) (ll : L.l<l)
    (rk : R.l<k) (cost : L.l+R.l<m) : L.size+R.size≤Q m l p k q a b c d := by
  by_cases f : x+u+k<m
  · exact scarce w s g h big rk f
  by_cases r : v'+y+l<m
  · rw [half,Int.add_comm]
    exact scarce s w (by omega) (by omega) (by omega) ll r
  have d1 := w.cv.hl
  have d2 := s.cv.hl
  have pq := w.pq
  obtain ⟨i,j,ia,ib,ja,jb,e⟩ := allot (x:=max L.l (↑m-k)) (y:=max R.l (↑m-l))
    (i:=x+u+1) (j:=v'+y+1) (r:=↑m-1) (by omega) (by omega) (by omega) (by omega)
  have p1 := w.high (i:=i) (by omega) (by omega) ib (by omega)
  have p2 := s.high (i:=j) (by omega) (by omega) jb (by omega)
  have u1 := Int.add_le_add p1 p2
  rw [Q_join (by omega) g h] at u1
  exact u1

end Rotation.Axes


/- The ordinary split -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}

variable {P L R : Frame} {v' : Int}

theorem reduce_dim (s : Sane L) (r : Sane R) (w : Reg m l p k q a b c d)
    (u : Bounds L m l p k q a b c d) (v : Bounds R m l p k q a b c d)
    (ll : L.l<l) (rk : R.k<k) (fee : L.l+R.k<m) :
    ∃ n : Nat, n≤m ∧ L.dim≤n ∧ R.dim≤n ∧ L.l+R.k<n ∧ n<l+k ∧
        Q n l p k q a b c d≤Q m l p k q a b c d := by
  by_cases h : m<l+k
  · exact ⟨m,Nat.le_refl _,u.dim,v.dim,fee,h,Int.le_refl _⟩
  have f := w.lk
  have j := s.l0
  have z := r.k0
  cases m with
  | zero => omega
  | succ m =>
    have lt := s.lk
    have rt := r.lk
    have kl := u.hk
    have lr := v.hl
    have a0 := Int.le_trans s.a0 u.ha
    have b0 := Int.le_trans s.b0 u.hb
    have c0 := Int.le_trans s.c0 u.hc
    have d0 := Int.le_trans s.d0 u.hd
    exact ⟨m,by omega,by omega,by omega,by omega,by omega,
      Q_dim (by omega) a0 b0 c0 d0 w.ps w.qs⟩

theorem ordinary (s : Sane L) (r : Sane R) (w : Reg m l p k q a b c d)
    (u : Bounds L m l p k q a b c d) (v : Bounds R m l p k q a b c d)
    (ll : L.l<l) (rk : R.k<k) (fee : L.l+R.k<m)
    (xa : L.a<a) (vc : R.c<c) (left : L.a+R.b<p) (right : L.d+R.c<q)
    (bl : Below L (a+b+c+d)) (br : Below R (a+b+c+d)) :
    L.size+R.size≤Q m l p k q a b c d := by
  obtain ⟨n,nm,nl,nr,nf,nk,nd⟩ := reduce_dim s r w u v ll rk fee
  have ps := w.ps
  have qs := w.qs
  have hp := w.pq
  obtain ⟨x,y,x1,x2,y1,y2,e⟩ := allot (i:=a-1) (r:=p-1)
    (x:=L.a) (by omega) v.hb (by omega) (by omega)
  obtain ⟨z,g,z1,z2,g1,g2,f⟩ := allot (j:=c-1) (r:=q-1)
    (y:=R.c) u.hd (by omega) (by omega) (by omega)
  have h1 : Wing L (a+b+c+d) n p k q x b c z := by
    have ls := s.ls
    exact ⟨s,bl,by omega,⟨nl,by omega,u.hp,u.hk,u.hq,x1,u.hb,u.hc,z1⟩,
       by omega,by omega,w.ks,by omega⟩
  have h2 : Wing R.half (a+b+c+d) n q l p g d a y := by
    have ks := r.ks
    exact ⟨r.half,br.half,by omega,⟨nr,show R.k≤g+y by omega,
      v.hq,v.hl,v.hp,g1,v.hd,v.ha,y1⟩,by omega,by omega,w.ls,by omega⟩
  exact Int.le_trans (divide (R:=R.half) h1 h2 (by omega) (by omega) nk ll rk nf) nd

end Rotation.Axes


/- The singleton estimate -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}

variable {P L R : Frame} {v' : Int}

theorem Reg.turn (h : Reg m l p k q a b c d) : Reg m p k q l b c d a := by
  cases h;constructor <;> omega

theorem Reg.mirror (h : Reg m l p k q a b c d) : Reg m l q k p d c b a := by
  cases h;constructor <;> omega

theorem Bounds.turn (h : Bounds P m l p k q a b c d) :
    Bounds P.turn m p k q l b c d a :=
  ⟨h.dim,h.hp,h.hk,h.hq,h.hl,h.hb,h.hc,h.hd,h.ha⟩

theorem Bounds.mirror (h : Bounds P m l p k q a b c d) :
    Bounds P.mirror m l q k p d c b a :=
  ⟨h.dim,h.hl,h.hq,h.hk,h.hp,h.hd,h.hc,h.hb,h.ha⟩

theorem G_big (f : m≤k) : G m p k b=B m p := by
  have u := G_union (m:=m) (l:=k) (p:=p) (a:=b)
  rw [B_all f] at u
  have v := G_bound (m:=m) (l:=k) (p:=p) (a:=b)
  omega

theorem Q_zero (w : Reg m l p k q a b c d)
    (h : Bounds leaf m l p k q a b c d) (e : l=0) :
    Q m l p k q a b c d=1 := by
  have g := w.lk
  have p0 : 0≤p := h.hp
  have q0 : 0≤q := h.hq
  have a0 : 0≤a := h.ha
  have d0 : 0≤d := h.hd
  have kk : m≤k := by omega
  unfold Q
  rw [e,G_inner p0 a0,G_other q0 d0,G_big kk,G_symm (p:=k) (l:=q),
    G_big kk,B_all kk,B_zero]
  omega

theorem Q_seed (w : Reg m l p k q a b c d)
    (h : Bounds leaf m l p k q a b c d)
    (bl : Below leaf (a+b+c+d)) : 1≤Q m l p k q a b c d := by
  have l0 : 0≤l := h.hl
  have p0 : 0≤p := h.hp
  have k0 : 0≤k := h.hk
  have q0 : 0≤q := h.hq
  by_cases f : m=0
  · unfold Q
    rw [f,G_big (by omega),G_big (by omega),G_big (by omega),G_big (by omega)]
    simp only [T]
    omega
  by_cases z : l=0
  · rw [Q_zero w h z];omega
  by_cases x : p=0
  · rw [turn,Q_zero w.turn h.turn x];omega
  by_cases y : k=0
  · rw [half,Q_zero w.turn.turn h.turn.turn y];omega
  by_cases t : q=0
  · rw [half,turn,Q_zero w.turn.turn.turn h.turn.turn.turn t];omega
  by_cases ac : 0<a ∧ 0<c
  · have r := ordinary leaf_sane leaf_sane w h h (by change 0<l;omega)
      (by change 0<k;omega) (by change 0+0<(m:Int);omega) ac.1 ac.2
      (by change 0+0<p;omega) (by change 0+0<q;omega) bl bl
    change 1+1≤_ at r
    omega
  · have s : Below leaf (b+c+d+a) := by rw [show b+c+d+a=a+b+c+d by omega];assumption
    have r1 := w.ls
    have r2 := w.ps
    have r3 := w.ks
    have r4 := w.qs
    have r := ordinary leaf_sane leaf_sane w.turn h.turn h.turn (by change 0<p;omega)
      (by change 0<q;omega) (by change 0+0<(m:Int);omega)
      (by change 0<b;omega) (by change 0<d;omega)
      (by change 0+0<k;omega) (by change 0+0<l;omega) s s
    change 1+1≤_ at r
    rw [turn]
    omega

theorem leaf_below (n : Nat) : Below leaf n := by
  induction n with
  | zero =>
    intro m l p k q a b c d g _ h
    have a0 : 0≤a := h.ha
    have b0 : 0≤b := h.hb
    have c0 : 0≤c := h.hc
    have d0 : 0≤d := h.hd
    omega
  | succ n ih =>
    intro m l p k q a b c d g w h
    exact Q_seed w h (fun r s v => ih (by omega) s v)

end Rotation.Axes


/- Complementary radii -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}

variable {P L R : Frame} {v' : Int}

theorem C_path (n0 : 0≤p+l) (nm : p+l≤m) : C m p l=path p l :=
  C_tight n0 nm

theorem S_add (dm : d≤m) : S m d p l ≤ S (m+1) d p l := by
  have e : min (m+1) d.toNat=min m d.toNat := by omega
  have t : m+1-min m d.toNat=m-min m d.toNat+1 := by omega
  rw [S_eq,S_eq,e,t]
  have z := shell_nn (u:=m-min m d.toNat) (d:=min m d.toNat) (p:=p-1) (l:=l-1)
  unfold shell at *
  rw [alike,alike]
  omega

theorem S_extend (de : d≤e) (em : e≤m) : S e d p l ≤ S m d p l := by
  induction m with
  | zero => rw [show e=0 by omega];omega
  | succ m ih =>
    by_cases z : e=m+1
    · rw [z];omega
    · exact Int.le_trans (ih (by omega)) (S_add (by omega))

theorem shell_opp (e : p+l=n) (hl : l≤k) :
    shell 0 n p k = path p l := by
  unfold shell path
  rw [show (p+l).toNat=n by omega,F_opp (by omega),F_opp (by omega),
    F_opp (by omega)]
  have v := B_pair (m:=n) (p:=p-1) (q:=l) (by omega)
  omega

theorem S_double (e : p+l=↑n+1) :
    path p l+path (p-1) (l-1) ≤ S (n+2) n p (l+1) := by
  rw [S_exact (n:=2) (e:=n) (by omega) rfl]
  have g : ∀ (v : Nat) (s t : Int), shell (v+1) n s t =
      shell v n s t+shell v n (s-1) (t-1) := by
    intro v s t
    unfold shell
    rw [alike,alike]
    omega
  rw [g,g,g,show l+1-1=l by omega,
    shell_opp (l:=l-1) (by omega) (by omega),shell_opp (l:=l) (p:=p-1)
    (by omega) (by omega),path_split (s:=p) (t:=l) (by omega)]
  have t := shell_nn (u:=0) (d:=n) (p:=p-1-1) (l:=l-1)
  have r := path_mono (s:=l-1) (t:=l) (y:=p-1) (by omega)
  rw [path_swap,path_swap (s:=l)] at r
  omega

theorem U_shell (w : p+q=m) (g : a+d=l) :
    U m l p q a d = S m (p+l-2*a) p l := by
  have r := comp (m:=m) (p:=l) (x:=p+l-2*a) (y:=l+q-2*d) (l:=p-1) (r:=q)
    (by omega) (by omega)
  unfold U
  rw [G_symm (p:=l) (l:=p)]
  unfold G S
  have z : ball m (p+l-2*a) l (p-1) = ball m (p+l-2*a) (p-1) l := F_symm
  omega

/-- With complementary radii, look at the sphere on the q side.
    This also covers r ≥ p. -/
theorem U_slack (hp : 1≤p) (hh : 1≤h) (w : p+q=m) (e : h+p<m) (rh : 1≤r) :
    C m h p + C m (h-1) (p-1) ≤ U m (h+r) p q r h := by
  let n := (p+h-1).toNat
  have en : p+h=↑n+1 := by unfold n;omega
  rw [C_path (by omega) (by omega),C_path (by omega) (by omega),
    path_swap (s:=h),path_swap (s:=h-1)]
  have s := Int.le_trans (S_double en)
    (S_extend (m:=m) (by omega) (by omega))
  rw [show (n:Int)=p+(h+1)-2*1 by omega,
    ← U_shell (a:=1) (d:=h) w (by omega),U_symm,
    U_shell (by omega) (by omega)] at s
  rw [U_symm,U_shell (by omega) (by omega)]
  exact Int.le_trans s (S_grow (by omega) (by omega))

end Rotation.Axes


/- Bounds at a common cut -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}

variable {P L R : Frame} {v' : Int}

theorem cut_small (hi : 0≤i) (hp : 1≤p) (w : i<h) (e : h+p≤m) :
    C m i p+J m h p ≤ C m h p+C m (h-1) (p-1) := by
  unfold J
  rw [show qcut m h p=h-1 by unfold qcut;omega,
    C_Pascal (by omega) hp e]
  have t := C_inc (m:=m) (i:=i) (l:=h-1) (by omega) (Int.le_refl p)
  omega

theorem cut_tight (hi : 0≤i) (hp : 1≤p) (w : i+2≤h) (e : h+p=m) :
    C m i p+J m h p ≤ B m h+B m p-T m := by
  rw [← C_wide (by omega),J,show qcut m h p=h-1 by unfold qcut;omega,
      C_Pascal (l:=h) (k:=p) (by omega) hp (by omega),
      C_Pascal (l:=h-1) (by omega) hp (by omega)]
  have t := C_inc (m:=m) (i:=i) (l:=h-1-1) (by omega) (Int.le_refl p)
  omega

theorem cut_large (hi : 0≤i) (hp : 1≤p) (t : i+p<m) (e : m<h+p) :
    C m i p+J m h p ≤ B m h+B m p-T m := by
  have g := C_inc (m:=m) (show i≤(m:Int)-p-1 by omega) (Int.le_refl p)
  rw [J,show qcut m h p=(m:Int)-p by unfold qcut;omega]
  have v := C_Pascal (l:=(m:Int)-p) (by omega) hp (m:=m) (by omega)
  rw [C_wide (l:=(m:Int)-p) (k:=p) (by omega)] at v
  have d := B_pair (m:=m) (p:=(m:Int)-p) (q:=p-1) (by omega)
  rw [C_wide (l:=h) (k:=p-1) (by omega)]
  omega

theorem G_bonus (hp : 1≤p) (hh : 1≤h) (e : h+p=m) :
    B m h + C m (h-1) (p-1) ≤ G m (h+1) (h+1) h := by
  cases m with
  | zero => omega
  | succ m =>
    rw [G_prev,posball (d:=1) (u:=m) (by omega) rfl,apart,
      show h+1-1=h by omega,F_contain (by omega),F_symm (l:=h),
      F_contain (by omega),B_step,C_path (by omega) (by omega)]
    have w := path_mono (s:=h-1) (t:=h) (y:=p-1) (by omega)
    simp only [Nat.add_zero]
    unfold path at w ⊢
    rw [show (h+(p-1)).toNat=m by omega,F_opp (d:=m) (by omega)] at w
    have g := B_pair (m:=m) (p:=h-1) (q:=p-1) (by omega)
    omega

theorem G_core (hl : h≤l) (hq : h≤q) (hd : h≤d) :
    B m h≤G m l q d := by
  have t := G_a (m:=m) (p:=l) (l:=q) hd
  have g := G_p (m:=m) (l:=q) (a:=h) hl
  rw [G_inner hq (Int.le_refl _)] at g
  omega

theorem G_extra (hp : 1≤p) (hh : 1≤h) (e : h+p=m)
    (hl : h<l) (hq : h<q) (hd : h≤d) :
    B m h+C m (h-1) (p-1) ≤ G m l q d := by
  have t := G_a (m:=m) (p:=l) (l:=q) hd
  have g := G_p (m:=m) (l:=q) (a:=h) (p:=h+1) (q:=l) (by omega)
  have u := G_l (m:=m) (p:=h+1) (a:=h) (l:=h+1) (k:=q) (by omega)
  have v := G_bonus hp hh e
  omega

end Rotation.Axes


/- Interleaved groups -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}

variable {P L R : Frame} {v' : Int}

/-- The common cut still pays for both children, including the
    tighter estimate that uses the opposite semicircle q. -/
theorem cut_U (hi : 0≤i) (hp : 1≤p) (fee : i+p<m) (iq : i+2≤q)
    (i0 : i<min (min l q) (min d (↑m))) (pq : m≤p+q)
    (ls : l≤a+d) (ha : 1≤a) :
    C m i p+J m (min (min l q) (min d (↑m))) p ≤ U m l p q a d := by
  let h := min (min l q) (min d (↑m))
  have hs : h=min (min l q) (min d (↑m)) := rfl
  have ih : i<h := i0
  have hh : 1≤h := by omega
  have hl : h≤l := by omega
  have hq : h≤q := by omega
  have hd : h≤d := by omega
  change C m i p+J m h p ≤ _
  have r := G_union (m:=m) (p:=l) (l:=p) (a:=a)
  have t := G_core (m:=m) hl hq hd
  by_cases e : m<h+p
  · have s := cut_large hi hp fee e
    unfold U
    omega
  by_cases f : h=l
  · have j := cut_sum hi hp ih fee ha
    rw [← f,U,G_inner hq hd,G_symm (p:=h) (l:=p)]
    omega
  have y := cut_small hi hp ih (m:=m) (by omega)
  by_cases z : h+p=m
  · by_cases kq : q=h
    · have s := cut_tight hi hp (by omega) z
      unfold U
      omega
    · have g := G_extra hp hh z (l:=l) (q:=q) (by omega) (by omega) hd
      rw [C_wide (l:=h) (k:=p) (by omega)] at y
      unfold U
      omega
  · have dh : d=h := by omega
    have v := U_slack (m:=m) (q:=↑m-p) (r:=l-h) hp hh (by omega) (by omega) (by omega)
    rw [show h+(l-h)=l by omega] at v
    have j := G_a (m:=m) (p:=l) (l:=p) (a:=l-h) (b:=a) (by omega)
    have u := G_l (m:=m) (p:=l) (l:=↑m-p) (k:=q) (a:=h) (by omega)
    unfold U at v ⊢
    rw [dh]
    omega

theorem Q_cut (hi : 0≤i) (hp : 1≤p) (fee : i+p<m) (iq : i+2≤q)
    (i0 : i<min (min l q) (min d (↑m))) (w : Reg m l p k q a b c d)
    (ha : 1≤a) (pk : p≤k) (pb : p≤b) :
    C m i p+J m (min (min l q) (min d (↑m))) p ≤ Q m l p k q a b c d := by
  have t := cut_U hi hp fee iq i0 w.pq (by have := w.ls;omega) ha
  have z := G_union (m:=m) (p:=k) (l:=q) (a:=c)
  unfold Q
  rw [G_inner pk pb,G_symm (p:=q) (l:=l)]
  unfold U at t
  omega

end Rotation.Axes


/- The data at a branch -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}

variable {P L R : Frame} {v' : Int}

def Frame.row (P : Frame) : Row := ⟨P.size,P.dim,P.l,P.k,P.k,0,P.k⟩

/-- Only needed when the ordinary bridge fails. The data include a
    fixed-direction certificate on one side and a common cut on the other. -/
structure Shared (L R P : Frame) : Prop where
  first : Fixed L.row
  second : Through R.row P.p
  eq : R.k=P.p
  b : P.p≤P.b
  p : 1≤P.p
  top : L.k≤P.p
  gap : L.l+2≤P.q
  endpt : L.l<P.d
  q : R.l≤P.q
  d : R.l≤P.d

structure Inside (L P : Frame) : Prop where
  dim : L.dim≤P.dim
  l : L.l≤P.l
  p : L.p≤P.p
  k : L.k≤P.k
  q : L.q≤P.q
  a : L.a≤P.a
  b : L.b≤P.b
  c : L.c≤P.c
  d : L.d≤P.d

theorem Inside.sub (u : Inside L P) (h : Bounds P m l p k q a b c d) :
    Bounds L m l p k q a b c d :=
  ⟨Int.le_trans u.dim h.dim,Int.le_trans u.l h.hl,Int.le_trans u.p h.hp,
   Int.le_trans u.k h.hk,Int.le_trans u.q h.hq,Int.le_trans u.a h.ha,
   Int.le_trans u.b h.hb,Int.le_trans u.c h.hc,Int.le_trans u.d h.hd⟩

theorem Inside.half (u : Inside L P) : Inside L.half P.half :=
  ⟨u.dim,u.k,u.q,u.l,u.p,u.c,u.d,u.a,u.b⟩

/-- A normalized high split. The last four fields allow the other
    projection either to separate the children or to interleave them. -/
structure Branch (L R P : Frame) : Prop where
  size : P.size=L.size+R.size
  left : Inside L P
  right : Inside R P
  ll : L.l<P.l
  rk : R.k<P.k
  cost : L.l+R.k<P.dim
  xa : L.a<P.a
  vc : R.c<P.c
  plus : L.a+R.b≤P.p
  minus : L.d+R.c≤P.q
  p : L.a+R.b=P.p → Shared L R P
  q : L.d+R.c=P.q → Shared R.half L.half P.half

theorem Branch.half (g : Branch L R P) : Branch R.half L.half P.half := by
  refine ⟨?_,g.right.half,g.left.half,g.rk,g.ll,?_,g.vc,g.xa,?_,?_,?_,?_⟩
  · rw [Int.add_comm];exact g.size
  · rw [Int.add_comm];exact g.cost
  · rw [Int.add_comm];exact g.minus
  · rw [Int.add_comm];exact g.plus
  · rw [Int.add_comm];exact g.q
  · rw [Int.add_comm];exact g.p

theorem Branch.special (g : Branch L R P) (s : Sane L) (r : Sane R)
    (w : Reg m l p k q a b c d) (h : Bounds P m l p k q a b c d)
    (le : p≤L.a+R.b) : P.size≤Q m l p k q a b c d := by
  have x := g.plus
  have pp := h.hp
  have t := g.p (by omega)
  have f : P.p=p := by omega
  have v := g.left.sub h
  have z := g.right.sub h
  have e := t.eq
  have pay := g.cost
  have mm := h.dim
  have i0 := s.l0
  have p0 := t.p
  have gap := Int.le_trans t.gap h.hq
  have kk := Int.lt_of_lt_of_le g.rk h.hk
  have bb := Int.le_trans t.b h.hb
  have aa := Int.lt_of_lt_of_le g.xa h.ha
  have al := s.a0
  have ll := Int.lt_of_lt_of_le g.ll h.hl
  have dd := Int.lt_of_lt_of_le t.endpt h.hd
  have ro := Int.le_trans t.q h.hq
  have rd := Int.le_trans t.d h.hd
  have rl := z.hl
  have rm := Int.le_trans r.lh z.dim
  have x1 := t.first.bound (m:=m) (l:=L.l) (k:=p) v.dim (Int.le_refl _)
    (Int.le_trans t.top pp)
  have x2 := t.second.bound (m:=m) (l:=min (min l q) (min d (↑m))) z.dim
    (show R.l≤_ by omega)
  rw [f] at x2
  rw [g.size]
  apply Int.le_trans (Int.add_le_add x1 x2)
  exact Q_cut i0 (by omega) (by omega) gap (by omega) w (by omega) (by omega) (by omega)

end Rotation.Axes


/- Recursion -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}

variable {P L R : Frame} {v' : Int}

def Works (P : Frame) := ∀ {m : Nat} {l p k q a b c d : Int},
  Reg m l p k q a b c d → Bounds P m l p k q a b c d →
  P.size≤Q m l p k q a b c d

theorem Works.below (h : Works P) : Below P t := fun _ s v => h s v

theorem Branch.combine (g : Branch L R P) (s : Sane L) (r : Sane R)
    (x : Works L) (y : Works R) : Works P := by
  intro m l p k q a b c d w h
  by_cases e : p≤L.a+R.b
  · exact g.special s r w h e
  by_cases z : q≤L.d+R.c
  · rw [Axes.half]
    exact g.half.special r.half s.half w.turn.turn h.turn.turn
      (show q≤R.c+L.d by omega)
  rw [g.size]
  have fee := Int.lt_of_lt_of_le g.cost h.dim
  exact ordinary s r w (g.left.sub h) (g.right.sub h)
    (Int.lt_of_lt_of_le g.ll h.hl) (Int.lt_of_lt_of_le g.rk h.hk) fee
    (Int.lt_of_lt_of_le g.xa h.ha) (Int.lt_of_lt_of_le g.vc h.hc)
    (by omega) (by omega) x.below y.below

/-- A recursive certificate constructed from the two directions.
    The cyclic order may be changed independently at every node. -/
inductive Two : Frame → Prop
| one : Two leaf
| turn {P : Frame} : Two P → Two P.turn
| mirror {P : Frame} : Two P → Two P.mirror
| join {L R P : Frame} : Two L → Two R → Sane P → Branch L R P → Two P

theorem Two.sane (h : Two P) : Sane P := by
  induction h with
  | one => exact leaf_sane
  | turn _ r => exact r.turn
  | mirror _ r => exact r.mirror
  | join _ _ s _ _ _ => exact s

/-- The four-semicircle inequality (2). -/
theorem Two.bound (h : Two P) : Works P := by
  induction h with
  | one =>
    intro m l p k q a b c d w f
    exact leaf_below (a+b+c+d+1).toNat (by omega) w f
  | @turn P _ ih =>
    intro m l p k q a b c d w f
    rw [Axes.turn,Axes.half]
    exact ih w.turn.turn.turn f.turn.turn.turn
  | mirror _ ih =>
    intro m l p k q a b c d w f
    rw [Axes.mirror]
    exact ih w.mirror f.mirror
  | join u v _ g x y => exact g.combine u.sane v.sane x y

end Rotation.Axes


/- Consequences -/

namespace Rotation.Axes
variable {m n e w : Nat} {p l k a b c d i j t s x y r h q u z : Int}

variable {P L R : Frame} {v' : Int}

theorem loose (P : Frame) (m : Nat) (i j : Int) :
    ∃ r : Int, m≤r ∧ i≤r ∧ j≤r ∧ P.a≤r ∧ P.b≤r ∧ P.c≤r ∧ P.d≤r := by
  exact ⟨max (max (max P.a P.b) (max P.c P.d)) (max (max i j) (↑m)), by omega⟩

/-- The sum of the binomial coefficients in the range m-k through l. -/
theorem Two.fixed (f : Two P) (v : P.dim≤m)
    (hl : P.l≤l) (hk : P.k≤k) (e : m≤l+k) :
    P.size≤B m l+B m k-T m := by
  obtain ⟨r,h0,h1,h2,a,b,c,d⟩ := loose P m l k
  have w := f.sane
  have l0 := Int.le_trans w.l0 hl
  have k0 := Int.le_trans w.k0 hk
  have t : Reg m l m k m r r r r := by constructor <;> omega
  have s := f.bound t ⟨v,hl,Int.le_trans w.ph v,hk,Int.le_trans w.qh v,a,b,c,d⟩
  unfold Q at s
  rw [G_big (by omega),G_symm (p:=m) (l:=k),G_big (p:=k) (by omega),
    G_symm (p:=m) (l:=l),G_big (p:=l) (by omega),B_all (Int.le_refl _)] at s
  omega

/-- Erdős–Szekeres for any tree certified by the two directions. -/
theorem Two.es (f : Two P) (v : P.dim≤m) : P.size≤2^m := by
  have s := f.fixed v (Int.le_trans f.sane.lh v) (Int.le_trans f.sane.kh v) (by omega)
  rw [B_all (Int.le_refl _)] at s
  unfold T at s
  omega

theorem Two.three (f : Two P) (v : P.dim≤m)
    (hl : P.l≤l) (hk : P.k≤k) (e : m≤l+k) :
    P.size≤U m P.p l k P.a P.b := by
  obtain ⟨r,h0,h1,h2,_,_,c,d⟩ := loose P m l k
  have w := f.sane
  have a := w.a0
  have b := w.b0
  have p := w.p0
  have t : Reg m l P.p k m P.a P.b r r :=
    ⟨e,by omega,by omega,w.ps,by omega,by omega⟩
  have s := f.bound t ⟨v,hl,Int.le_refl _,hk,Int.le_trans w.qh v,
    Int.le_refl _,Int.le_refl _,c,d⟩
  rw [Q_U] at s
  have u : U m (↑m) k l r r=B m k+B m l-T m := by
    rw [U,G_symm,G_symm (l:=l),G_big (by omega),G_big (by omega),B_all (p:=m) (by omega)]
  rw [u] at s
  omega

theorem Two.pair (f : Two P) (v : P.dim≤m) :
    P.size≤G m P.p P.l P.a := by
  have t := f.three v (Int.le_refl _) (Int.le_trans f.sane.kh v)
    (by have := f.sane.l0;omega)
  exact Int.le_trans t U_below

theorem Two.one_side (f : Two P) (v : P.dim≤m) : P.size≤B m P.p :=
  Int.le_trans (f.pair v) G_bound

end Rotation.Axes

