import Cylinders
/-!
# Cyclic threshold comparisons on a complete cube

See 循环阈值的立方界.md. The parameters are dimension d, side n, error H = h-1.
Data.bound gives a side bound. The construction example_all has side
(h-1)*h^(d-1)+h. The integer key satisfies compares on all increments.
Only list sums and cube enumeration are imported from Cylinders.
-/
namespace ThresholdCube
open Boxes
open Classical
noncomputable section
variable {d n r k h a b M W i j H T : Nat} {x y z : Pt}


variable {A B : Type}

theorem mconst (l : List A) (w : Nat) : mass l (fun _=>w) = l.length * w := by
  induction l <;> simp_all [mass,Nat.succ_mul,Nat.add_comm]

theorem madd (l : List A) (f g : A → Nat) :
    mass l (fun x=>f x+g x)=mass l f+mass l g := by
  induction l <;> simp_all [mass] <;> omega

theorem mappend (l s : List A) (f : A → Nat) :
    mass (l++s) f=mass l f+mass s f := by
  induction l <;> simp_all [mass,Nat.add_assoc]

theorem mfill (l : List A) (map : A → B) (f : B → Nat) :
    mass (l.map map) f=mass l (fun x=>f (map x)) := by
  induction l <;> simp_all [mass]

theorem mflat (l : List A) (map : A → List B) (f : B → Nat) :
    mass (l.flatMap map) f=mass l (fun x=>mass (map x) f) := by
  induction l <;> simp_all [mappend,mass]

theorem mgrid (l : List A) (s : List B) (f : A → B → Nat) :
    mass l (fun x=>mass s (f x))=mass s (fun y=>mass l (fun x=>f x y)) := by
  induction l with
  | nil => simp [mass,mconst]
  | cons x l ih =>
    simp only [mass,madd,ih]

theorem mle {l : List A} {f g : A → Nat} (p : ∀ x∈l,f x≤g x) : mass l f≤mass l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    exact Nat.add_le_add (p x (by simp)) (ih fun z w=>p z (by simp [w]))

theorem meq {l : List A} {f g : A → Nat} (p : ∀ x∈l,f x=g x) : mass l f=mass l g :=
  Nat.le_antisymm (mle fun x w=>Nat.le_of_eq (p x w)) (mle fun x w=>Nat.le_of_eq (p x w).symm)

theorem single (l : List A) (x : A) (u : x∈l) (F : A → Nat) : F x≤mass l F := by
  induction l with
  | nil => simp at u
  | cons a l ih =>
    rw [mass]
    rcases List.mem_cons.mp u with e|e
    · rw [e];omega
    exact Nat.le_trans (ih e) (Nat.le_add_left _ _)

theorem miss {l : List A} {f : A → Nat} (p : ∀ x∈l,f x=0) : mass l f=0 := by
  rw [meq (g:=fun _=>0) p,mconst,Nat.mul_zero]

theorem once {l : List A} (nd : l.Nodup) (f : A → B) (v : B) (w : Nat)
    (inj : ∀ x∈l,∀ y∈l,f x=f y → x=y) :
    mass l (fun x=>if f x=v then w else 0)≤w := by
  induction l with
  | nil => simp [mass]
  | cons x l ih =>
    obtain ⟨nx,nu⟩ := List.nodup_cons.mp nd
    rw [mass];split
    · rename_i e
      have q : mass l (fun x=>if f x=v then w else 0)=0 := by
        apply miss;intro y u
        rw [if_neg];intro h
        have := inj x (by simp) y (by simp [u]) (e.trans h.symm)
        exact nx (this.symm ▸ u)
      omega
    rw [Nat.zero_add]
    exact ih nu (fun x t y h=>inj x (by simp [t]) y (by simp [h]))

theorem msend {l : List A} {s : List B} (nd : l.Nodup) (f : A → B)
    (tab : ∀ x∈l,f x∈s) (inj : ∀ x∈l,∀ y∈l,f x=f y → x=y)
    (G : B → Nat) : mass l (fun x=>G (f x))≤mass s G := by
  let H := fun x y=>if f x=y then G y else 0
  have a : mass l (fun x=>G (f x)) ≤ mass l (fun x=>mass s (H x)) := by
    apply mle;intro x u
    have := single s (f x) (tab x u) (H x)
    simpa [H] using this
  rw [mgrid] at a
  exact Nat.le_trans a (mle fun y _=>once nd f y (G y) inj)

theorem tail (m : Nat) (f : Nat → Nat) :
    mass (List.range (m+1)) f=mass (List.range m) f+f m := by
  simp [List.range_succ,mappend,mass]

end
end ThresholdCube

namespace ThresholdCube
open Boxes
open Classical
noncomputable section
variable {d n r k h a b M W i j H T : Nat} {x y z : Pt}


def up (x : Pt) (i : Nat) := put x i (x i+1)

theorem up_inside (p : Cube d n x) (b : i<d) (m : x i+1<n) :
    Cube d n (up x i) := update p b m

def drop (n i : Nat) (f : Pt → Nat) (x : Pt) :=
  if x i+1<n then f x-f (up x i) else 0

def Falls (d n i : Nat) (f : Pt → Nat) :=
  ∀ x, Cube d n x → x i+1<n → f (up x i)≤f x

theorem telesc {f : Nat → Nat} (m : Nat)
    (de : ∀ t,t<m → f (t+1)≤f t) :
    mass (List.range m) (fun t=>f t-f (t+1))+f m=f 0 := by
  induction m with
  | zero => simp [mass]
  | succ m ih =>
    have := ih fun t l=>de t (by omega)
    rw [tail]
    have := de m (by omega);omega

theorem line {f : Pt → Nat} (b : i<d) (pos : 0<n) (p : Cube d n x)
    (h : Falls d n i f) (f0 : ∀ y, Cube d n y → f y≤H) :
    mass (List.range n) (fun t=>drop n i f (put x i t))≤H := by
  cases n with
  | zero => omega
  | succ n =>
    let g := fun t=>f (put x i t)
    have step (t) (l : t<n) : g (t+1)≤g t := by
      have w:= h (put x i t) (update p b (by omega)) (by simp;omega)
      simpa [up,g] using w
    have sum := telesc n step
    rw [tail,show drop (n+1) i f (put x i n)=0 by simp [drop],Nat.add_zero]
    have u : g 0 ≤ H := f0 _ (update p b (by omega))
    have mv : ∀ t∈List.range n,drop (n+1) i f (put x i t)=g t-g (t+1) := by
      intro t w
      have := List.mem_range.mp w
      simp [drop,up,g,this]
    rw [meq mv];omega

theorem slice3 (n d : Nat) (f : Pt → Nat) :
    mass (pts n (d+1)) f =
      mass (List.range n) (fun z=>mass (pts n d) (fun x=>f (put x d z))) := by
  rw [pts,mflat];apply meq;intro z _;exact mfill _ _ _

theorem axis {f : Pt → Nat} (b : i<d) (pos : 0<n)
    (h : Falls d n i f) (f0 : ∀ y,Cube d n y → f y≤H) :
    mass (pts n d) (drop n i f)≤n^(d-1)*H := by
  induction d generalizing f with
  | zero => omega
  | succ d ih =>
    rw [slice3,Nat.add_sub_cancel]
    by_cases c : i=d
    · subst i
      rw [mgrid (f:=fun t x=>drop n d f (put x d t))]
      have z : ∀ x∈pts n d,
          mass (List.range n) (fun t=>drop n d f (put x d t)) ≤ H := by
        intro x m
        have p:= project (listed.mp m) (show 0<n from pos)
        simpa using line b pos p h f0
      simpa only [count] using mass_le z
    have small : ∀ t∈List.range n,
        mass (pts n d) (fun x=>drop n i f (put x d t))≤n^(d-1)*H := by
      intro t q
      have lt:=List.mem_range.mp q
      let g := fun x=>f (put x d t)
      have cross (x : Pt) : up (put x d t) i=put (up x i) d t := by
        simp only [up,keep _ _ c]
        exact commute (by omega) x _ _
      have low : Falls d n i g := by
        intro x p v
        have := h (put x d t) (project p lt) (by rwa [keep _ _ c])
        rw [cross] at this;exact this
      have w : (fun x=>drop n i f (put x d t))=drop n i g := by
        funext x;simp only [drop,g,cross,keep _ _ c]
      rw [w]
      exact ih (by omega) low (fun x p=>f0 _ (project p lt))
    have w:=mass_le small
    rw [List.length_range,← Nat.mul_assoc,← Nat.pow_succ',show (d-1).succ=d by omega] at w
    exact w

end
end ThresholdCube

namespace ThresholdCube
open Boxes
open Classical
noncomputable section
variable {d n r k h a b M W i j H T : Nat} {x y z : Pt}


abbrev Loss := Nat → Pt → Nat
def sum (d : Nat) (A : Loss) (x : Pt) := mass (List.range d) (fun i=>A i x)
def change (n d : Nat) (A : Loss) (x : Pt) :=
  mass (List.range d) (fun i=>drop n i (A i) x)

/-- The earliest step is a successor on which the total deficit
    grows by one, up to the diagonal increments. -/
structure Walk (n d H : Nat) (A : Loss) (go : Pt → Nat) : Prop where
  small : ∀ i,i<d → ∀ x,Cube d n x → A i x≤H
  falls : ∀ i,i<d → Falls d n i (A i)
  valid : ∀ x,go x<d
  advance : ∀ x,Cube d n x → (∀ i,i<d → x i+1<n) →
    sum d A x+1≤sum d A (up x (go x))+change n d A x

variable {A : Loss} {go : Pt → Nat}

theorem Walk.ceiling (w : Walk n d H A go) (p : Cube d n x) : sum d A x≤d*H := by
  unfold sum
  simpa using mass_le (l:=List.range d) (fun i t=>w.small i (List.mem_range.mp t) _ p)

theorem Walk.budget (w : Walk n d H A go) (pn : 0<n) :
    mass (pts n d) (change n d A) ≤ d*H*n^(d-1) := by
  unfold change
  rw [mgrid (f:=fun x i=>drop n i (A i) x)]
  have s : ∀ i∈List.range d, mass (pts n d) (fun x=>drop n i (A i) x) ≤ n^(d-1)*H := by
    intro i h
    have m:=List.mem_range.mp h
    exact axis m pn (w.falls i m) (w.small i m)
  have z:=mass_le s
  rwa [List.length_range,Nat.mul_comm (n^(d-1)),←Nat.mul_assoc] at z

def plus (x y : Pt) := fun i=>x i+y i

theorem plus_up (x y : Pt) (i : Nat) : plus x (up y i)=up (plus x y) i := by
  funext j;unfold plus up put;split <;> simp_all [Nat.add_assoc]

theorem up_large (l : i<d) (x : Pt) :
    mass (List.range d) (up x i)=mass (List.range d) x+1 := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [tail,tail]
    by_cases h : i=d
    · subst i
      have s : ∀ j∈List.range d,up x d j=x j := by
        intro j p;have := List.mem_range.mp p
        exact keep _ _ (by omega)
      rw [meq s];simp [up,Nat.add_assoc]
    rw [ih (by omega),up,keep _ _ (by omega)];omega

def offset (go : Pt → Nat) (x : Pt) : Nat → Pt
  | 0 => fun _=>0
  | p+1 => up (offset go x p) (go (plus x (offset go x p)))

theorem Walk.info (w : Walk n d H A go) (x : Pt) (p : Nat) :
    Cube d (p+1) (offset go x p) ∧ mass (List.range d) (offset go x p)=p := by
  induction p with
  | zero => simp [offset,Cube,mconst]
  | succ p ih =>
    have v:= w.valid (plus x (offset go x p))
    rw [offset]
    refine ⟨⟨?_,?_⟩,by rw [up_large v,ih.2]⟩
    · intro i r
      have := ih.1.1 i r
      unfold up put;split
      · rename_i eq; rw [←eq];omega
      omega
    intro i r
    unfold up;rw [keep _ _ (by omega)]
    exact ih.1.2 i r

theorem Walk.here (w : Walk n d H A go) (u : Cube d (n-T) x) (p : a≤T) :
    Cube d n (plus x (offset go x a)) := by
  have h:=(w.info x a).1
  constructor
  · intro i b
    have := u.1 i b;have := h.1 i b
    unfold plus;omega
  intro i b;unfold plus;rw [u.2 i b,h.2 i b]

theorem Walk.follow (w : Walk n d H A go) (u : Cube d (n-T) x) (p : a≤T) :
    a ≤ sum d A (plus x (offset go x a)) +
      mass (List.range a) (fun b=>change n d A (plus x (offset go x b))) := by
  induction a with
  | zero => exact Nat.zero_le _
  | succ a ih =>
    let y:=plus x (offset go x a)
    have room (i) (b : i<d) : y i+1<n := by
      have := u.1 i b;have := (w.info x a).1.1 i b
      unfold y plus;omega
    have e:=w.advance _ (w.here u (show a≤T by omega)) room
    have := ih (by omega)
    rw [offset,plus_up,tail]
    omega

end
end ThresholdCube

namespace ThresholdCube
open Boxes
open Classical
noncomputable section
variable {d n r k h a b M W i j H T : Nat} {x y z : Pt}


variable {A : Loss} {go : Pt → Nat}

theorem Walk.local_bound (w : Walk n d H A go) (u : Cube d (n-T) x) :
    T-d*H ≤ mass (pts T d) (fun y=>change n d A (plus x y)) := by
  have e := w.follow u (Nat.le_refl T)
  have v := w.ceiling (w.here u (Nat.le_refl T))
  have inside (a) (b : a ∈ List.range T) : offset go x a ∈ pts T d := by
    have b := List.mem_range.mp b
    have h := (w.info x a).1
    exact listed.mpr ⟨fun i l=>Nat.lt_of_lt_of_le (h.1 i l) b,h.2⟩
  have inj (a) (_ : a ∈ List.range T) (b) (_ : b ∈ List.range T)
      (eq : offset go x a=offset go x b) : a=b := by
    have f:=(w.info x a).2;rw [eq,(w.info x b).2] at f;exact f.symm
  refine Nat.le_trans ?_ (msend List.nodup_range _ inside inj (fun y=>change n d A (plus x y)))
  omega

theorem shift_bound (p : Cube d T y) (D : Pt → Nat) :
    mass (pts (n-T) d) (fun x=>D (plus x y))≤mass (pts n d) D := by
  apply msend (clean _ _) (fun x=>plus x y)
  · intro x h
    have h:=listed.mp h;apply listed.mpr
    constructor
    · intro i r;have := h.1 i r;have := p.1 i r
      unfold plus;omega
    intro i r;unfold plus;rw [h.2 i r,p.2 i r]
  intro x _ z _ e
  funext i;exact Nat.add_right_cancel (congrFun e i)

theorem Walk.cover (w : Walk n d H A go) (pn : 0<n) (T : Nat) :
    (n-T)^d*(T-d*H)≤T^d*(d*H*n^(d-1)) := by
  let f := fun x y=>change n d A (plus x y)
  have e : mass (pts (n-T) d) (fun _=>T-d*H) ≤
      mass (pts (n-T) d) (fun x=>mass (pts T d) (f x)) :=
    mle (fun _ h=>w.local_bound (listed.mp h))
  rw [mconst,count,mgrid] at e
  have l : ∀ y∈pts T d,
      mass (pts (n-T) d) (fun x=>f x y) ≤ d*H*n^(d-1) :=
    fun _ h=>Nat.le_trans (shift_bound (n:=n) (listed.mp h) (change n d A)) (w.budget pn)
  have z:=mass_le l
  rw [count] at z
  exact Nat.le_trans e z

theorem cut_power (d n T : Nat) : n^d≤(n-T)^d+d*T*n^(d-1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_sub_cancel,Nat.succ_mul,Nat.add_mul]
    have b : n^d*n≤((n-T)^d+d*T*n^(d-1))*n := Nat.mul_le_mul_right n ih
    rw [Nat.add_mul,Nat.mul_assoc (d*T)] at b
    have c : d*T*(n^(d-1)*n)=d*T*n^d := by
      cases d with
      | zero => simp
      | succ d => simp [Nat.pow_succ]
    rw [c] at b
    have q:=Nat.mul_le_mul_left ((n-T)^d) (show n≤n-T+T by omega)
    have r:=Nat.mul_le_mul_left T (Nat.pow_le_pow_left (Nat.sub_le n T) d)
    rw [Nat.mul_add,Nat.mul_comm _ T] at q
    rw [Nat.pow_succ,Nat.pow_succ]
    omega

theorem Walk.side (w : Walk n d H A go) (ph : 0<H) (pd : 0<d) (pn : 0<n) :
    n≤(2*(d*H))^d+d*(2*(d*H)) := by
  let t:=2*(d*H)
  have c:=w.cover pn t
  have u : t-d*H=d*H := by unfold t;omega
  rw [u,Nat.mul_comm (d*H),←Nat.mul_assoc (t^d)] at c
  have e:=Nat.le_of_mul_le_mul_right c (Nat.mul_pos pd ph)
  have q:=cut_power d n t
  have z : n^d ≤ (t^d+d*t)*n^(d-1) := by rw [Nat.add_mul];omega
  rw [show n^d=n*n^(d-1) by rw [←Nat.pow_succ',show (d-1).succ=d by omega]] at z
  exact Nat.le_of_mul_le_mul_right z (Nat.pow_pos pn)

#print axioms Walk.cover
#print axioms Walk.side

end
end ThresholdCube

namespace ThresholdCube
open Boxes
open Classical
noncomputable section
variable {d n r k h a b M W i j H T : Nat} {x y z : Pt}


abbrev Values := Nat → Pt → Int

structure Data (n d H : Nat) (F : Values) (prev : Nat → Nat) : Prop where
  dim : 0<d
  diff : ∀ i,i<d → prev i≠i
  onto : ∀ j,j<d → ∃ i,i<d ∧ prev i=j
  near : ∀ x,Cube d n x → ∀ i,i<d →
    F i x≤(x (prev i):Int) ∧ (x (prev i):Int)≤F i x+H
  mono : ∀ x,Cube d n x → ∀ i,i<d → x i+1<n → F i x≤F i (up x i)
  early : ∀ x,Cube d n x → (∀ i,i<d → x i+1<n) →
    ∃ j,j<d ∧ ∀ i,i<d → F i (up x j)≤F i (up x i)

def debt (F : Values) (prev : Nat → Nat) : Loss :=
  fun i x=>((x (prev i):Int)-F i x).toNat

variable {F : Values} {prev : Nat → Nat}

theorem mstrict {l : List Nat} {f g : Nat → Nat}
    (p : ∀ i∈l,f i≤g i) (q : ∃ i∈l,f i<g i) : mass l f<mass l g := by
  induction l with
  | nil => simp at q
  | cons a l ih =>
    have b : ∀ i∈l,f i≤g i := fun i h=>p i (by simp [h])
    rw [mass,mass]
    obtain ⟨i,v,u⟩ := q
    rcases List.mem_cons.mp v with e|e
    · subst i;have := mle b;omega
    have := ih b ⟨_,e,u⟩
    have := p a (by simp);omega

theorem Data.falls (p : Data n d H F prev) (i) (b : i<d) :
    Falls d n i (debt F prev i) := by
  intro x e q
  have t:=p.mono x e i b q
  unfold debt
  rw [up,keep _ _ (p.diff i b)]
  unfold up at t;omega

theorem Data.grow (p : Data n d H F prev) (b : Cube d n x)
    (q : ∀ i,i<d → x i+1<n) (c : j<d)
    (e : ∀ i,i<d → F i (up x j)≤F i (up x i)) :
    sum d (debt F prev) x+1 ≤
      sum d (debt F prev) (up x j)+change n d (debt F prev) x := by
  let A:=debt F prev
  have w (i) (h : i<d) :
      A i (up x i)+drop n i (A i) x=A i x := by
    have := p.falls i h x b (q i h)
    unfold A drop
    rw [if_pos (q i h)];omega
  have m (i) (h : i<d) :
      A i (up x i)≤A i (up x j) ∧ (prev i=j → A i (up x i)<A i (up x j)) := by
    have t:=e i h
    have l:=(p.near _ (up_inside b h (q i h)) i h).1
    have z:=p.diff i h
    unfold A debt up at *
    rw [keep _ _ z] at l ⊢
    by_cases v : prev i=j
    · rw [v] at l
      rw [v,get]
      omega
    rw [keep _ _ v];omega
  unfold sum change
  rw [←madd]
  apply mstrict
  · intro i u
    have v:=List.mem_range.mp u
    change A i x ≤ A i (up x j)+drop n i (A i) x
    have := w i v;have := (m i v).1;omega
  obtain ⟨i,g,f⟩ := p.onto j c
  refine ⟨i,List.mem_range.mpr g,?_⟩
  change A i x < A i (up x j)+drop n i (A i) x
  have := w i g;have := (m i g).2 f;omega

theorem Data.walk (p : Data n d H F prev) : ∃ go,Walk n d H (debt F prev) go := by
  have v (x) : ∃ j,j<d ∧ (Cube d n x → (∀ i,i<d → x i+1<n) →
      ∀ i,i<d → F i (up x j)≤F i (up x i)) := by
    by_cases c : Cube d n x ∧ (∀ i,i<d → x i+1<n)
    · obtain ⟨j,e,f⟩ := p.early x c.1 c.2
      exact ⟨j,e,fun _ _=>f⟩
    exact ⟨0,p.dim,fun u w=>False.elim (c ⟨u,w⟩)⟩
  let go := fun x=>Classical.choose (v x)
  have z (x) := Classical.choose_spec (v x)
  refine ⟨go,?_,p.falls,fun x=>(z x).1,?_⟩
  · intro i h x b;have := (p.near x b i h).2
    unfold debt;omega
  intro x b f
  exact p.grow b f (z x).1 ((z x).2 b f)

theorem Data.bound (p : Data n d H F prev) (pn : 0<n) :
    n≤max 1 ((2*(d*H))^d+d*(2*(d*H))) := by
  obtain ⟨go,w⟩ := p.walk
  by_cases v : H=0
  · subst H
    have t:=w.cover pn 1
    simp at t
    exact Nat.le_trans (by omega : n≤1) (Nat.le_max_left _ _)
  exact Nat.le_trans (w.side (by omega) p.dim pn) (Nat.le_max_right _ _)

#print axioms Data.bound

end
end ThresholdCube

namespace ThresholdCube
open Boxes
open Classical
noncomputable section
variable {d n r k h a b M W i j H T : Nat} {x y z : Pt}


def prev (d i : Nat) := if i=0 then d-1 else i-1

theorem prev_ne (q : 2≤d) (i : Nat) : prev d i ≠ i := by
  unfold prev;split <;> omega

theorem prev_all (j : Nat) (m : j<d) : ∃ i,i<d ∧ prev d i=j := by
  by_cases e : j+1=d
  · exact ⟨0,by omega,by simp [prev,←e]⟩
  exact ⟨j+1,by omega,by simp [prev]⟩

def carry (h : Nat) (x : Pt) : Nat → Nat
  | 0 => 0
  | i+1 => (x i+carry h x i)/h

def mute (x : Pt) := put x 0 0

def length (d h : Nat) := ((h-1)*h^(d-2)+1)*h

def score (d h : Nat) : Values
  | 0,x => (x (d-1):Int)+carry h x (d-1)-carry h (mute x) (d-1)-(↑(h-1):Int)
  | i+1,x => ((h*carry h x (i+1):Nat):Int)-carry h x i

theorem cmono (h : Nat) (g : ∀ j,j<i → x j≤y j) :
    carry h x i≤carry h y i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [carry,carry]
    exact Nat.div_le_div_right (Nat.add_le_add (g i (by omega))
      (ih (fun j b=>g j (by omega))))

theorem ceq (h : Nat) (g : ∀ j,j<i → x j=y j) :
    carry h x i=carry h y i := by
  exact Nat.le_antisymm (cmono h (fun j b=>Nat.le_of_eq (g j b)))
    (cmono h (fun j b=>Nat.le_of_eq (g j b).symm))

theorem mute_le (h i : Nat) (x : Pt) : carry h (mute x) i≤carry h x i := by
  apply cmono;intro j _;unfold mute put;split <;> omega

theorem cmax (ph : 0<h) (p : Cube d (length d h) x)
    (m : 0<i) (b : i<d) :
    carry h x i ≤ carry h (mute x) i+(h-1)*h^(d-1-i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : i=0
    · subst i
      have t:=p.1 0 (by omega)
      unfold length at t
      have l:=(Nat.div_lt_iff_lt_mul ph).mpr t
      rw [show d-1-(0+1)=d-2 by omega,carry,carry,Nat.add_zero]
      omega
    have f:=ih (by omega) (by omega)
    let D:=(h-1)*h^(d-1-(i+1))
    have q : (h-1)*h^(d-1-i)=D*h := by
      unfold D;rw [Nat.mul_assoc,←Nat.pow_succ,show (d-1-(i+1)).succ=d-1-i by omega]
    rw [q] at f
    rw [carry,carry,show mute x i=x i from keep x 0 e]
    calc
      _ ≤ (x i+(carry h (mute x) i+D*h))/h :=
        Nat.div_le_div_right (Nat.add_le_add_left f _)
      _ = _ := by rw [←Nat.add_assoc,Nat.add_mul_div_right _ _ ph]

theorem close (ph : 0<h) (pd : 2≤d) (p : Cube d (length d h) x)
    (i : Nat) (_q : i<d) :
    score d h i x≤(x (prev d i):Int) ∧ (x (prev d i):Int)≤score d h i x+↑(h-1) := by
  cases i with
  | zero =>
    have w:=cmax (i:=d-1) ph p (by omega) (by omega)
    rw [Nat.sub_self,Nat.pow_zero,Nat.mul_one] at w
    have := mute_le h (d-1) x
    simp only [score,prev,if_true];omega
  | succ i =>
    have l:=Nat.div_add_mod (x i+carry h x i) h
    have u:=Nat.mod_lt (x i+carry h x i) ph
    simp only [score,prev,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    rw [carry]
    omega

theorem first_eq (h j : Nat) (q : i≤j) (x : Pt) :
    carry h (up x j) i=carry h x i := by
  apply ceq;intro a p;exact keep x _ (by omega)

theorem score_mono (d h i : Nat) (x : Pt) :
    score d h i x≤score d h i (up x i) := by
  cases i with
  | zero =>
    have s (j) : x j≤up x 0 j := by unfold up put;split <;> simp_all <;> omega
    have w:=cmono (i:=d-1) h (fun j _=>s j)
    have := s (d-1)
    rw [score,score,show mute (up x 0)=mute x by simp [mute,up]]
    omega
  | succ i =>
    rw [score,score,first_eq h _ (Nat.le_refl _),first_eq h _ (by omega)]
    exact Int.le_refl _

end
end ThresholdCube

namespace ThresholdCube
open Boxes
open Classical
noncomputable section
variable {d n r k h a b M W i j H T : Nat} {x y z : Pt}


theorem up_lt (x : Pt) (i j : Nat) : x j≤up x i j := by
  by_cases e : j=i
  · subst j;simp [up]
  rw [up,keep _ _ e];omega

theorem step_low (x : Pt) (h i j : Nat) :
    carry h x j≤carry h (up x i) j :=
  cmono h (fun k _=>up_lt x i k)

theorem step_high (x : Pt) (ph : 0<h) (i j : Nat) :
    carry h (up x i) j≤carry h x j+1 := by
  induction j with
  | zero => simp [carry]
  | succ j ih =>
    rw [carry,carry]
    have w : up x i j+carry h (up x i) j≤ x j+carry h x j+h := by
      by_cases e : i=j
      · subst i
        rw [first_eq h _ (Nat.le_refl _),up,get];omega
      rw [up,keep _ _ (by omega)] at *
      omega
    have := Nat.div_le_div_right (c:=h) w
    rwa [Nat.add_div_right _ ph] at this

def Rise (h : Nat) (x : Pt) (i j : Nat) :=
  carry h (up x i) j=carry h x j+1

theorem no_rise (ph : 0<h) (e : ¬Rise h x i j) :
    carry h (up x i) j=carry h x j := by
  have :=step_low x h i j
  have :=step_high x ph i j
  unfold Rise at e;omega

theorem flat (l : i<j) (p : j≤k)
    (u : carry h (up x i) j=carry h x j) :
    carry h (up x i) k=carry h x k := by
  induction k with
  | zero => simp [carry]
  | succ k ih =>
    by_cases e : k+1=j
    · rw [e];exact u
    rw [carry,carry,ih (by omega)]
    congr 2
    exact keep _ _ (by omega)

theorem fixed_before (ph : 0<h) (b : Rise h x i j)
    (l : i<k) (z : k≤j) : Rise h x i k := by
  apply Classical.byContradiction
  intro bad
  have q:=flat l z (no_rise ph bad)
  unfold Rise at b;omega

theorem same_later (l : i<j) (b : Rise h x i j) (q : j<k) :
    carry h (up x i) k=carry h (up x j) k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [carry,carry]
    by_cases e : j=k
    · subst k
      unfold Rise at b
      rw [b,first_eq h _ (Nat.le_refl _)]
      congr 1
      unfold up;rw [get,keep _ _ (by omega)]
      omega
    rw [ih (by omega)]
    unfold up;rw [keep _ _ (by omega),keep (i:=j) (j:=k) _ _ (by omega)]

def csum (h : Nat) (x : Pt) (n : Nat) := mass (List.range n) (carry h x)

theorem early_sum (h : Nat) (x : Pt) (i : Nat) (a : n≤i+1) :
    csum h (up x i) n=csum h x n := by
  apply meq
  intro j t
  have := List.mem_range.mp t;exact first_eq h i (by omega) x

theorem prefix_le (ph : 0<h) (a : i<n) :
    csum h (up x i) n + i+1≤csum h x n + n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n=i
    · rw [early_sum _ _ _ (by omega)];omega
    have :=ih (by omega)
    have :=step_high x ph i n
    unfold csum at *
    rw [tail,tail];omega

theorem prefix_eq (ph : 0<h) (b : Rise h x i j)
    (a : i<n) (v : n≤j+1) :
    csum h (up x i) n + i+1=csum h x n + n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n=i
    · rw [early_sum _ _ _ (by omega)];omega
    have :=ih (by omega) (by omega)
    have w:=fixed_before ph b (show i<n by omega) (show n≤j by omega)
    unfold Rise at w;unfold csum at *
    rw [tail,tail];omega

theorem main_sum (ph : 0<h) (l : i<j) (u : j<d) (b : Rise h x i j) :
    csum h (up x i) d + i=csum h (up x j) d + j := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases e : j=d
    · subst d
      have :=prefix_eq ph b (show i<j+1 by omega) (Nat.le_refl _)
      rw [early_sum h x j (Nat.le_refl _)];omega
    have := ih (by omega)
    have q:=same_later l b (show j<d by omega)
    unfold csum at *
    rw [tail,tail];omega

theorem low_sum (ph : 0<h) (l : i<j) (u : j<d) (b : ¬Rise h x i j) :
    csum h (up x i) d + i<csum h (up x j) d + j := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases e : j=d
    · subst d
      have :=prefix_le (x:=x) ph l
      rw [early_sum h x j (Nat.le_refl _)]
      unfold csum at *
      rw [tail,tail,no_rise ph b];omega
    have :=ih (by omega)
    have :=flat l (show j≤d by omega) (no_rise ph b)
    have :=step_low x h j d
    unfold csum at *
    rw [tail,tail];omega

end
end ThresholdCube

namespace ThresholdCube
open Boxes
open Classical
noncomputable section
variable {d n r k h a b M W i j H T : Nat} {x y z : Pt}


def linear (d : Nat) (x : Pt) := mass (List.range d) (fun i=>i*x i)

theorem linear_up (l : i<d) (x : Pt) : linear d (up x i)=linear d x+i := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases e : d=i
    · subst d
      have u : linear i (up x i)=linear i x := by
        apply meq;intro j b
        have := List.mem_range.mp b
        rw [up,keep _ _ (by omega)]
      unfold linear at *
      rw [tail,tail,u,up,get,Nat.mul_succ];omega
    have := ih (by omega)
    unfold linear at *
    rw [tail,tail,up,keep _ _ e]
    unfold up at *;omega

def rank (d h : Nat) (x : Pt) := d*csum h x d+(d-1)*linear d x

theorem rank_up (l : i<d) (x : Pt) (h : Nat) :
    rank d h (up x i)+i = d*(csum h (up x i) d + i) + (d-1)*linear d x := by
  have a : (d-1)*i+i=d*i := by
    rw [←Nat.succ_mul,show (d-1).succ=d by omega]
  rw [rank,linear_up l,Nat.mul_add,Nat.mul_add];omega

theorem rank_back (p : 0<h) (l : i<j) (u : j<d) (b : Rise h x i j) :
    rank d h (up x j)<rank d h (up x i) := by
  have a:=rank_up u x h
  have y:=rank_up (show i<d by omega) x h
  rw [main_sum p l u b] at y;omega

theorem rank_forward (p : 0<h) (l : i<j) (u : j<d) (b : ¬Rise h x i j) :
    rank d h (up x i)<rank d h (up x j) := by
  have a:=rank_up u x h
  have y:=rank_up (show i<d by omega) x h
  have z:=Nat.mul_le_mul_left d (low_sum p l u b)
  rw [Nat.mul_succ] at z;omega

theorem score_first (q : 2≤d) (p : 0<j) (u : j<d) (b : Rise h x 0 j) :
    score d h 0 (up x j)≤score d h 0 (up x 0) := by
  have m:carry h (mute x) (d-1)≤carry h (mute (up x j)) (d-1) := by
    apply cmono
    intro k _
    by_cases e : k=0
    · subst k;simp [mute]
    unfold mute;rw [keep _ _ e,keep _ _ e]
    exact up_lt _ _ _
  have t : up x j (d-1)+carry h (up x j) (d-1) =
       up x 0 (d-1)+carry h (up x 0) (d-1) := by
    by_cases e : d-1=j
    · rw [e,first_eq h _ (Nat.le_refl _)]
      unfold Rise at b
      rw [b];unfold up;rw [get,keep _ _ (by omega)]
      omega
    rw [same_later p b (show j<d-1 by omega)]
    rw [up,keep _ _ e,up,keep _ _ (by omega)]
  rw [score,score,show mute (up x 0)=mute x by simp [mute,up]]
  omega

theorem score_next (ph : 0<h) (u : i+1<d)
    (v : rank d h (up x j)≤rank d h (up x (i+1))) :
    score d h (i+1) (up x j)≤score d h (i+1) (up x (i+1)) := by
  rw [score,score,first_eq (i:=i+1) h (i+1) (Nat.le_refl _),first_eq (i:=i) h (i+1) (by omega)]
  have w : carry h (up x j) (i+1)=carry h x (i+1) := by
    by_cases l : j<i+1
    · apply no_rise ph;intro b
      have :=rank_back ph l u b
      omega
    exact first_eq h j (by omega) x
  rw [w]
  have :=step_low x h j i
  omega

theorem compares (ph : 0<h) (pd : 2≤d) (l : i<d) (u : j<d)
    (v : rank d h (up x j)≤rank d h (up x i)) :
    score d h i (up x j)≤score d h i (up x i) := by
  cases i with
  | zero =>
    by_cases f : j=0
    · subst j;exact Int.le_refl _
    have p : 0<j:=by omega
    apply score_first pd p u
    apply Classical.byContradiction;intro b
    have :=rank_forward ph p u b
    omega
  | succ i => exact score_next ph l v

theorem best (d : Nat) (p : 0<d) (f : Nat → Nat) :
    ∃ i,i<d ∧ ∀ j,j<d → f i≤f j := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases e : d=0
    · exact ⟨0,by omega,fun j h=>by rw [show j=0 by omega];omega⟩
    obtain ⟨i,l,w⟩:=ih (by omega)
    by_cases a : f i≤f d
    · refine ⟨i,by omega,?_⟩
      intro j b
      by_cases r : j=d
      · rw [r];exact a
      exact w j (by omega)
    refine ⟨d,by omega,?_⟩
    intro j b
    by_cases r : j=d
    · rw [r];omega
    have :=w j (by omega);omega

theorem example_all (ph : 0<h) (pd : 2≤d) :
    Data (length d h) d (h-1) (score d h) (prev d) := by
  refine ⟨by omega,fun i _=>prev_ne pd i,prev_all,fun _ p=>close ph pd p,
    fun x _ i _ _=>score_mono d h i x,?_⟩
  intro x _ _
  obtain ⟨j,u,v⟩:=best d (by omega) (fun i=>rank d h (up x i))
  exact ⟨j,u,fun i l=>compares ph pd l u (v i l)⟩

theorem length_eval (pd : 2≤d) (h : Nat) : length d h=(h-1)*h^(d-1)+h := by
  rw [length,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,←Nat.pow_succ,
    show (d-2).succ=d-1 by omega]

#print axioms compares
#print axioms example_all
#print axioms length_eval

end
end ThresholdCube

namespace ThresholdCube
open Boxes
open Classical
noncomputable section
variable {d n r k h a b M W i j H T : Nat} {x y z : Pt}


/-- A horizontal comparison is needed only if the active coordinate rises
    by exactly one. Dimension 3 also allows this all-pairs condition. -/
def Accept (x y : Pt) (h i : Nat) :=
  x i<y i ∧ (y i=x i+1 → score 3 h i x≤score 3 h i y)

def weight3 (x : Pt) := x 0+x 1+x 2

def Earlier3 (h : Nat) (x y : Pt) :=
  weight3 x < weight3 y ∨ (weight3 x = weight3 y ∧ rank 3 h x ≤ rank 3 h y)

theorem swap (ph : 0<h) (p : Cube 3 n x) (q : Cube 3 n y) (v : Earlier3 h x y)
    (a : i<3) (b : j<3) (m : x i+1=y i) (l : y j+1=x j)
    (e : ∀ k,k<3 → k≠i → k≠j → x k=y k) : Accept x y h i := by
  let z := put x j (y j)
  have g : i≠j := by rintro rfl;omega
  have c : up z j=x := by simp [z,up,l]
  have u : up z i=y := by
    funext k
    by_cases t : k=i
    · subst k;unfold up z;rw [get,keep _ _ g,m]
    rw [up,keep _ _ t]
    by_cases r : k=j
    · subst k;exact get _ _ _
    unfold z;rw [keep _ _ r]
    by_cases h : k<3
    · exact e k h t r
    rw [p.2 k (by omega),q.2 k (by omega)]
  have same (s) (d : s<3) : weight3 (up z s)=weight3 z+1 := by
    have : s=0 ∨ s=1 ∨ s=2 := by omega
    rcases this with rfl|rfl|rfl <;> simp [weight3,up,put] <;> omega
  rw [←c,←u] at v
  have r : rank 3 h (up z j)≤rank 3 h (up z i) := by
    unfold Earlier3 at v
    rw [same i a,same j b] at v;omega
  have w:=compares ph (by omega) a b r
  rw [u,c] at w;exact ⟨by omega,fun _=>w⟩

theorem single_up (p : Cube 3 n x) (q : Cube 3 n y)
    (_a : i<3) (m : x i+1=y i) (e : ∀ k,k<3 → k≠i → x k=y k) :
    Accept x y h i := by
  have c : up x i=y := by
    funext k
    by_cases t : k=i
    · subst k;rw [up,get,m]
    rw [up,keep _ _ t]
    by_cases l : k<3
    · exact e k l t
    rw [p.2 k (by omega),q.2 k (by omega)]
  have w:=score_mono 3 h i x
  rw [c] at w;exact ⟨by omega,fun _=>w⟩

theorem both01 (a : x 0<y 0) (b : x 1<y 1) (h : Nat) : Accept x y h 1 := by
  have u := Nat.mul_le_mul_left h (Nat.div_le_div_right (c:=h) (Nat.le_of_lt a))
  refine ⟨b,fun _=>?_⟩
  simp only [score,carry,Nat.add_zero];omega

theorem both02 (ph : 2≤h) (a : x 0<y 0) (b : x 1≤y 1+2) (l : y 1≤x 1) (c : x 2<y 2) :
    Accept x y h 0 := by
  have t:=(Nat.div_le_div_right (c:=h) (show x 1+ x 0/h ≤ y 1 + y 0/h+h by
    have :=Nat.div_le_div_right (c:=h) (Nat.le_of_lt a);omega))
  rw [Nat.add_div_right _ (by omega)] at t
  have v:=Nat.div_le_div_right (c:=h) (show y 1≤x 1 by omega)
  refine ⟨a,fun _=>?_⟩
  simp only [score,carry,mute,put,Nat.add_zero,if_true,if_false,Nat.zero_div,
    show (1:Nat)≠0 by omega,show (3:Nat)-1=2 by rfl]
  omega

theorem both12 (ph : 2≤h) (a : x 0≤y 0+2) (l : y 0≤x 0)
    (b : x 1<y 1) (c : x 2<y 2) : Accept x y h 2 := by
  have m:=Nat.div_le_div_right (c:=h) (show x 0≤y 0+h by omega)
  rw [Nat.add_div_right _ (by omega)] at m
  have v:=Nat.div_le_div_right (c:=h) l
  have w:=Nat.mul_le_mul_left h (Nat.div_le_div_right (c:=h)
     (show x 1+x 0/h≤y 1+y 0/h by omega))
  refine ⟨c,fun _=>?_⟩
  simp only [score,carry,Nat.add_zero]
  omega

end
end ThresholdCube

namespace ThresholdCube
open Boxes
open Classical
noncomputable section
variable {d n r k h a b M W i j H T : Nat} {x y z : Pt}


theorem all_pairs (ph : 2≤h) (p : Cube 3 n x) (q : Cube 3 n y)
    (e : x≠y) (v : Earlier3 h x y) : ∃ i,i<3 ∧ Accept x y h i := by
  have b : weight3 x≤weight3 y := by unfold Earlier3 at v;omega
  unfold weight3 at b
  have c : x 0≠y 0 ∨ x 1≠y 1 ∨ x 2≠y 2 := by
    apply Classical.byContradiction;intro t
    apply e;funext i
    by_cases u : i<3
    · rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> omega
    rw [p.2 i (by omega),q.2 i (by omega)]
  have gap (i) (m : i<3) (g : x i+1<y i) : ∃ i,i<3 ∧ Accept x y h i :=
    ⟨i,m,by omega,fun t=>False.elim (by omega)⟩
  by_cases a0 : x 0+1<y 0
  · exact gap 0 (by decide) a0
  by_cases a1 : x 1+1<y 1
  · exact gap 1 (by decide) a1
  by_cases a2 : x 2+1<y 2
  · exact gap 2 (by decide) a2
  by_cases u : x 0<y 0 ∧ x 1<y 1
  · exact ⟨1,by decide,both01 u.1 u.2 _⟩
  by_cases t : x 0<y 0 ∧ x 2<y 2
  · exact ⟨0,by decide,both02 ph t.1 (by omega) (by omega) t.2⟩
  by_cases f : x 1<y 1 ∧ x 2<y 2
  · exact ⟨2,by decide,both12 ph (by omega) (by omega) f.1 f.2⟩
  rcases (show x 0<y 0 ∨ x 1<y 1 ∨ x 2<y 2 by omega) with h0|h1|h2
  · have r : (0:Nat)<3:=by decide
    have m : x 0+1=y 0:=by omega
    by_cases n1 : y 1<x 1
    · refine ⟨0,r,swap (by omega) p q v r (j:=1) (by decide) m (by omega) ?_⟩
      intro a u t r;rw [show a=2 by omega];omega
    by_cases n2 : y 2<x 2
    · refine ⟨0,r,swap (by omega) p q v r (j:=2) (by decide) m (by omega) ?_⟩
      intro a u t r;rw [show a=1 by omega];omega
    refine ⟨0,r,single_up p q r m ?_⟩
    intro a u e;rcases (show a=1 ∨ a=2 by omega) with rfl|rfl <;> omega
  · have r : (1:Nat)<3:=by decide
    have m : x 1+1=y 1:=by omega
    by_cases n2 : y 2<x 2
    · refine ⟨1,r,swap (by omega) p q v r (j:=2) (by decide) m (by omega) ?_⟩
      intro a u t r;rw [show a=0 by omega];omega
    by_cases n0 : y 0<x 0
    · refine ⟨1,r,swap (by omega) p q v r (j:=0) (by decide) m (by omega) ?_⟩
      intro a u t r;rw [show a=2 by omega];omega
    refine ⟨1,r,single_up p q r m ?_⟩
    intro a u e;rcases (show a=2 ∨ a=0 by omega) with rfl|rfl <;> omega
  · have r : (2:Nat)<3:=by decide
    have m : x 2+1=y 2:=by omega
    by_cases n0 : y 0<x 0
    · refine ⟨2,r,swap (by omega) p q v r (j:=0) (by decide) m (by omega) ?_⟩
      intro a u t r;rw [show a=1 by omega];omega
    by_cases n1 : y 1<x 1
    · refine ⟨2,r,swap (by omega) p q v r (j:=1) (by decide) m (by omega) ?_⟩
      intro a u t r;rw [show a=0 by omega];omega
    refine ⟨2,r,single_up p q r m ?_⟩
    intro a u e;rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;> omega

#print axioms all_pairs

end
end ThresholdCube
