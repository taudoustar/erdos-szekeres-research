import Std

/-
Bounds for sets defined by low-arity constraints on a finite cube.
Lean 4.24, standard library only. See 少坐标限制与循环分界.md.

Main statements: Boxes.cylinder_bound, Boxes.separated_bound.
-/

/- Elementary integer linear algebra -/
/-! Elementary integer linear algebra for finite sets of evaluations. -/
namespace Boxes
noncomputable section
open Classical

variable {A B : Type}

def total (l : List A) (f : A → Int) : Int :=
  match l with
  | [] => 0
  | a::as => f a + total as f

theorem teq {l : List A} {f g : A → Int} (h : ∀ x ∈ l, f x = g x) :
    total l f = total l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [total,total,h _ (by simp),ih]
    exact fun a t => h _ (by simp [t])

theorem tz (l : List A) : total l (fun _ => 0) = 0 := by
  induction l <;> simp_all [total]

theorem blank {l : List A} {f : A → Int} (h : ∀ x ∈ l, f x=0) : total l f=0 :=
  (teq h).trans (tz l)

theorem tappend (l k : List A) (f : A → Int) :
    total (l++k) f=total l f+total k f := by
  induction l <;> simp_all [total,Int.add_assoc]

theorem tplus (l : List A) (f g : A → Int) :
    total l (fun i => f i+g i) = total l f + total l g := by
  induction l <;> simp_all [total] <;> omega

theorem tminus (l : List A) (f g : A → Int) :
    total l (fun i => f i-g i) = total l f - total l g := by
  induction l <;> simp_all [total] <;> omega

theorem tmul (l : List A) (c : Int) (f : A → Int) :
    total l (fun i => c*f i) = c*total l f := by
  induction l <;> simp_all [total,Int.mul_add]

theorem tswap (l : List A) (r : List B) (f : A → B → Int) :
    total l (fun i => total r (f i))=total r (fun j => total l (fun i => f i j)) := by
  induction l with
  | nil => simp [total,tz]
  | cons x l ih => simp only [total,tplus,ih]

theorem highlight {l : List A} {x : A} (nd : l.Nodup) (hx : x∈l) (f : A → Int)
    (rest : ∀ y ∈ l, y≠x → f y=0) : total l f=f x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    obtain ⟨n,t⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hx with rfl|k
    · have h : total l f=0 := blank (fun y m =>
        rest y (.tail _ m) (fun e => n (e ▸ m)))
      simp [total,h]
    · have h := rest a (by simp) (fun e => n (e.symm ▸ k))
      rw [total,h,Int.zero_add]
      exact ih t k (fun y m => rest y (.tail _ m))

def lin (l : List A) (x y : A → Int) : Int := total l (fun i => x i*y i)

theorem lin0 (l : List A) (x : A → Int) : lin l x (fun _ => 0)=0 := by
  simp [lin,tz]

theorem lin_elim (l : List A) (x y z : A → Int) (p q : Int) :
    lin l (fun i => p*x i-q*y i) z = p*lin l x z-q*lin l y z := by
  simp only [lin,Int.sub_mul,Int.mul_assoc,tminus,tmul]

/-- Fewer equations than unknowns. The solution and every calculation
    use only integers. -/
theorem null_vec {l : List A} (nd : l.Nodup) (r : List B)
    (M : B → A → Int) (few : r.length < l.length) :
    ∃ v : A → Int, (∃ a∈l, v a≠0) ∧ ∀ b∈r, lin l (M b) v=0 := by
  induction r generalizing l M with
  | nil =>
    cases l with
    | nil => simp at few
    | cons a l => exact ⟨fun _ => 1, ⟨a,by simp,by simp⟩,by simp⟩
  | cons b r ih =>
    by_cases empty : ∀ a∈l, M b a=0
    · obtain ⟨v,w,h⟩ := ih nd M (by simp at few;omega)
      refine ⟨v,w,?_⟩
      intro t k
      rcases List.mem_cons.mp k with rfl|k
      · exact blank (fun a y => by simp [empty a y])
      exact h t k
    have ex : ∃ a∈l, M b a≠0 := by
      apply Classical.byContradiction
      intro no
      exact empty fun i y => Classical.byContradiction (fun n => no ⟨i,y,n⟩)
    obtain ⟨a,u,n⟩ := ex
    let s := l.erase a
    have ns : s.Nodup := nd.erase a
    have len : s.length=l.length-1 := List.length_erase_of_mem u
    let D (t : B) (x : A) := M b a*M t x-M t a*M b x
    obtain ⟨w,⟨x,p,k⟩,h⟩ := ih ns D (by rw [List.length_cons] at few;omega)
    let v := fun i => if i=a then -lin s (M b) w else M b a*w i
    have xp : x≠a := by
      intro e
      subst x
      exact (List.Nodup.not_mem_erase nd) p
    have wz : v x≠0 := by simpa [v,xp] using Int.mul_ne_zero n k
    refine ⟨v,⟨x,List.mem_of_mem_erase p,wz⟩,?_⟩
    intro t m
    have sep (f : A → Int) : total l f = f a + total s f := by
      have perm := List.perm_cons_erase u
      have inv {l r : List A} (z : l.Perm r) : total l f=total r f := by
        induction z with
        | nil => rfl
        | cons a _ h => simp [total,h]
        | swap => simp [total]; omega
        | trans _ _ i j => exact i.trans j
      exact inv perm
    have cut : lin l (M t) v=lin s (D t) w := by
      rw [show lin l (M t) v=M t a*v a+lin s (M t) v from sep _]
      have eq : lin s (M t) v = M b a * lin s (M t) w := by
        unfold lin
        rw [← tmul]
        apply teq
        intro j jmem
        have ne : j≠a := by
          intro e
          subst j
          exact (List.Nodup.not_mem_erase nd) jmem
        simp [v,ne,Int.mul_left_comm]
      rw [eq]
      unfold D
      rw [lin_elim]
      simp [v,Int.mul_neg,Int.sub_eq_add_neg,Int.add_comm]
    rw [cut]
    rcases List.mem_cons.mp m with rfl|m
    · exact blank (fun a _ => by simp [D])
    exact h t m
end
end Boxes

/- One-dimensional interpolation by annihilating weights -/
namespace Boxes
noncomputable section
open Classical
variable {m n h : Nat}

/-- Vanishing weighted sums for all powers of degree strictly less than m. -/
def Test (m : Nat) (l : List Nat) (w : Nat → Int) :=
  ∀ j, j<m → lin l w (fun t => (t:Int)^j) = 0

def Small (m : Nat) (f : Nat → Int) : Prop :=
  ∀ (l : List Nat) (w : Nat → Int), Test m l w → lin l w f=0

theorem scale {l : List Nat} {w : Nat → Int} (t : Test (m+1) l w) (a : Nat) :
    Test m l (fun i => w i * ((i:Int)-a)) := by
  intro j p
  have aa := t (j+1) (by omega)
  have bb := t j (by omega)
  refine Eq.trans ?_ (show lin l w (fun i => (i:Int)^(j+1)) -
      a*lin l w (fun i => (i:Int)^j)=0 by rw [aa,bb];simp)
  unfold lin
  rw [← tmul,← tminus]
  apply teq;intro i _
  dsimp only
  rw [Int.pow_succ]
  grind

def roots (l : List Nat) (t : Nat) : Int :=
  match l with
  | [] => 1
  | a::r => ((t:Int)-a)*roots r t

theorem roots_ne {l : List Nat} {t : Nat} :
    roots l t≠0 ↔ t∉l := by
  induction l with
  | nil => simp [roots]
  | cons a r ih =>
    rw [roots,Int.mul_ne_zero_iff,ih,List.mem_cons]
    grind

theorem small_roots {l : List Nat} (h : l.length<m) : Small m (roots l) := by
  induction l generalizing m with
  | nil =>
    intro l w t
    simpa [lin,roots] using t 0 (by simp at h;omega)
  | cons a r ih =>
    cases m with
    | zero => omega
    | succ m =>
      intro l w t
      have z := ih (m:=m) (by simp at h;omega) l _ (scale t a)
      simpa [lin,roots,Int.mul_assoc] using z

theorem zero_weights {l : List Nat} {w : Nat → Int} (nd : l.Nodup)
    (few : l.length≤m) (t : Test m l w) (x) (p : x∈l) : w x=0 := by
  let r := l.erase x
  have len : r.length=l.length-1 := List.length_erase_of_mem p
  have pos := List.length_pos_of_mem p
  have ok : Small m (roots r) := small_roots (by omega)
  have nz : roots r x≠0 := roots_ne.mpr (List.Nodup.not_mem_erase nd)
  have h := ok l w t
  have u : lin l w (roots r) = w x*roots r x := by
    apply highlight nd p
    intro y e f
    have mem : y∈r := (List.mem_erase_of_ne f).mpr e
    have q : roots r y=0 := Classical.byContradiction fun k => (roots_ne.mp k) mem
    rw [q,Int.mul_zero]
  exact Classical.byContradiction fun z => Int.mul_ne_zero z nz (u.symm.trans h)

theorem weights {l : List Nat} (nd : l.Nodup) (len : l.length=m+1) :
    ∃ w, Test m l w ∧ ∀ x∈l, w x≠0 := by
  obtain ⟨w,⟨x,p,z⟩,s⟩ := null_vec nd (List.range m)
    (fun j i => (i:Int)^j) (by simp [len])
  have ok : Test m l w := by
    intro j h
    have := s j (List.mem_range.mpr h)
    simpa only [lin,Int.mul_comm] using this
  refine ⟨w,ok,?_⟩
  intro y k no
  have few : (l.erase y).length≤m := by rw [List.length_erase_of_mem k,len];omega
  have next : Test m (l.erase y) w := by
    intro j h
    have a := ok j h
    unfold lin at *
    have perm := List.perm_cons_erase k
    have inv {l r : List Nat} (u : l.Perm r) (f : Nat → Int) : total l f=total r f := by
      induction u with
      | nil => rfl
      | cons a _ h => simp [total,h]
      | swap => simp [total]; omega
      | trans _ _ i j => exact i.trans j
    rw [inv perm] at a
    simpa [total,no] using a
  have ne : x≠y := fun e => z (e.symm ▸ no)
  exact z (zero_weights (nd.erase y) few next x ((List.mem_erase_of_ne ne).mpr p))

theorem test_pair {x : Nat} {l : List Nat} (nd : l.Nodup) (nx : x∉l)
    (sz : m≤l.length) :
    ∃ r : List Nat, r.Nodup ∧ r ⊆ l ∧ x ∉ r ∧
      ∃ w, Test m (x::r) w ∧ w x≠0 := by
  let r := l.take m
  have free : r ⊆ l := List.take_subset m l
  have ne : x∉r := fun e => nx (free e)
  have nr : r.Nodup := nd.sublist (List.take_sublist m l)
  have len : (x::r).length=m+1 := by simp [r,Nat.min_eq_left sz]
  obtain ⟨w,q,h⟩ := weights (List.nodup_cons.mpr ⟨ne,nr⟩) len
  exact ⟨r,nr,free,ne,w,q,h x (by simp)⟩

/-- Univariate interpolation, zero data. -/
theorem interpolate {f : Nat → Int} (p : Small m f) {l : List Nat}
    (nd : l.Nodup) (sz : m ≤ l.length) (zero : ∀ i∈l, f i=0) (x : Nat) :
    f x=0 := by
  by_cases nx : x∈l
  · exact zero x nx
  obtain ⟨r,_,sub,_,w,q,ne⟩ := test_pair nd nx sz
  have a := p _ w q
  have b : lin r w f=0 := blank fun i h => by simp [zero _ (sub h)]
  change w x*f x+lin r w f=0 at a
  rw [b,Int.add_zero] at a
  exact Classical.byContradiction fun h => Int.mul_ne_zero ne h a

theorem small_sum {A : Type} {l : List A} {w : A → Int} {f : A → Nat → Int}
    (p : ∀ i∈l, Small m (f i)) :
    Small m (fun t => total l (fun i => w i*f i t)) := by
  intro r v a
  unfold lin
  have eq i : v i*total l (fun j => w j*f j i) =
      total l (fun j => w j*(v i*f j i)) := by
    rw [← tmul]
    apply teq; intro j _
    exact Int.mul_left_comm ..
  have e := teq (l:=r) (fun i _ => eq i)
  refine e.trans ?_
  rw [tswap]
  apply blank;intro i t
  rw [tmul]
  exact by change w i * lin r v (f i)=0; rw [p _ t r v a,Int.mul_zero]

theorem scalar {f : Nat → Int} (t : Small m f) (c : Int) :
    Small m (fun i => c*f i) := by
  intro l v h
  have d := t _ _ h
  unfold lin at *
  have e : (fun i => v i*(c*f i)) = (fun i => c*(v i*f i)) :=
    funext fun _ => Int.mul_left_comm ..
  rw [e,tmul,d,Int.mul_zero]

end
end Boxes

/- Tensor arrays and their dimension -/
namespace Boxes
noncomputable section
open Classical

abbrev Pt := Nat → Nat
def put (x : Pt) (i t : Nat) : Pt := fun j => if j=i then t else x j
@[simp] theorem get (x : Pt) (i t) : put x i t i=t := by simp [put]
theorem keep {i j : Nat} (x : Pt) (t : Nat) (p : j ≠ i) : put x i t j=x j := by
  simp [put,p]
@[simp] theorem again (x : Pt) (i) : put x i (x i)=x := by
  funext j; by_cases h : j=i <;> simp [put,h]
@[simp] theorem twice (x : Pt) (i a b) : put (put x i a) i b=put x i b := by
  funext j; by_cases h : j=i <;> simp [put,h]
theorem commute {i j : Nat} (h : i≠j) (x : Pt) (a b : Nat) :
    put (put x i a) j b=put (put x j b) i a := by
  funext r
  simp [put]
  split <;> split <;> grind

def Cube (d n : Nat) (x : Pt) := (∀ i, i<d → x i<n) ∧ (∀ i, d≤i → x i=0)

def pts (n : Nat) : Nat → List Pt
  | 0 => [fun _ => 0]
  | d+1 => (List.range n).flatMap (fun t => (pts n d).map (fun x => put x d t))

variable {d n m : Nat} {x y : Pt}
theorem update (h : Cube d n x) {i t : Nat} (r : i<d) (v : t<n) :
    Cube d n (put x i t) := by
  constructor
  · intro j b;rw [put];split
    · exact v
    · exact h.1 j b
  · intro j b; rw [keep _ _ (by omega)];exact h.2 j b

theorem project {t : Nat} (p : Cube d n x) (h : t<n) : Cube (d+1) n (put x d t) := by
  constructor
  · intro j k
    by_cases g : j=d
    · simpa [g] using h
    · rw [keep _ _ g];exact p.1 j (by omega)
  intro j k
  rw [keep _ _ (by omega)];exact p.2 j (by omega)

theorem bottom (p : Cube (d+1) n x) : Cube d n (put x d 0) := by
  constructor
  · intro j k
    rw [keep _ _ (by omega)]
    exact p.1 j (by omega)
  intro j k
  by_cases h : j=d
  · simp [h]
  · rw [keep _ _ h];exact p.2 j (by omega)

theorem listed : x∈pts n d ↔ Cube d n x := by
  induction d generalizing x with
  | zero =>
    simp only [pts,List.mem_singleton]
    constructor
    · rintro rfl; simp [Cube]
    · intro h;exact funext fun i => h.2 i (Nat.zero_le _)
  | succ d ih =>
    rw [pts,List.mem_flatMap]
    constructor
    · rintro ⟨t,u,z⟩
      obtain ⟨w,b,rfl⟩ := List.mem_map.mp z
      exact project (ih.mp b) (List.mem_range.mp u)
    · intro h
      refine ⟨x d,List.mem_range.mpr (h.1 _ (by omega)),List.mem_map.mpr
        ⟨_,ih.mpr (bottom h),?_⟩⟩
      simp

theorem clean (n d : Nat) : (pts n d).Nodup := by
  induction d with
  | zero => simp [pts]
  | succ d ih =>
    rw [pts]
    generalize eq : List.range n = l
    have nd : l.Nodup := eq ▸ List.nodup_range
    clear eq
    induction l with
    | nil => simp
    | cons a l recu =>
      obtain ⟨ne,nl⟩ := List.nodup_cons.mp nd
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨?_,recu nl,?_⟩
      · unfold List.Nodup; rw [List.pairwise_map]
        apply List.Pairwise.imp_of_mem _ ih
        intro s t u v h e
        apply h
        have p := listed.mp u
        have q := listed.mp v
        funext i
        by_cases g : i=d
        · rw [g,p.2 _ (by omega),q.2 _ (by omega)]
        · simpa [put,g] using congrFun e i
      intro s u t v e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
      obtain ⟨i,k,p⟩ := List.mem_flatMap.mp v
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp p
      have aeq : a=i := by simpa using congrFun e d
      exact ne (aeq.symm ▸ k)

theorem count (n d : Nat) : (pts n d).length = n^d := by
  induction d with
  | zero => simp [pts]
  | succ d ih =>
    have size (l : List Nat) :
        (l.flatMap (fun t => (pts n d).map (fun x => put x d t))).length =
          n^d*l.length := by
      induction l <;> simp_all [Nat.mul_add,Nat.add_comm]
    rw [pts,size,List.length_range,Nat.pow_succ]

def Bounded (d m : Nat) (f : Pt → Int) : Prop :=
  ∀ i, i<d → ∀ x, Small m (fun t => f (put x i t))

def basis (m : Nat) (a x : Pt) : Nat → Int
  | 0 => 1
  | d+1 => basis m a x d * roots ((List.range m).erase (a d)) (x d)

theorem basis_eq {a b x y : Pt} (u : ∀ i, i<d → a i=b i) (v : ∀ i, i<d → x i=y i) :
    basis m a x d = basis m b y d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [basis,basis,ih (fun i h => u _ (by omega)) (fun i h => v _ (by omega)),
          u _ (by omega),v _ (by omega)]

theorem value (p : Cube d m a) (q : Cube d m x) :
    basis m a x d ≠ 0 ↔ a=x := by
  induction d generalizing x a with
  | zero =>
    have e : a=x := funext fun i => (p.2 i (by omega)).trans (q.2 i (by omega)).symm
    simp [e,basis]
  | succ d ih =>
    rw [basis,Int.mul_ne_zero_iff,roots_ne]
    constructor
    · rintro ⟨t,z⟩
      have j : x d=a d := Classical.byContradiction fun h =>
        z ((List.mem_erase_of_ne h).mpr (List.mem_range.mpr (q.1 _ (by omega))))
      rw [← basis_eq (b:=a) (y:=x) (d:=d) (a:=put a d 0) (x:=put x d 0)
        (fun i h => keep _ _ (by omega)) (fun i h => keep _ _ (by omega))] at t
      have b := (ih (bottom p) (bottom q)).mp t
      have e := congrArg (fun y => put y d (a d)) b
      dsimp only at e
      rw [twice,twice,again,← j,again] at e
      exact e
    · rintro rfl
      rw [← basis_eq (b:=a) (y:=a) (d:=d) (a:=put a d 0) (x:=put a d 0)
        (fun i h => keep _ _ (by omega)) (fun i h => keep _ _ (by omega))]
      exact ⟨(ih (bottom p) (bottom p)).mpr rfl,List.Nodup.not_mem_erase List.nodup_range⟩
theorem basis_bounded {a : Pt} (v : Cube d m a) :
    Bounded d m (fun x => basis m a x d) := by
  unfold Bounded
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    intro i r x
    have p (y : Pt) : basis m (put a d 0) y d=basis m a y d :=
      basis_eq (fun _ h => keep _ _ (by omega)) (fun _ _ => rfl)
    by_cases s : i=d
    · subst i
      have g t : basis m a (put x d t) d=basis m a x d :=
        basis_eq (fun _ _ => rfl) (fun _ h => keep _ _ (by omega))
      have sz : ((List.range m).erase (a d)).length<m := by
        have u := v.1 d (by omega)
        rw [List.length_erase_of_mem (List.mem_range.mpr u), List.length_range]
        omega
      simp only [basis,g,get]
      exact scalar (small_roots sz) _
    · have z := ih (bottom v) i (by omega) x
      simp only [p] at z
      simp only [basis,keep _ _ (Ne.symm s)]
      simp only [Int.mul_comm _ (roots _ _)]
      exact scalar z _

/-- Too few samples leave a nonzero array of small individual degrees. -/
theorem free_array {l : List Pt} (few : l.length<m^d) :
    ∃ f : Pt → Int, Bounded d m f ∧ (∃ x, Cube d m x ∧ f x≠0) ∧
      ∀ y ∈ l, f y=0 := by
  obtain ⟨v,⟨a,p,k⟩,h⟩ := null_vec (clean m d) l
    (fun y i => basis m i y d) (by rwa [count])
  let f (y : Pt) := total (pts m d) (fun i => v i * basis m i y d)
  refine ⟨f,?_,⟨a,listed.mp p,?_⟩,?_⟩
  · intro j w x
    exact small_sum (f:=fun i t => basis m i (put x j t) d)
      (fun _ g => basis_bounded (listed.mp g) _ w x)
  · have eq : f a=v a*basis m a a d := by
      apply highlight (clean m d) p
      intro y u e
      have o : basis m y a d=0 :=
        Classical.byContradiction fun t => e ((value (listed.mp u) (listed.mp p)).mp t)
      simp [o]
    rw [eq]
    exact Int.mul_ne_zero k ((value (listed.mp p) (listed.mp p)).mpr rfl)
  · intro y z
    simpa only [f,lin,Int.mul_comm] using h _ z

end
end Boxes

/- A pair of cells with a gap in every coordinate -/
namespace Boxes
noncomputable section
open Classical
variable {d n m h : Nat} {x y : Pt}

def Below (d : Nat) (x y : Pt) := ∀ i, i<d → x i≤y i
def Far (d h : Nat) (x y : Pt) := ∀ i, i<d → x i+h≤y i

theorem far_weights (u : 1≤h) (t : Nat) (ht : t<n) :
    ∃ l : List Nat, l.Nodup ∧ t∈l ∧
    (∀ j∈l, j<n ∧ (j≤t ∨ t+h≤j)) ∧
    ∃ w, Test (n-h) l w ∧ w t≠0 := by
  let r := List.range t ++ (List.range n).drop (t+h)
  have spec (j) (v : j∈r) : (j<t ∨ t+h≤j) ∧ j<n := by
    rcases List.mem_append.mp v with g|g
    · have := List.mem_range.mp g;omega
    obtain ⟨i,a,b⟩ := List.mem_iff_getElem.mp g
    rw [List.getElem_drop,List.getElem_range] at b
    simp at a
    omega
  have nd : r.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_range,List.nodup_range.sublist
      (List.drop_sublist _ _),?_⟩
    intro i v j g e
    have := List.mem_range.mp v
    obtain ⟨k,a,b⟩ := List.mem_iff_getElem.mp g
    rw [List.getElem_drop,List.getElem_range] at b
    omega
  have nx : t∉r := fun p => by have := spec _ p; omega
  have enough : n-h≤r.length := by simp [r];omega
  obtain ⟨s,v,b,z,w,p,k⟩ := test_pair nd nx enough
  refine ⟨t::s,List.nodup_cons.mpr ⟨z,v⟩,by simp,?_,w,p,k⟩
  intro j y
  rcases List.mem_cons.mp y with rfl|y
  · omega
  have := spec _ (b y)
  omega

def Bottom (n d : Nat) (f : Pt → Int) (x : Pt) : Prop :=
  Cube d n x ∧ f x≠0 ∧ ∀ y, Cube d n y → Below d y x → f y≠0 → y=x

theorem bounded_sum {f : Pt → Int} (p : Bounded (d+1) m f) (l : List Nat)
    (w : Nat → Int) :
    Bounded d m (fun x => total l (fun t => w t*f (put x d t))) := by
  intro i r x
  have he : i≠d := by omega
  simp only [commute he]
  exact small_sum (f:=fun t j => f (put (put x d t) i j))
    (fun t _ => p i (by omega) _)

theorem far_point {f : Pt → Int} (p : Bounded d (n-h) f)
    (b : Bottom n d f x) (u : 1≤h) : ∃ y, Cube d n y ∧ Far d h x y ∧ f y≠0 := by
  induction d generalizing x f with
  | zero => exact ⟨x,b.1,fun _ k => False.elim (by omega),b.2.1⟩
  | succ d ih =>
    obtain ⟨l,nd,v,ok,w,t,e⟩ := far_weights u (x d) (b.1.1 _ (by omega))
    let a := l.filter (fun j => decide (j≤x d))
    let g (z : Pt) := total a (fun j => w j*f (put z d j))
    have back (z : Pt) (y : Cube d n z) (k : Below d z (put x d 0)) (r)
        (q : r∈a) (m : f (put z d r)≠0) : put z d r=x := by
      have j := of_decide_eq_true (List.mem_filter.mp q).2
      refine b.2.2 _ (project y (ok _ (List.mem_filter.mp q).1).1) ?_ m
      intro i h
      by_cases ne : i=d
      · simpa [ne] using j
      · have := k i (by omega)
        rwa [keep _ _ ne] at this ⊢
    have m : Bottom n d g (put x d 0) := by
      refine ⟨bottom b.1,?_,?_⟩
      · have live : x d∈a := List.mem_filter.mpr ⟨v,by simp⟩
        have eq : g (put x d 0)=w (x d)*f (put (put x d 0) d (x d)) := by
          apply highlight (nd.filter _) live
          intro j v ne
          have z : f (put (put x d 0) d j)=0 := by
            apply Classical.byContradiction
            intro q
            have := congrFun (back _ (bottom b.1) (fun _ _ => Nat.le_refl _) _ v q) d
            simp [ne] at this
          rw [z,Int.mul_zero]
        rw [eq,twice,again]
        exact Int.mul_ne_zero e b.2.1
      intro y q r s
      apply Classical.byContradiction
      intro ne
      apply s
      apply blank
      intro j v
      have z : f (put y d j)=0 := by
        apply Classical.byContradiction
        intro l
        have a := back y q r j v l
        have := congrArg (fun z => put z d 0) a
        dsimp only at this
        rw [twice,← q.2 d (by omega),again] at this
        exact ne (by simpa [q.2 d (by omega)] using this)
      rw [z,Int.mul_zero]
    obtain ⟨y,s,c,ny⟩ := ih (bounded_sum p a w) m
    have more : ∃ j∈l, x d+h≤j ∧ f (put y d j)≠0 := by
      apply Classical.byContradiction
      intro no
      apply ny
      have eq := p d (by omega) y l w t
      have cut := List.filter_append_perm (fun j => decide (j≤x d)) l
      have inv {l r : List Nat} (z : l.Perm r) (f : Nat → Int) : total l f=total r f := by
        induction z with
        | nil => rfl
        | cons a _ h => simp [total,h]
        | swap => simp [total];omega
        | trans _ _ i j => exact i.trans j
      unfold lin at eq
      rw [← inv cut,tappend] at eq
      have zero : total (l.filter (fun j => !decide (j≤x d)))
          (fun j => w j*f (put y d j))=0 := by
        apply blank
        intro j h
        have v := (List.mem_filter.mp h).1
        have gt : ¬ j≤x d := by simpa using (List.mem_filter.mp h).2
        have z : f (put y d j)=0 := Classical.byContradiction fun e =>
          no ⟨j,v,(ok _ v).2.resolve_left gt,e⟩
        rw [z,Int.mul_zero]
      rw [zero,Int.add_zero] at eq
      exact eq
    obtain ⟨j,v,near,r⟩ := more
    refine ⟨_,project s (ok _ v).1,?_,r⟩
    intro i w
    by_cases e : i=d
    · simpa [e] using near
    · have := c i (by omega)
      rwa [keep _ _ e] at this ⊢
theorem bottom_exists {f : Pt → Int} (w : ∃ x, Cube d n x ∧ f x≠0) :
    ∃ x, Bottom n d f x := by
  let l := (pts n d).filter fun x => decide (f x≠0)
  have ok (x) : x∈l ↔ Cube d n x ∧ f x≠0 := by simp [l,listed]
  have ne : l≠[] := by
    obtain ⟨x,h⟩ := w
    exact List.ne_nil_of_mem ((ok _).mpr h)
  have aux (g : List Pt) (u : g≠[]) :
      ∃ x∈g, ∀ y∈g, Below d y x → Below d x y := by
    induction g with
    | nil => contradiction
    | cons a r ih =>
      by_cases z : r=[]
      · simp [z]
      obtain ⟨x,p,s⟩ := ih z
      by_cases e : Below d a x
      · refine ⟨a,by simp,?_⟩
        intro y h v
        rcases List.mem_cons.mp h with rfl|k
        · exact v
        have j := s y k (fun i b => Nat.le_trans (v i b) (e i b))
        exact fun i b => Nat.le_trans (e i b) (j i b)
      refine ⟨x,.tail _ p,?_⟩
      intro y h v
      rcases List.mem_cons.mp h with rfl|k
      · contradiction
      exact s _ k v
  obtain ⟨x,p,r⟩ := aux l ne
  obtain ⟨q,t⟩ := (ok x).mp p
  refine ⟨x,q,t,?_⟩
  intro y h k f
  have le := r y ((ok y).mpr ⟨h,f⟩) k
  funext i
  by_cases z : i<d
  · exact Nat.le_antisymm (k i z) (le i z)
  · rw [h.2 i (by omega),q.2 i (by omega)]

/-- Every set of samples that rules out an h-separated pair in the
    support of every array vanishing on it has at least (n-h)^d cells. -/
theorem enough_samples {l : List Pt} (u : 1≤h) (v : h≤n)
    (detect : ∀ f, Bounded d (n-h) f → (∀ y∈l, f y=0) →
      ∀ x y, Cube d n x → Cube d n y → Far d h x y → f x≠0 → f y=0) :
    (n-h)^d ≤ l.length := by
  apply Nat.le_of_not_lt
  intro few
  obtain ⟨f,p,g,t⟩ := free_array few
  obtain ⟨x,a⟩ := g
  have ux : Cube d n x :=
    ⟨fun i z => Nat.lt_of_lt_of_le (a.1.1 i z) (by omega), a.1.2⟩
  obtain ⟨y,s⟩ := bottom_exists (d:=d) (n:=n) (f:=f) ⟨x,ux,a.2⟩
  obtain ⟨r,b,c,h⟩ := far_point p s u
  exact h (detect f p t _ _ s.1 b c s.2.1)

end
end Boxes

/- Selecting the lightest levels -/
namespace Boxes
noncomputable section
open Classical

variable {A : Type}

def mass (l : List A) (f : A → Nat) : Nat :=
  match l with
  | [] => 0
  | x::r => f x + mass r f

theorem mass_le {l : List A} {f : A → Nat} {v : Nat} (g : ∀ x∈l,f x≤v) :
    mass l f ≤ l.length * v := by
  induction l with
  | nil => simp [mass]
  | cons x r ih =>
    have b := g x (by simp)
    have t := ih (fun y h => g _ (.tail _ h))
    rw [mass,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem peak {l : List A} (p : l≠[]) (f : A → Nat) :
    ∃ x∈l, ∀ y∈l, f y≤f x := by
  induction l with
  | nil => contradiction
  | cons a r ih =>
    by_cases w : r=[]
    · simp [w]
    obtain ⟨x,u,h⟩ := ih w
    by_cases t : f a ≤ f x
    · refine ⟨x,.tail _ u,?_⟩
      intro y m
      rcases List.mem_cons.mp m with rfl|m
      · exact t
      exact h _ m
    refine ⟨a,by simp,?_⟩
    intro y m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    have := h y m;omega

theorem mperm {l r : List A} (h : l.Perm r) (f : A → Nat) :
    mass l f = mass r f := by
  induction h with
  | nil => rfl
  | cons a _ h => simp [mass,h]
  | swap => simp [mass]; omega
  | trans _ _ i j => exact i.trans j

theorem light {l : List Nat} (f : Nat → Nat) (nd : l.Nodup)
    {m : Nat} (p : 0<m) (h : m ≤ l.length) :
    ∃ k : List Nat, k.Nodup ∧ k ⊆ l ∧ k.length=m ∧
      l.length * mass k f ≤ m * mass l f := by
  generalize eq : l.length=n at *
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    by_cases w : m=n
    · subst n;exact ⟨l,nd,fun _ g => g,w.symm,by rw [w]; omega⟩
    obtain ⟨a,u,b⟩ := peak (l:=l) (by intro e; simp [e] at eq;omega) f
    let s := l.erase a
    have len : s.length=n-1 := by rw [show s.length=_ from List.length_erase_of_mem u,eq]
    have d : mass l f=f a+mass s f := mperm (List.perm_cons_erase u) f
    have c : n*mass s f≤(n-1)*mass l f := by
      have z := mass_le b
      rw [eq] at z
      have j := Nat.mul_le_mul_left n (Nat.le_of_eq d)
      have k := Nat.mul_le_mul_left n (Nat.le_of_eq d.symm)
      rw [Nat.mul_add] at j k
      rw [Nat.sub_mul,Nat.one_mul]
      omega
    obtain ⟨k,g,t,r,q⟩ := ih (n-1) (by omega) (nd.erase a) len (by omega)
    refine ⟨k,g,fun _ b => List.mem_of_mem_erase (t b),r,?_⟩
    have step := Nat.mul_le_mul_left n q
    have next := Nat.mul_le_mul_left m c
    apply Nat.le_of_mul_le_mul_left (c:=n-1) _ (by omega)
    rw [Nat.mul_left_comm n] at step
    rw [Nat.mul_left_comm m (n-1)] at next
    rw [Nat.mul_left_comm m n] at next
    exact Nat.le_trans step next

def amount (l : List Pt) (i : Nat) (s : List Nat) :=
  l.filter fun x => decide (x i ∈ s)

theorem mass_lines (l : List Pt) (i : Nat) {s : List Nat} (p : s.Nodup) :
    mass s (fun a => (l.filter fun x => decide (x i=a)).length) =
    (amount l i s).length := by
  induction s with
  | nil => induction l <;> simp_all [mass,amount]
  | cons a s ih =>
    obtain ⟨g,nd⟩ := List.nodup_cons.mp p
    rw [mass,ih nd]
    unfold amount
    clear ih
    induction l with
    | nil => simp
    | cons x l t =>
      by_cases u : x i=a
      · simp [u,g,t,Nat.add_comm,Nat.add_assoc]
      by_cases j : x i∈s <;> simp [u,j,t,Nat.add_comm,Nat.add_left_comm]

theorem take_axis {l : List Pt} {i n m : Nat}
    (ok : ∀ x∈l,x i<n) (p : 0<m) (q : m≤n) :
    ∃ k : List Nat, k.Nodup ∧ k ⊆ List.range n ∧ k.length=m ∧
      n*(amount l i k).length ≤ m*l.length := by
  obtain ⟨k,a,b,d,h⟩ := light (l:=List.range n)
    (fun t => (l.filter fun x => decide (x i=t)).length) List.nodup_range p (by simpa)
  rw [List.length_range,mass_lines l i a,mass_lines l i List.nodup_range] at h
  have e : amount l i (List.range n)=l := by
    apply List.filter_eq_self.mpr
    intro x z;simpa using ok x z
  rw [e] at h
  exact ⟨k,a,b,d,h⟩

end
end Boxes

/- Sample recovery and the cylinder bound -/
namespace Boxes
noncomputable section
open Classical
variable {d n m h a r : Nat}

/-- A cylinder with some cells already known. On each free axis, select
    the m levels meeting the fewest cells still to be determined. -/
theorem sample_box (G : List Nat) (nd : G.Nodup) (valid : ∀ i∈G, i<d)
    (l : List Pt) (R : Pt → Prop) (coord : ∀ x∈l, Cube d n x)
    (close : ∀ x∈l, ∀ i∈G, ∀ t, t<n → put x i t∈l ∨ R (put x i t))
    (p : 0<m) (q : m≤n) :
    ∃ s : List Pt, n^G.length*s.length ≤ m^G.length*l.length ∧
      ∀ f, Bounded d m f → (∀ x, R x → f x=0) →
        (∀ x∈s, f x=0) → ∀ x∈l, f x=0 := by
  induction G generalizing l with
  | nil => exact ⟨l,Nat.le_refl _,fun _ _ _ g => g⟩
  | cons i g ih =>
    obtain ⟨ne,dg⟩ := List.nodup_cons.mp nd
    have v := valid i (by simp)
    obtain ⟨k,j,u,len,z⟩ := take_axis (fun x h => (coord x h).1 i v) p q
    have ok : ∀ x∈amount l i k, Cube d n x :=
      fun x h => coord _ (List.mem_filter.mp h).1
    have cl : ∀ x∈amount l i k, ∀ b∈g, ∀ t, t<n →
        put x b t ∈ amount l i k ∨ R (put x b t) := by
      intro x e b w t ht
      obtain ⟨e,tk⟩ := List.mem_filter.mp e
      rcases close x e b (.tail _ w) t ht with h|h
      · have a : i≠b := by intro r;subst i;contradiction
        exact Or.inl (List.mem_filter.mpr ⟨h,by rwa [keep _ _ a]⟩)
      · exact Or.inr h
    obtain ⟨s,bound,done⟩ := ih dg (fun _ w => valid _ (.tail _ w)) _ ok cl
    refine ⟨s,?_,?_⟩
    · rw [List.length_cons,Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc]
      rw [Nat.mul_left_comm]
      apply Nat.le_trans (Nat.mul_le_mul_left n bound)
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ z
    intro f b known sample x hx
    have tr (t) (e : t∈k) : f (put x i t)=0 := by
      rcases close x hx i (by simp) t (List.mem_range.mp (u e)) with h|h
      · exact done f b known sample _ (List.mem_filter.mpr ⟨h,by simpa using e⟩)
      · exact known _ h
    simpa using interpolate (b i v x) j (by omega) tr (x i)

def Agree (G : List Nat) (x y : Pt) := ∀ i, i∉G → y i=x i

/-- Every excluded cell lies in an excluded cylinder with a free axes. -/
def Cylinders (d n a : Nat) (P : Pt → Prop) :=
  ∀ x, Cube d n x → ¬P x → ∃ G : List Nat, G.Nodup ∧ G.length=a ∧
    (∀ i∈G,i<d) ∧ ∀ y, Cube d n y → Agree G x y → ¬P y

variable {P : Pt → Prop}
theorem sample_all (locality : Cylinders d n a P) (p : 0<m) (q : m≤n)
    (l : List Pt) (ok : ∀ x∈l, Cube d n x ∧ ¬P x) :
    ∃ s : List Pt, n^a*s.length ≤ m^a*l.length ∧
      ∀ f, Bounded d m f → (∀ x, Cube d n x → ¬P x → x∉l → f x=0) →
        (∀ x∈s, f x=0) → ∀ x∈l, f x=0 := by
  by_cases nl : l=[]
  · subst l; exact ⟨[],by simp,fun _ _ _ h => h⟩
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l nl
  obtain ⟨cx,px⟩ := ok _ hx
  obtain ⟨G,nd,sz,val,out⟩ := locality x cx px
  let e : Pt → Bool := fun y => decide (Agree G x y)
  let B := l.filter e
  let rest := l.filter fun y => !e y
  have cut : B.length+rest.length=l.length := by
    simpa only [List.length_append] using (List.filter_append_perm e l).length_eq
  have bx : x ∈ B := List.mem_filter.mpr ⟨hx,decide_eq_true (fun _ _ => rfl)⟩
  have lt : rest.length<l.length := by have := List.length_pos_of_mem bx;omega
  let R : Pt → Prop := fun y => Cube d n y ∧ ¬P y ∧ y∉l
  have cr (y) (w : y∈B) : Cube d n y := (ok _ (List.mem_filter.mp w).1).1
  have cl (y) (w : y∈B) (i) (vi : i∈G) (t) (ht : t<n) :
      put y i t∈B ∨ R (put y i t) := by
    have c := update (cr y w) (val i vi) ht
    have ag : Agree G x y := of_decide_eq_true (List.mem_filter.mp w).2
    have u : Agree G x (put y i t) := by
      intro j g
      rw [keep _ _ (by intro h;subst i;contradiction),ag _ g]
    by_cases j : put y i t ∈ l
    · exact Or.inl (List.mem_filter.mpr ⟨j,decide_eq_true u⟩)
    exact Or.inr ⟨c,out _ c u,j⟩
  obtain ⟨s,b,bs⟩ := sample_box G nd val B R cr cl p q
  obtain ⟨v,g,gs⟩ := sample_all locality p q rest (fun _ w => ok _ (List.mem_filter.mp w).1)
  refine ⟨s++v,?_,?_⟩
  · rw [sz] at b
    rw [List.length_append,Nat.mul_add,← cut,Nat.mul_add]
    exact Nat.add_le_add b g
  intro f pf know test
  have zs := bs f pf (fun _ r => know _ r.1 r.2.1 r.2.2)
    (fun _ w => test _ (List.mem_append_left _ w))
  have u (y) (c : Cube d n y) (a : ¬P y) (w : y∉rest) : f y=0 := by
    by_cases j : y∈l
    · apply zs;apply List.mem_filter.mpr;refine ⟨j,?_⟩
      cases h : e y
      · exact False.elim (w (List.mem_filter.mpr ⟨j,by simp [h]⟩))
      rfl
    exact know _ c a j
  have zv := gs f pf u (fun _ w => test _ (List.mem_append_right _ w))
  intro y j
  by_cases b : e y=true
  · exact zs _ (List.mem_filter.mpr ⟨j,b⟩)
  exact zv _ (List.mem_filter.mpr ⟨j,by simpa using b⟩)
termination_by l.length
decreasing_by exact lt

def size (d n : Nat) (P : Pt → Prop) :=
  ((pts n d).filter fun x => decide (P x)).length

def Sparse (d n h : Nat) (P : Pt → Prop) :=
  ∀ f, Bounded d (n-h) f → (∀ x, Cube d n x → ¬P x → f x=0) →
    ∀ x y, Cube d n x → Cube d n y → Far d h x y → f x≠0 → f y=0

/-- The cylinder bound also works when the support of each admissible
    array has no separated pair, even if P itself does have such pairs. -/
theorem cylinder_bound (locality : Cylinders d n a P) (dim : a+r=d)
    (u : 1≤h) (v : h<n) (sparse : Sparse d n h P) :
    size d n P+n^a*(n-h)^r ≤ n^d := by
  let l := (pts n d).filter fun x => !decide (P x)
  have cover (x) : x∈l ↔ Cube d n x ∧ ¬P x := by simp [l,listed]
  have split : size d n P+l.length=n^d := by
    simpa only [List.length_append,count] using
      (List.filter_append_perm (fun x => decide (P x)) (pts n d)).length_eq
  obtain ⟨s,b,t⟩ := sample_all locality (m:=n-h) (by omega) (by omega)
    l (fun _ w => (cover _).mp w)
  have enough : (n-h)^d≤s.length := by
    apply enough_samples u (by omega)
    intro f p test
    have z := t f p (fun x c w e => False.elim (e ((cover x).mpr ⟨c,w⟩))) test
    exact sparse f p (fun x c w => z _ ((cover x).mpr ⟨c,w⟩))
  have z := Nat.le_trans (Nat.mul_le_mul_left (n^a) enough) b
  rw [← dim,Nat.pow_add,Nat.mul_left_comm] at z
  have := Nat.le_of_mul_le_mul_left z (Nat.pow_pos (by omega))
  omega

theorem separated_bound (locality : Cylinders d n a P) (dim : a+r=d)
    (u : 1≤h) (v : h<n)
    (no : ∀ x y, Cube d n x → Cube d n y → P x → P y → ¬Far d h x y) :
    size d n P+n^a*(n-h)^r ≤ n^d := by
  apply cylinder_bound locality dim u v
  intro f _ z x y cx cy far nx
  exact z _ cy (fun py => no _ _ cx cy
    (Classical.byContradiction (fun px => nx (z _ cx px))) py far)

#print axioms cylinder_bound
#print axioms separated_bound

def Core (d n h : Nat) (P : Pt → Prop) (x : Pt) :=
  P x ∧ ∀ i, i<d → ∃ a b, a+h≤b ∧ b<n ∧ P (put x i a) ∧ P (put x i b)

theorem line_pair {f : Pt → Int} {x : Pt} {i : Nat} (u : 1≤h)
    (p : Bounded d (n-h) f) (c : Cube d n x) (hi : i<d) (e : f x≠0) :
    ∃ a b, a+h≤b ∧ b<n ∧ f (put x i a)≠0 ∧ f (put x i b)≠0 := by
  let g : Pt → Int := fun y => f (put x i (y 0))
  have b : Bounded 1 (n-h) g := by
    intro k hk y
    obtain rfl : k=0 := by omega
    simpa only [g,get] using p i hi x
  have gx : ∃ z, Cube 1 n z ∧ g z≠0 := by
    refine ⟨put (fun _ => 0) 0 (x i),project (by simp [Cube]) (c.1 i hi),?_⟩
    simpa [g]
  obtain ⟨z,t⟩ := bottom_exists gx
  obtain ⟨w,s,l,k⟩ := far_point b t u
  exact ⟨z 0,w 0,l _ (by decide),s.1 _ (by decide),t.2.1,k⟩

theorem core_bound (locality : Cylinders d n a P) (dim : a+r=d)
    (u : 1≤h) (v : h<n)
    (no : ∀ x y, Cube d n x → Cube d n y → Core d n h P x → Core d n h P y →
      ¬Far d h x y) :
    size d n P+n^a*(n-h)^r ≤ n^d := by
  apply cylinder_bound locality dim u v
  intro f b z x y cx cy far nx
  have inside (w) (c : Cube d n w) (e : f w≠0) : P w :=
    Classical.byContradiction (fun j => e (z _ c j))
  have onCore (w) (c : Cube d n w) (e : f w≠0) : Core d n h P w := by
    refine ⟨inside _ c e,?_⟩
    intro i hi
    obtain ⟨k,l,p,q,g,t⟩ := line_pair u b c hi e
    exact ⟨k,l,p,q,inside _ (update c hi (by omega)) g,inside _ (update c hi q) t⟩
  exact Classical.byContradiction (fun ny => no _ _ cx cy
    (onCore _ cx nx) (onCore _ cy ny) far)

#print axioms core_bound

end
end Boxes
