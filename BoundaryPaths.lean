import Interlace

/-!
# An antitone system with two types of tests

Coordinates are indexed from zero. A context is the function counting
the *other* coordinates at least k, for each threshold k.
-/
namespace Gate
open Classical
noncomputable section
abbrev Vec := Nat → Nat

def tick (r k : Nat) := if k ≤ r then 1 else 0

def mass : Nat → Vec → Vec
 | 0, _, _ => 0
 | d+1, v, k => mass d v k + tick (v d) k

def ctx (d : Nat) (v : Vec) (i : Nat) : Vec :=
  fun k => mass d v k - tick (v i) k

def Below (u v : Vec) := ∀ k, u k ≤ v k

theorem up {i j : Nat} (p : i≤j) (k : Nat) : tick i k ≤ tick j k := by
  unfold tick;split <;> split <;> omega

variable {d i j k : Nat}
section
variable {v w : Vec}

theorem mass_mono (le : ∀ t,t<d → v t≤w t) (k : Nat) :
    mass d v k ≤ mass d w k := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    simp only [mass]
    exact Nat.add_le_add (ih (fun _ t => le _ (by omega))) (up (le d (by omega)) k)

theorem mass_change (p : i<d) (same : ∀ t,t<d → t≠i → v t=w t) (k : Nat) :
    mass d v k + tick (w i) k = mass d w k + tick (v i) k := by
  induction d with
  | zero => omega
  | succ d ih =>
    simp only [mass]
    by_cases q : i=d
    · subst i
      have a := mass_mono (v:=v) (w:=w) (d:=d)
        (fun t h => Nat.le_of_eq (same t (by omega) (by omega))) k
      have b := mass_mono (v:=w) (w:=v) (d:=d)
        (fun t h => Nat.le_of_eq (same t (by omega) (by omega)).symm) k
      omega
    · rw [same d (by omega) (Ne.symm q)]
      have := ih (by omega) (fun t h => same t (by omega))
      omega

theorem ctx_change (p : i<d) (same : ∀ t,t<d → t≠i → v t=w t) :
    ctx d v i=ctx d w i := by
  funext k
  have := mass_change p same k
  unfold ctx;omega

theorem mass_switch (a : i<d) (b : j<d) (q : i≠j)
    (one : v i=w j) (two : v j=w i)
    (same : ∀ t,t<d → t≠i → t≠j → v t=w t) : mass d v=mass d w := by
  let u : Vec := fun t => if t=i then w i else v t
  funext k
  have f := mass_change (v:=v) (w:=u) a (by
    intro t _ e;simp [u,e]) k
  have g := mass_change (v:=u) (w:=w) b (by
    intro t t0 e
    by_cases r : t=i
    · subst t;simp [u]
    simpa [u,r] using same t t0 r e) k
  simp only [u,if_pos rfl,if_neg (Ne.symm q),one,two] at f g
  omega

theorem ctx_rev (d : Nat) (p : v i≤v j) :
    Below (ctx d v j) (ctx d v i) := by
  intro k
  have := up p k
  unfold ctx;omega

theorem ctx_mono (le : ∀ t,t<d → v t≤w t) (p : i<d) :
    Below (ctx d v i) (ctx d w i) := by
  let u : Vec := fun t => if t=i then w i else v t
  have e := ctx_change (v:=v) (w:=u) p (by intro t _ g;simp [u,g])
  rw [e]
  intro k
  have t := mass_mono (v:=u) (w:=w) (d:=d) (by
    intro t f;unfold u;split
    next e => rw [e];exact Nat.le_refl _
    next => exact le t f) k
  have s : u i=w i := by simp [u]
  simp only [ctx,s];omega

end
structure Tests where
  pass : Nat → Vec → Prop
  lower : ∀ {a b u v}, a≤b → Below u v → pass a v → pass b u

structure Row (d : Nat) where
  x : Vec
  g : Vec
  unit : ∀ i,i<d → g i≤1
  pos : ∀ i,i<d → 1≤x i
  sorted : ∀ i j,i<j → j<d → x i≤x j
  ties : ∀ i j,i<j → j<d → x i=x j → g i≤g j

namespace Row
variable (r : Row d) (T : Tests) {a b : Nat}

def v (a b : Nat) : Vec :=
  fun i => if (r.g i=0 ∧ i<a) ∨ (r.g i=1 ∧ i<b) then r.x i-1 else r.x i

def ok (a b i : Nat) := T.pass (r.g i) (ctx d (r.v a b) i)

structure Good (a b : Nat) : Prop where
  low : ∀ i,i<a → r.g i=0 → ¬r.ok T a b i
  high : ∀ i,b≤i → i<d → r.g i=1 → r.ok T a b i

def Closed (a b : Nat) :=
  (a=d ∨ (r.g a=0 ∧ r.ok T a b a)) ∧
  (b=0 ∨ (r.g (b-1)=1 ∧ ¬r.ok T a b (b-1))) ∧
  (a≥b ∨ r.x a≠r.x (b-1))

theorem ok_rev (s : r.g i≤r.g j) (t : r.v a b i≤r.v a b j) :
    r.ok T a b i → r.ok T a b j := T.lower s (ctx_rev d t)

theorem slidA {t : Nat} (q : t≠a) : r.v (a+1) b t=r.v a b t := by
  unfold v;split <;> split <;> first | rfl | omega

theorem slidB {t : Nat} (q : t≠b) : r.v a (b+1) t=r.v a b t := by
  unfold v;split <;> split <;> first | rfl | omega

theorem ok_same {a' b' : Nat} (t : r.v a b=r.v a' b') :
    r.ok T a b i ↔ r.ok T a' b' i := by unfold ok;rw [t]
end Row
end
end Gate

namespace Gate.Row
open Classical
noncomputable section
variable {d a b i j : Nat} {r : Row d} {T : Tests}

theorem advA (g : r.Good T a b) (ad : a<d)
    (q : ¬(r.g a=0 ∧ r.ok T a b a)) : r.Good T (a+1) b := by
  have fall : ∀ t, t<d → r.v (a+1) b t≤r.v a b t := by
    intro t _
    unfold v;split <;> split <;> omega
  by_cases f : r.g a=0
  · have k : ¬r.ok T (a+1) b a := by
      intro u
      apply q;refine ⟨f,?_⟩
      unfold ok at *
      rwa [ctx_change (v:=r.v (a+1) b) (w:=r.v a b) ad (fun _ _ => r.slidA)] at u
    constructor
    · intro i w z h
      apply k
      by_cases e : i=a
      · subst i;exact h
      have l := r.sorted i a (by omega) ad
      apply r.ok_rev T (by omega) _ h
      simp only [v];split <;> split <;> omega
    · intro j y e t
      exact T.lower (Nat.le_refl _) (ctx_mono fall e) (g.high j y e t)
  · have eq : r.v (a+1) b=r.v a b := by
      funext i;by_cases u : i=a
      · subst i;simp [v,f]
      exact r.slidA u
    constructor
    · intro i w z;rw [r.ok_same T eq]
      exact g.low i (by by_cases u : i=a;subst i;contradiction;omega) z
    · intro j y e t;rw [r.ok_same T eq];exact g.high j y e t

theorem advB (g : r.Good T a (b+1)) (ad : a≤d) (bd : b<d)
    (q : ¬(r.g b=1 ∧ ¬r.ok T a (b+1) b)) : r.Good T a b := by
  have rise : ∀ t,t<d → r.v a (b+1) t ≤ r.v a b t := by
    intro t _
    unfold v;split <;> split <;> omega
  by_cases f : r.g b=1
  · have k : r.ok T a b b := by
      have h : r.ok T a (b+1) b := by apply Classical.byContradiction;intro e;exact q ⟨f,e⟩
      unfold ok at *
      rwa [ctx_change (v:=r.v a (b+1)) (w:=r.v a b) bd (fun _ _ => r.slidB)] at h
    constructor
    · intro i w z h
      have p : i<d := by omega
      exact g.low i w z (T.lower (Nat.le_refl _) (ctx_mono rise p) h)
    · intro i w z t
      by_cases e : i=b
      · subst i;exact k
      have l := r.sorted b i (by omega) z
      apply r.ok_rev T (by omega) _ k
      simp only [v];split <;> split <;> omega
  · have eq : r.v a (b+1)=r.v a b := by
      funext i;by_cases u : i=b
      · subst i;simp [v,f]
      exact r.slidB u
    constructor
    · intro i w z;rw [←r.ok_same T eq];exact g.low i w z
    · intro i w e z;rw [←r.ok_same T eq]
      exact g.high i (by by_cases u : i=b;subst i;contradiction;omega) e z
end
end Gate.Row

namespace Gate.Row
open Classical
noncomputable section
variable {d a b i j : Nat} {r : Row d} {T : Tests}

theorem advAB (g : r.Good T a (b+1)) (bd : b<d) (ab : a<b)
    (x : r.x a=r.x b)
    (fa : r.g a=0 ∧ r.ok T a (b+1) a)
    (fb : r.g b=1 ∧ ¬r.ok T a (b+1) b) :
    r.Good T (a+1) b := by
  have one : r.v a (b+1) a=r.v (a+1) b b := by simp [v,fa.1,fb.1,x]
  have two : r.v a (b+1) b=r.v (a+1) b a := by simp [v,fa.1,fb.1,x]
  have rest : ∀ t,t≠a → t≠b → r.v a (b+1) t=r.v (a+1) b t := by
    intro t u w
    rw [r.slidA u,r.slidB w]
  have eq := mass_switch (v:=r.v a (b+1)) (w:=r.v (a+1) b)
    (by omega : a<d) bd (by omega) one two (fun t _ => rest t)
  have go : ∀ i j, r.v a (b+1) i=r.v (a+1) b j →
      ctx d (r.v a (b+1)) i = ctx d (r.v (a+1) b) j := by
    intro i j e
    funext k;unfold ctx;rw [eq,e]
  constructor
  · intro i w z h
    by_cases e : i=a
    · subst i
      apply fb.2
      unfold ok;rw [go b a two]
      exact T.lower (by omega : r.g a≤r.g b) (fun _ => Nat.le_refl _) h
    apply g.low i (by omega) z
    unfold ok;rw [go i i (rest i e (by omega))]
    exact h
  · intro j w t z
    by_cases e : j=b
    · subst j
      have k := fa.2
      unfold ok at *
      rw [go a b one] at k
      exact T.lower (by omega : r.g a≤r.g b) (fun _ => Nat.le_refl _) k
    unfold ok;rw [←go j j (rest j (by omega) e)]
    exact g.high j (by omega) t z

theorem finish (r : Row d) (T : Tests) :
    ∃ a b,a≤d ∧ b≤d ∧ r.Good T a b ∧ r.Closed T a b := by
  suffices ∀ k a b, a≤d → b≤d → r.Good T a b → d-a+b≤k →
      ∃ a b,a≤d ∧ b≤d ∧ r.Good T a b ∧ r.Closed T a b from
    this (d+d) 0 d (by omega) (by omega)
      ⟨fun _ w => by omega,fun _ u w => by omega⟩ (by omega)
  intro k
  induction k with
  | zero =>
    intro a b ad bd g l
    exact ⟨a,b,ad,bd,g,.inl (by omega),.inl (by omega),.inl (by omega)⟩
  | succ k ih =>
    intro a b ad bd g l
    by_cases fa : a=d ∨ (r.g a=0 ∧ r.ok T a b a)
    · cases b with
      | zero => exact ⟨a,0,ad,bd,g,fa,.inl rfl,.inl (by omega)⟩
      | succ b =>
        by_cases fb : r.g b=1 ∧ ¬r.ok T a (b+1) b
        · by_cases q : a≥b+1 ∨ r.x a≠r.x b
          · exact ⟨a,b+1,ad,bd,g,fa,.inr fb,q⟩
          have t := fa.resolve_left (by omega)
          have x : r.x a=r.x b := by apply Classical.byContradiction;intro e;exact q (.inr e)
          have ab : a<b := by
            by_cases e : a=b
            · subst a;omega
            omega
          exact ih (a+1) b (by omega) (by omega) (advAB g bd ab x t fb) (by omega)
        exact ih a b ad (by omega) (advB g ad bd fb) (by omega)
    exact ih (a+1) b (by omega) bd (advA g (by omega) (fun t => fa (.inr t))) (by omega)
end
end Gate.Row

namespace Gate.Row
open Classical
noncomputable section
variable {d a b i j : Nat} {r : Row d} {T : Tests}

theorem ordered (_ad : a≤d) (bd : b≤d) (c : r.Closed T a b) (ij : i<j) (jd : j<d) :
    r.v a b i ≤ r.v a b j := by
  have xi := r.sorted i j ij jd
  have tie := r.ties i j ij jd
  have u := r.unit i (by omega)
  have vj := r.unit j jd
  have cut : b≤a := by
    apply Classical.byContradiction;intro h
    have g := c.1.resolve_left (by omega)
    have f := c.2.1.resolve_left (by omega)
    have ab : a<b-1 := by
      by_cases eq : a=b-1
      · rw [eq] at g;omega
      omega
    have x := r.sorted a (b-1) ab (by omega)
    have := c.2.2
    apply f.2
    apply r.ok_rev T (by omega) _ g.2
    unfold v;split <;> split <;> omega
  unfold v;split <;> split <;> omega

theorem predicate (ad : a≤d) (bd : b≤d) (g : r.Good T a b) (c : r.Closed T a b)
    (e : i<d) : r.ok T a b i ↔ r.v a b i=r.x i := by
  have p := r.pos i e
  have f := r.unit i e
  by_cases q : r.g i=0
  · by_cases k : i<a
    · have h := g.low i k q
      simp [h,v,q,k];omega
    have t := c.1.resolve_left (by omega)
    have l : r.v a b a≤r.v a b i := by
      by_cases w : a=i
      · rw [w];exact Nat.le_refl _
      exact ordered ad bd c (by omega) e
    have y : r.ok T a b i := r.ok_rev T (by omega) l t.2
    simp [y,v,q,k]
  have one : r.g i=1 := by omega
  by_cases k : b≤i
  · have t := g.high i k e one
    simp [t,v,one,show ¬i<b by omega]
  have t := c.2.1.resolve_left (by omega)
  have l : r.v a b i≤r.v a b (b-1) := by
    by_cases w : i=b-1
    · rw [w];exact Nat.le_refl _
    exact ordered ad bd c (by omega) (by omega)
  have y : ¬r.ok T a b i := fun h => t.2 (r.ok_rev T (by omega) l h)
  simp [y,v,one,show i<b by omega];omega

structure Solution (r : Row d) (T : Tests) (w : Vec) : Prop where
  sorted : ∀ i j,i<j → j<d → w i≤w j
  shift : ∀ i,i<d → w i≤r.x i ∧ r.x i≤w i+1
  rule : ∀ i,i<d → (T.pass (r.g i) (ctx d w i) ↔ w i=r.x i)

theorem solve (r : Row d) (T : Tests) : ∃ w,r.Solution T w := by
  obtain ⟨a,b,ad,bd,g,c⟩ := finish r T
  refine ⟨r.v a b,fun _ _ => ordered ad bd c,?_,fun _ => predicate ad bd g c⟩
  intro i _
  unfold v;split <;> omega
end
end Gate.Row

namespace Gate
open Classical
noncomputable section
variable {p d i j a b : Nat} {r s : Row d} {T : Tests} {v w u : Vec}

def down (x : Vec) : Vec := fun i => x i-1
def Same (d : Nat) (x y : Vec) := ∀ i,i<d → x i=y i

theorem ctx_same (h : Same d v w) (e : i<d) : ctx d v i=ctx d w i := by
  funext k
  have a := ctx_mono (v:=v) (w:=w) (fun _ t => Nat.le_of_eq (h _ t)) e k
  have b := ctx_mono (v:=w) (w:=v) (fun _ t => Nat.le_of_eq (h _ t).symm) e k
  omega

def Tests.mid (T : Tests) (u : Vec) := T.pass 1 u ∧ ¬T.pass 0 u

def left (d : Nat) (x : Vec) := ctx d x 0
def right (d : Nat) (x : Vec) := ctx d (down x) (d-1)

structure Admit (T : Tests) (p : Nat) (r : Row d) : Prop where
  bound : ∀ i,i<d → r.x i≤p+1
  start : r.x 0=1 → T.mid (left d r.x) ∧ r.g 0=1
  stop : r.x (d-1)=p+1 → T.mid (right d r.x) ∧ r.g (d-1)=0

structure Target (T : Tests) (p d : Nat) (v : Vec) : Prop where
  sorted : ∀ i j,i<j → j<d → v i≤v j
  bound : ∀ i,i<d → 1≤v i ∧ v i≤p
  start : v 0=1 → ¬T.pass 0 (ctx d v 0)
  stop : v (d-1)=p → T.pass 1 (ctx d v (d-1))

def Inside (T : Tests) (p d : Nat) (x : Vec) :=
  ∃ u,T.mid u ∧ Below (right d x) u ∧ Below u (left d x) ∧
  ∃ w i,i<d ∧ (∀ j,j<d → 1≤w j ∧ w j≤p) ∧ ctx d w i=u

theorem Row.Solution.first (k : r.Solution T v) (e : i<d) : v 0≤v i := by
  by_cases a : i=0
  · rw [a];exact Nat.le_refl _
  exact k.sorted 0 i (by omega) e

theorem Row.Solution.last (k : r.Solution T v) (e : i<d) : v i≤v (d-1) := by
  by_cases a : i=d-1
  · rw [a];exact Nat.le_refl _
  exact k.sorted _ _ (by omega) (by omega)

theorem Row.Solution.front (k : r.Solution T v) (e : i<d) :
    Below (ctx d v i) (left d r.x) := by
  intro a
  have t := ctx_rev d (k.first e) a
  have q := ctx_mono (v:=v) (w:=r.x) (d:=d) (fun j f => (k.shift j f).1)
    (by omega : 0<d) a
  unfold left;omega

theorem Row.Solution.back (k : r.Solution T v) (e : i<d) :
    Below (right d r.x) (ctx d v i) := by
  intro a
  have t := ctx_rev d (k.last e) a
  have q := ctx_mono (v:=down r.x) (w:=v) (d:=d) (by
    intro j f;unfold down;have := k.shift j f;omega) (by omega : d-1<d) a
  unfold right;omega

theorem Row.Solution.target (h : 0<d) (k : r.Solution T v) (a : Admit T p r) :
    Target T p d v := by
  have z : d-1<d := by omega
  refine ⟨k.sorted,?_,?_,?_⟩
  · intro i e
    have b := k.first e
    have c := k.last e
    have f : 1≤v 0 := by
      have q := k.shift 0 h
      have t := r.pos 0 h
      by_cases t1 : r.x 0=1
      · obtain ⟨⟨good,_⟩,g⟩ := a.start t1
        have eq := (k.rule 0 h).mp (T.lower (by omega) (k.front h) good)
        omega
      omega
    have g : v (d-1)≤p := by
      have q := k.shift _ z
      have t := a.bound _ z
      by_cases t1 : r.x (d-1)=p+1
      · obtain ⟨⟨_,bad⟩,g⟩ := a.stop t1
        have eq : v (d-1)≠r.x (d-1) :=
          fun eg => bad (T.lower (by omega) (k.back z) ((k.rule _ z).mpr eg))
        omega
      omega
    omega
  · intro f bad
    have ag : Same d v r.x := fun i e =>
      (k.rule i e).mp (T.lower (Nat.zero_le _) (ctx_rev d (k.first e)) bad)
    have e := ag 0 h
    have q := (a.start (by omega)).1.2
    apply q
    unfold left;rw [←ctx_same ag h];exact bad
  · intro f
    apply Classical.byContradiction
    intro bad
    have ag : Same d v (down r.x) := by
      intro i e
      have t : v i≠r.x i := fun eq =>
        bad (T.lower (r.unit i e) (ctx_rev d (k.last e)) ((k.rule i e).mpr eq))
      have := k.shift _ e;unfold down;omega
    have t : v (d-1)≠r.x (d-1) := fun eq =>
      bad (T.lower (r.unit _ z) (fun _ => Nat.le_refl _) ((k.rule _ z).mpr eq))
    have := k.shift _ z
    have q := (a.stop (by omega)).1.1
    apply bad
    rw [ctx_same ag z];exact q
end
end Gate

namespace Gate
open Classical
noncomputable section
variable {p d i j a b : Nat} {r s : Row d} {T : Tests} {v w u : Vec}

def Row.z (r : Row d) : Vec := fun i => r.x i-1+r.g i

def Cross (r s : Row d) :=
  ∃ i,i<d ∧ ((r.x i<s.x i ∧ r.z i<s.z i) ∨ (s.x i<r.x i ∧ s.z i<r.z i))

theorem Row.Solution.localize (k : r.Solution T v) (t : Target T p d v)
    (e : i<d) (f : T.mid (ctx d v i)) : Inside T p d r.x :=
  ⟨_,f,k.back e,k.front e,v,i,e,t.bound,rfl⟩

theorem Row.Solution.middle (k : r.Solution T v) (e : i<d)
    (f : T.mid (ctx d v i)) : v i=r.z i := by
  have u := r.unit i e
  have b := r.pos i e
  have w := k.shift i e
  have t := k.rule i e
  unfold Row.z
  by_cases y : r.g i=0
  · rw [y] at t;have h : v i≠r.x i := fun q => f.2 (t.mpr q);omega
  have hi : r.g i=1 := by omega
  rw [hi] at t;have h := t.mp f.1;omega

theorem middle_of_diff (k : r.Solution T v) (l : s.Solution T w)
    (eq : Same d v w) (e : i<d) (ne : r.x i≠s.x i) : T.mid (ctx d v i) := by
  have u := ctx_same eq e
  have q := eq i e
  have x := k.shift i e
  have y := l.shift i e
  have z := k.rule i e
  have t := l.rule i e
  rw [←u] at t
  constructor
  · apply Classical.byContradiction;intro bad
    have h : v i≠r.x i := fun g =>
      bad (T.lower (r.unit i e) (fun _ => Nat.le_refl _) (z.mpr g))
    have j : w i≠s.x i := fun g =>
      bad (T.lower (s.unit i e) (fun _ => Nat.le_refl _) (t.mpr g))
    omega
  · intro low
    have h := z.mp (T.lower (Nat.zero_le _) (fun _ => Nat.le_refl _) low)
    have j := t.mp (T.lower (Nat.zero_le _) (fun _ => Nat.le_refl _) low)
    omega

theorem unique (k : r.Solution T v) (l : s.Solution T w)
    (v1 : Target T p d v) (w1 : Target T p d w)
    (eq : Same d v w)
    (pair : Inside T p d r.x → Inside T p d s.x → Cross r s) :
    Same d r.x s.x := by
  intro i e
  apply Classical.byContradiction;intro bad
  have f := middle_of_diff k l eq e bad
  have h := k.localize v1 e f
  rw [ctx_same eq e] at f
  obtain ⟨j,u,q⟩ := pair h (l.localize w1 e f)
  have h1 := middle_of_diff k l eq u (by omega)
  have r1 := k.middle u h1
  rw [ctx_same eq u] at h1
  have r2 := l.middle u h1
  have := eq _ u
  omega

/-- Compression into the shorter words except for two disjoint boundary sets.
Only labels in the selected region have to satisfy the compatibility hypothesis. -/
theorem compress {V : Type} (h : 0<d) (f : V → Row d)
    (room : ∀ u,Admit T p (f u))
    (pair : ∀ u v,u≠v → Inside T p d (f u).x → Inside T p d (f v).x → Cross (f u) (f v))
    (distinct : ∀ u v, Same d (f u).x (f v).x → u=v) :
    ∃ g : V → Vec,(∀ u,Target T p d (g u)) ∧ ∀ u v,Same d (g u) (g v) → u=v := by
  let g := fun u => Classical.choose ((f u).solve T)
  have sol : ∀ u, (f u).Solution T (g u) := fun u => Classical.choose_spec ((f u).solve T)
  have good := fun u => (sol u).target h (room u)
  refine ⟨g,good,?_⟩
  intro u v eq
  by_cases same : u=v
  · exact same
  exact distinct u v (unique (sol u) (sol v) (good u) (good v) eq (pair u v same))
end
end Gate

namespace Gate
open Classical
noncomputable section
variable {p d i j a b : Nat} {r s : Row d} {T : Tests} {v w u : Vec}

variable {V : Type} (B : Slots.Board V (p+1) d) (P : V → Prop)

def entry (u : V) : Row d where
  x := B.t u
  g := fun i => if B.On P u i then 1 else 0
  unit := by intro i _;split <;> omega
  pos := fun i e => (B.bounded u i e).1
  sorted := B.sorted u
  ties := by
    intro i j e t q
    split
    next a => rw [if_pos (show B.On P u j from .jump a e t q)];exact Nat.le_refl _
    next => omega

theorem ent_short (u : V) (i : Nat) (e : i<d) : (entry B P u).z i=B.short P u i := by
  have := B.bounded u i e
  simp only [Row.z,entry,Slots.Board.short];split <;> omega

theorem ent_cross {y w : V} (ne : y≠w) (a : P y) (b : P w) :
    Cross (entry B P y) (entry B P w) := by
  by_cases z : B.Close y w
  · obtain ⟨i,e,t⟩ := B.existsColor y w ne
    refine ⟨i,e,?_⟩
    rw [ent_short B P y i e,ent_short B P w i e]
    rcases t with t|t
    · exact .inl ⟨t.2,B.short_step b e t.1 z t.2⟩
    · exact .inr ⟨t.2,B.short_step a e t.1 (B.mirror z) t.2⟩
  · unfold Slots.Board.Close at z
    simp only [not_forall] at z
    obtain ⟨i,e,t⟩ := z
    refine ⟨i,e,?_⟩
    rw [ent_short B P y i e,ent_short B P w i e]
    have f := B.short_range (v:=y) (P:=P) e
    have g := B.short_range (v:=w) (P:=P) e
    simp only [entry];omega

/-- A board may contain arbitrary additional labels outside the selected region.
They do not participate in the path. -/
theorem no_path (h : 0<d) (T : Tests)
    (start : ∀ u,B.t u 0=1 → P u ∧ T.mid (left d (B.t u)))
    (stop : ∀ u,B.t u (d-1)=p+1 → P u ∧ T.mid (right d (B.t u)))
    (inside : ∀ u,Inside T p d (B.t u) → P u)
    (no : ¬B.Full P) :
    ∃ g : V → Vec,(∀ u,Target T p d (g u)) ∧ ∀ u v,Same d (g u) (g v) → u=v := by
  apply compress h (entry B P)
  · intro u
    refine ⟨fun i e => (B.bounded u i e).2,?_,?_⟩
    · intro e
      have a := start u e
      exact ⟨a.2,if_pos (show B.On P u 0 from .start a.1 h e)⟩
    · intro e
      have a := stop u e
      have q : ¬B.On P u (d-1) := fun k => no ⟨u,d-1,a.1,by omega,k,e⟩
      exact ⟨a.2,if_neg q⟩
  · exact fun u w ne a b => ent_cross B P ne (inside u a) (inside w b)
  · intro u w q;apply Classical.byContradiction;intro ne
    obtain ⟨i,e,t⟩ := B.existsColor u w ne
    have g : B.t u i=B.t w i := q i e
    rcases t with t|t <;> have := t.2 <;> omega

/-- The two excluded boundary families do not overlap. -/
theorem apart (h : 0<d) (T : Tests) (x : Vec)
    (sorted : ∀ i j,i<j → j<d → x i≤x j)
    (low : T.pass 0 (ctx d x 0)) : T.pass 1 (ctx d x (d-1)) := by
  have y : x 0≤x (d-1) := by
    by_cases e : d=1
    · subst d;exact Nat.le_refl _
    exact sorted _ _ (by omega) (by omega)
  exact T.lower (by omega) (ctx_rev d y) low
end
end Gate
#print axioms Gate.Row.solve
#print axioms Gate.compress
#print axioms Gate.no_path
#print axioms Gate.apart

namespace Gate
open Classical
noncomputable section
variable {p d i j a b : Nat} {r s : Row d} {T : Tests} {v w u : Vec}

def shiftAt (x : Vec) (i : Nat) : Vec := fun t => if t<i then x t-1 else x t
def Ribbon (T : Tests) (d : Nat) (x : Vec) := ∃ i,i<d ∧ T.mid (ctx d (shiftAt x i) i)
def Active (T : Tests) (d : Nat) (v : Vec) := ∃ i,i<d ∧ T.mid (ctx d v i)

theorem ctx_rest (le : ∀ t,t<d → t≠i → v t≤w t) (e : i<d) :
    Below (ctx d v i) (ctx d w i) := by
  let z := fun t => if t=i then w i else v t
  rw [ctx_change (v:=v) (w:=z) e (by intro t _ q;simp [z,q])]
  apply ctx_mono _ e
  intro t u;unfold z;split
  next a => rw [a];exact Nat.le_refl _
  next a => exact le t u a

theorem Row.Solution.focus (k : r.Solution T v) (f : Ribbon T d r.x) :
    Active T d v := by
  obtain ⟨i,e,m,n⟩ := f
  apply Classical.byContradiction
  intro bad
  by_cases q : T.pass 1 (ctx d v i)
  · have low : T.pass 0 (ctx d v i) := by
      apply Classical.byContradiction;intro b
      exact bad ⟨i,e,q,b⟩
    apply n
    refine T.lower (Nat.le_refl _) (ctx_rest ?_ e) low
    intro t z u
    by_cases a : t<i
    · simp only [shiftAt,if_pos a];have := k.shift t z;omega
    have r1 := k.sorted _ _ (by omega : i<t) z
    have s := (k.rule t z).mp (T.lower (Nat.zero_le _) (ctx_rev d r1) low)
    simp only [shiftAt,if_neg a];omega
  · apply q
    refine T.lower (Nat.le_refl _) (ctx_rest ?_ e) m
    intro t z u
    by_cases a : t<i
    · have r1 := k.sorted _ _ a e
      have neq : v t≠r.x t := fun h =>
        q (T.lower (r.unit t z) (ctx_rev d r1) ((k.rule t z).mpr h))
      simp only [shiftAt,if_pos a];have := k.shift t z;omega
    simp only [shiftAt,if_neg a];exact (k.shift t z).1

variable {V : Type} (B : Slots.Board V (p+1) d)

/-- Only the union of the canonical paths is required. -/
theorem ribbons (h : 0<d) (T : Tests)
    (start : ∀ u,B.t u 0=1 → T.mid (left d (B.t u)))
    (stop : ∀ u,B.t u (d-1)=p+1 → T.mid (right d (B.t u)))
    (route : ∀ u,Ribbon T d (B.t u))
    (no : ¬B.Full (fun _ => True)) :
    ∃ g : V → Vec,(∀ u,Target T p d (g u) ∧ Active T d (g u)) ∧
        ∀ u v,Same d (g u) (g v) → u=v := by
  let P : V → Prop := fun _ => True
  let f := entry B P
  have room : ∀ u, Admit T p (f u) := by
    intro u
    refine ⟨fun i e => (B.bounded u i e).2,?_,?_⟩
    · intro e;exact ⟨start u e,if_pos (show B.On P u 0 from .start trivial h e)⟩
    · intro e
      have q : ¬B.On P u (d-1) := fun k => no ⟨u,d-1,trivial,by omega,k,e⟩
      exact ⟨stop u e,if_neg q⟩
  let g := fun u => Classical.choose ((f u).solve T)
  have sol : ∀ u, (f u).Solution T (g u) := fun u => Classical.choose_spec ((f u).solve T)
  have good := fun u => (sol u).target h (room u)
  refine ⟨g,fun u => ⟨good u,(sol u).focus (route u)⟩,?_⟩
  intro u w eq
  apply Classical.byContradiction;intro ne
  have same := unique (sol u) (sol w) (good u) (good w) eq (fun _ _ => ent_cross B P ne trivial trivial)
  obtain ⟨i,e,t⟩ := B.existsColor u w ne
  have z : B.t u i=B.t w i := same _ e
  rcases t with t|t <;> have := t.2 <;> omega
end
end Gate
#print axioms Gate.Row.Solution.focus
#print axioms Gate.ribbons

namespace Gate
open Classical
noncomputable section
variable {p d i j a b : Nat} {r s : Row d} {T : Tests} {v w u : Vec}

def openAt (T : Tests) (d : Nat) (v : Vec) (i : Nat) := T.pass 1 (ctx d v i)
def unroll (T : Tests) (d : Nat) (v : Vec) : Vec :=
  fun i => if openAt T d v i then v i else v i+1

theorem open_more (h : v i≤v j) (e : openAt T d v i) : openAt T d v j :=
  T.lower (Nat.le_refl _) (ctx_rev d h) e

theorem restore (t : Target T p d v) (e : i<d) :
    T.pass 1 (ctx d (shiftAt (unroll T d v) i) i) ↔ openAt T d v i := by
  constructor
  · intro ok
    apply Classical.byContradiction
    intro bad
    apply bad
    refine T.lower (Nat.le_refl _) (ctx_rest ?_ e) ok
    intro j f z
    by_cases a : j<i
    · have b : ¬openAt T d v j := fun q => bad (open_more (t.sorted _ _ a e) q)
      simp [shiftAt,unroll,a,b]
    simp only [shiftAt,if_neg a,unroll];split <;> omega
  · intro ok
    refine T.lower (Nat.le_refl _) (ctx_rest ?_ e) ok
    intro j f z
    by_cases a : j<i
    · simp only [shiftAt,if_pos a,unroll];split <;> omega
    have b := open_more (t.sorted i j (by omega) f) ok
    simp [shiftAt,unroll,a,b]

theorem recover (t : Target T p d v) (q : Target T p d w)
    (eq : Same d (unroll T d v) (unroll T d w)) : Same d v w := by
  intro i e
  have same : Same d (shiftAt (unroll T d v) i) (shiftAt (unroll T d w) i) := by
    intro j f;unfold shiftAt;rw [eq j f]
  have a := restore t e
  rw [ctx_same same e,restore q e] at a
  have b := eq i e
  simp only [unroll] at b
  rw [a] at b;split at b <;> omega

theorem has_first (T : Tests) (d : Nat) (v : Vec) (x : Active T d v) :
    ∃ i,i<d ∧ T.mid (ctx d v i) ∧ ∀ j,j<i → ¬T.mid (ctx d v j) := by
  obtain ⟨i,e,w⟩ := x
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases f : ∀ j,j<i → ¬T.mid (ctx d v j)
    · exact ⟨i,e,w,f⟩
    simp only [not_forall,not_not] at f
    obtain ⟨j,t,f⟩ := f
    exact ih j t (by omega) f

structure InteriorOrStart (T : Tests) (p d : Nat) (x : Vec) : Prop where
  bound : ∀ i,i<d → 1≤x i ∧ x i≤p
  sorted : ∀ i j,i<j → j<d → x i≤x j
  start : x 0=1 → T.mid (left d x)
  ribbon : Ribbon T d x

theorem unroll_good (t : Target T p d v) (a : Active T d v) :
    InteriorOrStart T p d (unroll T d v) := by
  obtain ⟨i,e,m,f⟩ := has_first T d v a
  have front : ∀ j,j<i → ¬openAt T d v j := by
    intro j u q
    apply f j u;refine ⟨q,?_⟩
    intro b
    exact m.2 (T.lower (Nat.le_refl _) (ctx_rev d (t.sorted j i u e)) b)
  have tail : ∀ j,i≤j → j<d → openAt T d v j := by
    intro j y z
    by_cases r : i=j
    · subst j;exact m.1
    exact open_more (t.sorted i j (by omega) z) m.1
  have eq : Same d (shiftAt (unroll T d v) i) v := by
    intro j u
    by_cases y : j<i
    · simp [shiftAt,unroll,y,front _ y]
    simp [shiftAt,unroll,y,tail _ (by omega) u]
  constructor
  · intro j u
    have g := t.bound j u
    have h := t.bound i e
    unfold unroll;split
    next => exact g
    next w =>
      have lt : j<i := by apply Classical.byContradiction;intro l;exact w (tail j (by omega) u)
      have z := t.sorted j i lt e
      have y : v j≠v i := by
        intro b;apply w;exact open_more (Nat.le_of_eq b.symm) m.1
      omega
  · intro j k y u
    have z := t.sorted j k y u
    have g : v j=v k → openAt T d v k → openAt T d v j :=
      fun b => open_more (Nat.le_of_eq b.symm)
    by_cases b : v j=v k
    · have z1 := g b
      by_cases c : openAt T d v k
      · simp [unroll,c,z1 c,b]
      simp only [unroll,if_neg c];split <;> omega
    unfold unroll;split <;> split <;> omega
  · intro y
    have b : i=0 := by
      apply Classical.byContradiction;intro bad
      have g := t.bound 0 (by omega)
      simp only [unroll,if_neg (front 0 (by omega))] at y;omega
    subst i
    have z : Same d (unroll T d v) v := by simpa [Same,shiftAt] using eq
    unfold left;rw [ctx_same z e];exact m
  · exact ⟨i,e,by rw [ctx_same eq e];exact m⟩

/-- Inject the occupied labels on the selected ribbons into their nonterminal labels. -/
theorem strip {V : Type} (B : Slots.Board V (p+1) d) (h : 0<d) (T : Tests)
    (start : ∀ u,B.t u 0=1 → T.mid (left d (B.t u)))
    (stop : ∀ u,B.t u (d-1)=p+1 → T.mid (right d (B.t u)))
    (route : ∀ u,Ribbon T d (B.t u))
    (no : ¬B.Full (fun _ => True)) :
    ∃ f : V → Vec,(∀ u,InteriorOrStart T p d (f u)) ∧
        ∀ u v,Same d (f u) (f v) → u=v := by
  obtain ⟨g,t,q⟩ := ribbons B h T start stop route no
  exact ⟨fun u => unroll T d (g u), fun u => unroll_good (t u).1 (t u).2,
    fun u v e => q _ _ (recover (t u).1 (t v).1 e)⟩
end
end Gate
#print axioms Gate.strip
