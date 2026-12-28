import ChordCover
/-!
# Simultaneous compression of several levels in ordered cup and cap labels

Lean 4.24.0. Compile LinearBound and ChordCover first.
All walk lengths count edges. The main theorem is multi_shift.
The statement uses ordered signs satisfying Four. Geometric interpretation,
the lower construction and asymptotic notation are outside this file.
-/

/- Basic counts and coordinates -/
namespace PrefixETV.Terminal.Turn.Chord.Many
noncomputable section
open Classical
variable {z : Sign} {N m q d i j a b c e r s n h l k u v x y p w g : Nat}
variable {X Y T : Row}

def Index (d i : Nat) := 1≤i ∧ i≤d
def Band (q s x : Nat) := 1≤x ∧ x≤s ∧ s≤x+q
def Fits (q d : Nat) (T X : Row) := ∀ i : Nat, Index d i → Band q (T i) (X i)
def tallyN (d : Nat) (X : Row) := sumN d (fun i => X (i+1))
def setAt (X : Row) (i a : Nat) : Row := fun j=>if j=i then a else X j
def swap (X : Row) (i : Nat) := setAt (setAt X i (X (i+1))) (i+1) (X i)
def drop (i : Nat) (X : Row) : Row := fun j=>if j<i then X j else X (j+1)

theorem total_le {f g : Row} (le : ∀ i, Index d i → f i≤g i) :
    tallyN d f≤tallyN d g := sumLe (fun i l => le _ ⟨by omega,by omega⟩)

theorem total_eq {f g : Row} (eq : ∀ i, Index d i → f i=g i) :
    tallyN d f=tallyN d g := Nat.le_antisymm
  (total_le fun i j => Nat.le_of_eq (eq i j)) (total_le fun i j => Nat.le_of_eq (eq i j).symm)

theorem total_max {f : Row} (le : ∀ i, Index d i → f i≤n) :
    tallyN d f≤d*n := Nat.le_trans (total_le (g:=fun _=>n) le) (Nat.le_of_eq (sumConst d n))

theorem total_strict {f g : Row} (le : ∀ i, Index d i → f i≤g i)
    (hi : Index d i) (h : f i < g i) :
    tallyN d f<tallyN d g := by
  unfold Index at hi
  exact strictSum (fun i l => le _ ⟨by omega,by omega⟩)
    ⟨i-1,by omega,by rw [show i-1+1=i by omega];exact h⟩

theorem total_add (d : Nat) (f g : Row) :
    tallyN d (fun i=>f i+g i)=tallyN d f+tallyN d g :=
  sumAdd d (fun i=>f (i+1)) (fun i=>g (i+1))

theorem selfat (X : Row) (i a : Nat) : setAt X i a i=a := if_pos rfl
theorem away (X : Row) (a : Nat) (ne : j≠i) : setAt X i a j=X j := if_neg ne
theorem replaced (F : Nat → Nat → Nat) (X : Row) (a : Nat) (r : Index d i) :
    tallyN d (fun j=>F j (setAt X i a j)) + F i (X i) =
    tallyN d (fun j=>F j (X j)) + F i a := by
  have h (v : Nat) : tallyN d (fun j => if j=i then v else 0)=v := by
    unfold Index at r
    refine Eq.trans ?_ (oneSum d (i-1) v (by omega))
    apply congrArg (sumN d)
    funext u
    by_cases w : u=i-1
    · simp [w,show i-1+1=i by omega]
    simp [w,show u+1≠i by omega]
  rw [←h (F i (X i)),←h (F i a),←total_add,←total_add]
  apply total_eq;intro j _
  by_cases w : j=i
  · subst j;rw [selfat,if_pos rfl,if_pos rfl];omega
  rw [away _ _ w,if_neg w,if_neg w]

theorem drop_total (h : Index d i) (X : Row) :
    tallyN (d-1) (drop i X)+X i=tallyN d X := by
  unfold Index at h
  induction d with
  | zero => omega
  | succ d ih =>
    rw [Nat.add_sub_cancel]
    by_cases b : i=d+1
    · have e : tallyN d (drop i X) = tallyN d X := by
        apply total_eq;intro j hj;unfold Index at hj
        exact if_pos (by omega)
      rw [e,b];rfl
    have g := ih (by omega)
    have : tallyN d (drop i X)=tallyN (d-1) (drop i X)+X (d+1) := by
      suffices tallyN d (drop i X)=tallyN (d-1) (drop i X)+drop i X d by
        rwa [show drop i X d=X (d+1) from if_neg (by omega)] at this
      have e : tallyN (d-1+1) (drop i X)=tallyN (d-1) (drop i X)+drop i X (d-1+1) := rfl
      rwa [show d-1+1=d by omega] at e
    rw [this]
    change _=tallyN d X+X (d+1)
    omega

end
end PrefixETV.Terminal.Turn.Chord.Many

/- Games and the monotone part -/
namespace PrefixETV.Terminal.Turn.Chord.Many
noncomputable section
open Classical
variable {z : Sign} {N m q d i j a b c e r s n h l k u v x y p w g : Nat}
variable {X Y T : Row}

theorem fit_set (f : Fits q d T X) (pa : Band q (T i) a) : Fits q d T (setAt X i a) := by
  intro j h
  by_cases s : j=i
  · subst j;rwa [selfat]
  rw [away _ _ s]
  exact f j h

def loadAt (d : Nat) (ψ X : Row) (i : Nat) := tallyN (d-1) (fun j=>ψ (drop i X j))
def mass (d : Nat) (ψ X : Row) := tallyN d (fun j=>ψ (X j))

theorem load_mass (ψ X : Row) (h : Index d i) :
    loadAt d ψ X i+ψ (X i)=mass d ψ X := by
  have e : (fun j => ψ (drop i X j))=drop i (fun j=>ψ (X j)) := by
    funext j;unfold drop;split <;> rfl
  unfold loadAt;rw [e];exact drop_total h (fun j=>ψ (X j))

def SpecialUp (d : Nat) (S : Nat → Prop) (i : Nat) (X Y : Row) :=
  ∀ j, Index d j → j≠i → S j → X j≤Y j

structure Game (m d q : Nat) where
  t : Row
  ok : Good d m t
  ψ : Row
  bounded : ∀ a, 1≤a → a≤m → ψ a≤m
  lips : ∀ a b, 1≤a → a≤b → b≤m → ψ a≤ψ b ∧ ψ b≤ψ a+(b-a)
  S : Nat → Prop
  F : Nat → Row → Nat
  near : ∀ ⦃i X⦄, Index d i → Fits q d t X → Band q (t i) (F i X)
  free : ∀ ⦃i X Y⦄, Index d i → Fits q d t X → Fits q d t Y →
    SpecialUp d S i X Y → S i → F i X≤F i Y
  paid : ∀ ⦃i X Y⦄, Index d i → Fits q d t X → Fits q d t Y →
    SpecialUp d S i X Y → ¬S i → F i X≤F i Y+(loadAt d ψ Y i-loadAt d ψ X i)
  tilt : ∀ ⦃i X⦄, 1≤i → i<d → Fits q d t X → Fits q d t (swap X i) →
    F i X≤F (i+1) (swap X i)

theorem maximum {α : Type} (P : α → Prop) (f : α → Nat) (h : ∃ x, P x)
    (b : Nat) (bd : ∀ x, P x → f x≤b) :
    ∃ x, P x ∧ ∀ y, P y → f y ≤ f x := by
  let R := fun n => ∃ x, P x ∧ f x=n
  have le (x : α) (v : P x) : f x≤mx R b := le_mx (bd x v) ⟨x,v,rfl⟩
  by_cases pos : 0<mx R b
  · obtain ⟨x,a,c⟩ := mx_get pos
    exact ⟨x,a,fun y g => c.symm ▸ le y g⟩
  obtain ⟨x,u⟩ := h
  exact ⟨x,u,fun y hy => by have := le y hy;omega⟩

namespace Game
variable (G : Game m d q)

def weak (X : Row) := Fits q d G.t X ∧ ∀ i, Index d i → G.S i → X i≤G.F i X
def hold (X : Row) := Fits q d G.t X ∧ ∀ i, Index d i → G.S i → X i=G.F i X

theorem inside (hi : Index d i) (ok : Fits q d G.t X) : 1≤X i ∧ X i≤m := by
  have t := G.ok.1 i hi.1 hi.2
  have w := ok i hi
  unfold Band at w;omega

theorem special : ∃ X, G.hold X := by
  let A := fun i => max 1 (G.t i-q)
  have valid : Fits q d G.t A := by
    intro i hi
    have := G.ok.1 i hi.1 hi.2
    unfold A Band;omega
  have h : G.weak A := by
    refine ⟨valid,?_⟩
    intro i hi _
    have b := G.near hi valid
    unfold Band at b
    change max 1 (G.t i-q)≤G.F i A;omega
  obtain ⟨X,⟨f,e⟩,best⟩ := maximum G.weak (tallyN d) ⟨A,h⟩ (d*m)
    (fun _ ok => total_max fun _ u => (G.inside u ok.1).2)
  refine ⟨X,f,?_⟩
  intro i hi si
  have w := e i hi si
  apply Nat.le_antisymm w;apply Nat.le_of_not_gt
  intro lt
  let Y := setAt X i (G.F i X)
  have g : Fits q d G.t Y := fit_set f (G.near hi f)
  have up : ∀ j, Index d j → X j≤Y j := by
    intro j _
    unfold Y setAt;split
    · subst j;omega
    omega
  have v : G.weak Y := by
    refine ⟨g,?_⟩
    intro j hj sj
    have z := G.free hj f g (fun l hl _ _ => up l hl) sj
    by_cases b : j=i
    · subst j;unfold Y;rw [selfat];exact z
    unfold Y;rw [away _ _ b];exact Nat.le_trans (e _ hj sj) z
  have a := best Y v
  have u := total_strict up hi (by unfold Y;rw [selfat];exact lt)
  omega

end Game

end
end PrefixETV.Terminal.Turn.Chord.Many

/- Integer potentials -/
namespace PrefixETV.Terminal.Turn.Chord.Many
noncomputable section
open Classical
variable {z : Sign} {N m q d i j a b c e r s n h l k u v x y p w g : Nat}
variable {X Y T : Row}

def pos (θ : Row) (y : Nat) := tallyN y (fun a=>2*θ a)+y*y
def neg (s : Nat) := s*s+s

theorem inc_price (θ : Row) (s y : Nat) :
    pos θ (y+1)+neg (s+y)+(2*s+1)=pos θ y+neg (s+(y+1))+2*θ (y+1) := by
  have e (f : Row) : tallyN (y+1) f=tallyN y f+f (y+1) := rfl
  unfold pos neg
  rw [e,show s+(y+1)=s+y+1 by omega]
  simp only [Nat.mul_succ,Nat.succ_mul]
  omega

theorem up_price (θ : Row) (s : Nat) (lt : a<b)
    (e : ∀ y, a<y → y≤b → s<θ y) :
    pos θ a+neg (s+b)<pos θ b+neg (s+a) := by
  induction b with
  | zero => omega
  | succ b ih =>
    have h := inc_price θ s b
    have f := e (b+1) lt (Nat.le_refl _)
    by_cases p : a=b
    · subst a;omega
    have u := ih (by omega) (fun y r t=>e y r (by omega))
    omega

theorem down_price (θ : Row) (s : Nat) (lt : a<b)
    (e : ∀ y, a<y → y≤b → θ y≤s) :
    pos θ b+neg (s+a)<pos θ a+neg (s+b) := by
  induction b with
  | zero => omega
  | succ b ih =>
    have h := inc_price θ s b
    have f := e (b+1) lt (Nat.le_refl _)
    by_cases p : a=b
    · subst a;omega
    have u := ih (by omega) (fun y r t=>e y r (by omega))
    omega

theorem optimum {α : Type} (P : α → Prop) (A B : α → Nat) (ex : ∃ x, P x)
    (a b : Nat) (hi : ∀ x, P x → A x≤a ∧ B x≤b) :
    ∃ x, P x ∧ ∀ y, P y → A y+B x≤A x+B y := by
  obtain ⟨x,u,v⟩ := maximum P (fun x=>A x+(b-B x)) ex (a+b)
    (by intro x h;have := hi x h;dsimp only;omega)
  refine ⟨x,u,?_⟩
  intro y h
  have w := v y h
  have := hi x u
  have := hi y h
  omega

namespace Game
variable (G : Game m d q)

def Zone (T X : Row) := Fits q d G.t X ∧ ∀ j, Index d j → G.S j → X j=T j
def Test (T : Row) (i a n : Nat) :=
  ∃ X, G.Zone T X ∧ n=loadAt d G.ψ X i+1 ∧ a≤G.ψ (G.F i X)
def price (T : Row) (i a : Nat) := mx (G.Test T i a) (d*m+1)
def gain (T X : Row) := tallyN d (fun i=>pos (G.price T i) (G.ψ (X i)))

theorem mass_bd (f : Fits q d G.t X) : mass d G.ψ X ≤ d*m := by
  apply total_max
  intro i hi
  exact G.bounded _ (G.inside hi f).1 (G.inside hi f).2

theorem choice (ok : G.Zone T X) (hi : Index d i) (si : ¬G.S i) :
    loadAt d G.ψ X i<G.price T i a ↔ a≤G.ψ (G.F i X) := by
  constructor
  · intro h
    obtain ⟨Y,y,eq,hit⟩ := mx_get (show 0<G.price T i a by omega)
    change G.price T i a=loadAt d G.ψ Y i+1 at eq
    have le : loadAt d G.ψ X i ≤ loadAt d G.ψ Y i := by omega
    have lock : SpecialUp d G.S i Y X :=
      fun j hj _ u=>Nat.le_of_eq ((y.2 j hj u).trans (ok.2 j hj u).symm)
    have b := G.paid hi y.1 ok.1 lock si
    have f := G.near hi y.1
    have g := G.near hi ok.1
    have := G.ok.1 i hi.1 hi.2
    unfold Band at f g
    exact Nat.le_trans hit (G.lips _ _ f.1 (by omega) (by omega : G.F i X≤m)).1
  · intro h
    have m1 := G.mass_bd ok.1
    have m2 := load_mass G.ψ X hi
    exact le_mx (by omega) ⟨X,ok,rfl,h⟩

theorem gain_bd (T : Row) (f : Fits q d G.t X) :
    G.gain T X ≤ d*(m*(2*(d*m+1))+m*m) := by
  apply total_max;intro i hi
  have l := G.bounded _ (G.inside hi f).1 (G.inside hi f).2
  apply Nat.add_le_add _ (Nat.mul_le_mul l l)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ l)
  apply total_max
  intro j _
  exact Nat.mul_le_mul_left 2 (mx_le _ _)

end Game

end
end PrefixETV.Terminal.Turn.Chord.Many

/- Solving the ordinary equations -/
namespace PrefixETV.Terminal.Turn.Chord.Many
noncomputable section
open Classical
variable {z : Sign} {N m q d i j a b c e r s n h l k u v x y p w g : Nat}
variable {X Y T : Row}

namespace Game
variable (G : Game m d q)

theorem payoff (h : G.Zone T X) (hi : Index d i) (si : ¬G.S i)
    (win : ∀ Y, G.Zone T Y → G.gain T Y+neg (mass d G.ψ X)≤G.gain T X+neg (mass d G.ψ Y)) :
    G.ψ (X i)=G.ψ (G.F i X) := by
  let Y := setAt X i (G.F i X)
  have y : G.Zone T Y := by
    refine ⟨fit_set h.1 (G.near hi h.1),?_⟩
    intro j hj sj
    have ne : j≠i := by intro e;subst j;exact si sj
    unfold Y;rw [away _ _ ne];exact h.2 j hj sj
  have best := win Y y
  have a := replaced (fun j x=>pos (G.price T j) (G.ψ x)) X (G.F i X) hi
  change G.gain T Y + pos (G.price T i) (G.ψ (X i))=
    G.gain T X + pos (G.price T i) (G.ψ (G.F i X)) at a
  have b := replaced (fun _ x=>G.ψ x) X (G.F i X) hi
  change mass d G.ψ Y + G.ψ (X i) = mass d G.ψ X + G.ψ (G.F i X) at b
  have c := load_mass G.ψ X hi
  have e : loadAt d G.ψ X i+G.ψ (G.F i X)=mass d G.ψ Y := by omega
  rw [←c,←e] at best
  rcases Nat.lt_trichotomy (G.ψ (X i)) (G.ψ (G.F i X)) with t|t|t
  · have z := up_price (G.price T i) (loadAt d G.ψ X i) t
      (fun _ _ v => (G.choice h hi si).mpr v)
    omega
  · exact t
  · have z := down_price (G.price T i) (loadAt d G.ψ X i) t
      (fun _ u _ => Nat.le_of_not_gt fun e => Nat.not_le_of_gt u ((G.choice h hi si).mp e))
    omega

def Sol (X : Row) := Fits q d G.t X ∧ ∀ i, Index d i → G.F i X = X i

theorem pure : ∃ X, G.Sol X := by
  obtain ⟨T,t,fix⟩ := G.special
  obtain ⟨X,h,win⟩ := optimum (G.Zone T) (G.gain T) (fun X=>neg (mass d G.ψ X))
    ⟨T,t,fun _ _ _=>rfl⟩ (d*(m*(2*(d*m+1))+m*m)) (neg (d*m)) (by
      intro X f
      have a := G.mass_bd f.1
      exact ⟨G.gain_bd T f.1,Nat.add_le_add (Nat.mul_le_mul a a) a⟩)
  let Y := fun i=>G.F i X
  have y : Fits q d G.t Y := fun _ hi=>G.near hi h.1
  have fixed (i : Nat) (hi : Index d i) (s : G.S i) : X i=Y i := by
    have a := G.free hi t h.1 (fun j hj _ sj=>Nat.le_of_eq (h.2 j hj sj).symm) s
    have b := G.free hi h.1 t (fun j hj _ sj=>Nat.le_of_eq (h.2 j hj sj)) s
    rw [h.2 i hi s,fix i hi s]
    exact Nat.le_antisymm a b
  have psi (i : Nat) (hi : Index d i) : G.ψ (X i)=G.ψ (Y i) := by
    by_cases s : G.S i
    · rw [fixed i hi s]
    exact G.payoff h hi s win
  have w : mass d G.ψ X=mass d G.ψ Y := total_eq psi
  refine ⟨Y,y,?_⟩
  intro i hi
  have xy : SpecialUp d G.S i X Y := fun j hj _ sj=>Nat.le_of_eq (fixed j hj sj)
  have yx : SpecialUp d G.S i Y X := fun j hj _ sj=>Nat.le_of_eq (fixed j hj sj).symm
  by_cases s : G.S i
  · exact Nat.le_antisymm (G.free hi y h.1 yx s) (G.free hi h.1 y xy s)
  have a := G.paid hi h.1 y xy s
  have b := G.paid hi y h.1 yx s
  have := load_mass G.ψ X hi
  have := load_mass G.ψ Y hi
  have := psi i hi
  change G.F i Y=G.F i X
  omega

end Game

end
end PrefixETV.Terminal.Turn.Chord.Many

/- Adjacent exchanges -/
namespace PrefixETV.Terminal.Turn.Chord.Many
noncomputable section
open Classical
variable {z : Sign} {N m q d i j a b c e r s n h l k u v x y p w g : Nat}
variable {X Y T : Row}

theorem sw1 (X : Row) (i : Nat) : swap X i i=X (i+1) :=
  (away _ _ (by omega : i≠i+1)).trans (selfat _ _ _)
theorem sw2 (X : Row) (i : Nat) : swap X i (i+1)=X i := selfat _ _ _
theorem sw3 (X : Row) (a : j≠i) (b : j≠i+1) : swap X i j=X j :=
  (away _ _ b).trans (away _ _ a)
theorem swsw (X : Row) (i : Nat) : swap (swap X i) i=X := by
  funext j
  by_cases a : j=i
  · subst j;rw [sw1,sw2]
  by_cases b : j=i+1
  · subst j;rw [sw2,sw1]
  rw [sw3 _ a b,sw3 _ a b]

theorem moving (F : Nat → Nat → Nat) (X : Row) (lo : 1≤i) (hi : i<d) :
    tallyN d (fun j=>F j (swap X i j)) + F i (X i) + F (i+1) (X (i+1)) =
    tallyN d (fun j=>F j (X j)) + F i (X (i+1)) + F (i+1) (X i) := by
  have a := replaced F X (X (i+1)) (show Index d i from ⟨lo,by omega⟩)
  have b := replaced F (setAt X i (X (i+1))) (X i) (show Index d (i+1) from ⟨by omega,hi⟩)
  rw [away _ _ (by omega : i+1≠i)] at b
  unfold swap
  omega

theorem sw_mass (ψ X : Row) (lo : 1≤i) (hi : i<d) :
    mass d ψ (swap X i)=mass d ψ X := by
  have h := moving (fun _ v=>ψ v) X lo hi
  change mass d ψ (swap X i)+ψ (X i)+ψ (X (i+1))=mass d ψ X+ψ (X (i+1))+ψ (X i) at h
  omega

theorem sw_special {S : Nat → Prop} (d j : Nat) (a : i≠j → ¬S i ∨ X i≤X (i+1))
    (b : i+1≠j → ¬S (i+1) ∨ X (i+1)≤X i) :
    SpecialUp d S j X (swap X i) := by
  intro h _ ne u
  by_cases c : h=i
  · subst h;rw [sw1];exact (a ne).resolve_left (fun y=>y u)
  by_cases f : h=i+1
  · subst h;rw [sw2];exact (b ne).resolve_left (fun y=>y u)
  rw [sw3 _ c f];omega

theorem retreat {S : Nat → Prop} (d j : Nat) (a : ¬S i) (b : ¬S (i+1)) :
    SpecialUp d S j (swap X i) X := by
  intro h _ _ u
  rw [sw3 _ (by intro e;subst h;contradiction) (by intro e;subst h;contradiction)];omega

namespace Game
variable (G : Game m d q)

theorem swap_ok (f : Fits q d G.t X) (lo : 1≤i) (hi : i<d) (lt : X (i+1)<X i) :
    Fits q d G.t (swap X i) := by
  have t := G.ok.2 i (i+1) lo (by omega) hi
  have a := f i ⟨lo,by omega⟩
  have b := f (i+1) ⟨by omega,hi⟩
  unfold Band at a b
  intro j hj
  by_cases c : j=i
  · subst j;rw [sw1];unfold Band;omega
  by_cases e : j=i+1
  · subst j;rw [sw2];unfold Band;omega
  rw [sw3 _ c e];exact f _ hj

end Game

end
end PrefixETV.Terminal.Turn.Chord.Many

/- Sorting solutions -/
namespace PrefixETV.Terminal.Turn.Chord.Many
noncomputable section
open Classical
variable {z : Sign} {N m q d i j a b c e r s n h l k u v x y p w g : Nat}
variable {X Y T : Row}

namespace Game
variable (G : Game m d q)

theorem slide (f : G.Sol X) (lo : 1≤i) (hi : i<d) (lt : X (i+1)<X i) :
    G.Sol (swap X i) := by
  have a : Index d i := ⟨lo,by omega⟩
  have b : Index d (i+1) := ⟨by omega,hi⟩
  have g := G.swap_ok f.1 lo hi lt
  have e := f.2 i a
  have j := f.2 (i+1) b
  have h := G.tilt lo hi f.1 g
  have k := G.tilt lo hi g (by rw [swsw];exact f.1)
  rw [swsw] at k
  have eq := sw_mass G.ψ X lo hi
  have ai := load_mass G.ψ X a
  have bi := load_mass G.ψ X b
  have au := load_mass G.ψ (swap X i) a
  have bu := load_mass G.ψ (swap X i) b
  rw [sw1] at au
  rw [sw2] at bu
  have inc := G.lips _ _ (G.inside b f.1).1 (Nat.le_of_lt lt) (G.inside a f.1).2
  have ny : ¬G.S (i+1) := by
    intro sy
    have w : SpecialUp d G.S (i+1) (swap X i) X := by
      intro v _ u _
      by_cases s : v=i
      · subst v;rw [sw1];omega
      rw [sw3 _ s u];omega
    have := G.free b g f.1 w sy
    omega
  have nx : ¬G.S i := by
    intro sx
    have up : SpecialUp d G.S i X (swap X i) :=
      sw_special _ _ (fun _=>Or.inr (by omega)) (fun _=>Or.inl ny)
    have := G.free a f.1 g up sx
    omega
  have xy (j : Nat) : SpecialUp d G.S j X (swap X i) :=
    sw_special _ _ (fun _=>Or.inl nx) (fun _=>Or.inl ny)
  have yx (j : Nat) : SpecialUp d G.S j (swap X i) X := retreat _ _ nx ny
  have u := G.paid a f.1 g (xy i) nx
  have v := G.paid b g f.1 (yx (i+1)) ny
  refine ⟨g,?_⟩
  intro r hr
  by_cases w : r=i
  · subst r;rw [sw1];omega
  by_cases t : r=i+1
  · subst r;rw [sw2];omega
  rw [sw3 _ w t,←f.2 r hr]
  by_cases sp : G.S r
  · exact Nat.le_antisymm (G.free hr g f.1 (yx _) sp) (G.free hr f.1 g (xy _) sp)
  have := G.paid hr f.1 g (xy _) sp
  have := G.paid hr g f.1 (yx _) sp
  have l := load_mass G.ψ (swap X i) hr
  rw [sw3 _ w t] at l
  have := load_mass G.ψ X hr
  omega

theorem sorted : ∃ X, G.Sol X ∧ Good d m X := by
  let value := fun X : Row => tallyN d (fun j=>j*X j)
  obtain ⟨X,f,g⟩ := maximum G.Sol value G.pure (d*(d*m)) (by
    intro x ok
    exact total_max (fun _ u=>Nat.mul_le_mul u.2 (G.inside u ok.1).2))
  have step (i : Nat) (lo : 1≤i) (hi : i<d) : X i≤X (i+1) := by
    apply Nat.le_of_not_gt
    intro h
    have a := g _ (G.slide f lo hi h)
    have b := moving (fun i x=>i*x) X lo hi
    change value (swap X i) + i*X i+(i+1)*X (i+1)=
      value X+i*X (i+1)+(i+1)*X i at b
    rw [Nat.succ_mul,Nat.succ_mul] at b
    omega
  refine ⟨X,f,(fun _ h u=>G.inside ⟨h,u⟩ f.1),?_⟩
  intro i j lo ij jd
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : i=j+1
    · subst i;omega
    exact Nat.le_trans (ih (by omega) (by omega)) (step j (by omega) jd)

end Game

end
end PrefixETV.Terminal.Turn.Chord.Many

/- Counting visits -/
namespace PrefixETV.Terminal.Turn.Chord.Many
noncomputable section
open Classical
variable {z : Sign} {N m q d i j a b c e r s n h l k u v x y p w g : Nat}
variable {X Y T : Row}
variable {H B : Nat} {P : Board z N m d} {W : Nat → Prop}

def visits (W : Nat → Prop) (n : Nat) := tallyN n (fun i=>bit (W i))
theorem next_visit (W : Nat → Prop) (n : Nat) :
    visits W (n+1)=visits W n+bit (W (n+1)) := rfl

theorem between_visits (W : Nat → Prop) (e : x≤y) :
    visits W x≤visits W y ∧ visits W y≤visits W x+(y-x) := by
  induction y with
  | zero => rw [show x=0 by omega];omega
  | succ y ih =>
    by_cases a : x=y+1
    · rw [a];omega
    rw [next_visit];have := ih (by omega)
    unfold bit;split <;> omega

theorem inside_visits (W : Nat → Prop) (e : x≤y)
    (all : ∀ j, x<j → j≤y → W j) : visits W y=visits W x+(y-x) := by
  induction y with
  | zero => rw [show x=0 by omega];omega
  | succ y ih =>
    by_cases a : x=y+1
    · rw [a];omega
    rw [next_visit,ih (by omega) (fun _ h f=>all _ h (by omega)),bit,if_pos (all _ (by omega) (by omega))]
    omega

theorem visit_max (W : Nat → Prop) (n : Nat) : visits W n≤n := by
  have := between_visits W (x:=0) (y:=n) (by omega)
  have e : visits W 0=0 := rfl
  omega

theorem in_window (W : Nat → Prop) (w : ∀ j, W j → l<j ∧ j≤l+h) :
    visits W n≤h := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    by_cases p : W (n+1)
    · have b := w _ p
      have a : visits W l=0 := by
        have e : visits W l≤l*0 := by
          apply total_max
          intro i hi
          have ne : ¬W i := fun v=>Nat.not_lt_of_ge hi.2 (w _ v).1
          rw [bit,if_neg ne];omega
        omega
      have := between_visits W (x:=l) (y:=n+1) (by omega)
      omega
    rw [next_visit,bit,if_neg p];omega

theorem comm_total (n d : Nat) (f : Nat → Row) :
    tallyN n (fun j=>tallyN d (f j))=tallyN d (fun i=>tallyN n (fun j=>f j i)) := by
  induction n with
  | zero =>
    change 0=tallyN d (fun _=>0)
    exact (show tallyN d (fun _=>0)=0 by simpa using sumConst d 0).symm
  | succ n ih =>
    change tallyN n (fun j=>tallyN d (f j)) + tallyN d (f (n+1))=
      tallyN d (fun i=>tallyN n (fun j=>f j i)+f (n+1) i)
    rw [ih,total_add]

theorem tally_one {X : Row} (hi : Index d i) (v : 1≤X i) : 1≤tallyN d X := by
  apply Nat.le_trans (Nat.le_of_eq (oneSum d (i-1) 1 (by unfold Index at hi;omega)).symm)
  apply sumLe
  intro j _
  split
  next a => rw [show j+1=i by unfold Index at hi;omega];exact v
  next => omega

theorem visits_boxes (A : Nat → Nat → Prop) (L : Row)
    (w : ∀ j i, Index B i → A i j → L i<j ∧ j≤L i+h) :
    visits (fun j=>∃ i, Index B i ∧ A i j) n≤B*h := by
  have e : visits (fun j=>∃ i, Index B i ∧ A i j) n ≤
      tallyN n (fun j=>tallyN B (fun i=>bit (A i j))) := by
    apply total_le
    intro j _
    rw [bit]
    split
    next p =>
      obtain ⟨i,u,v⟩ := p
      exact tally_one u (by rw [bit,if_pos v];omega)
    next => omega
  apply Nat.le_trans e
  rw [comm_total]
  apply total_max
  intro i hi;exact in_window (l:=L i) (fun j=> A i j) (fun j=>w j i hi)

end
end PrefixETV.Terminal.Turn.Chord.Many

/- The flattened function -/
namespace PrefixETV.Terminal.Turn.Chord.Many
noncomputable section
open Classical
variable {z : Sign} {N m q d i j a b c e r s n h l k u v x y p w g : Nat}
variable {X Y T : Row}
variable {H B : Nat} {P : Board z N m d} {W : Nat → Prop}

def cuts (m H : Nat) := (m-1)/H
def sector (H x : Nat) := (x-1)/H
def Jump (m q H s : Nat) := ∃ i, Index (cuts m H) i ∧ i*H<s ∧ s≤i*H+q
def Flat (m q H s : Nat) := ∃ i, Index (cuts m H) i ∧ 1≤s ∧ i*H+1<s+q ∧ s≤i*H+q
def ψ (m q H s : Nat) := s-visits (Flat m q H) s

theorem count_jump (m q H x : Nat) :
    visits (Jump m q H) x≤cuts m H*q := by
  exact visits_boxes (fun i s=>i*H<s ∧ s≤i*H+q) (fun i=>i*H) (fun _ _ _ p=>p)

theorem count_flat (m q H x : Nat) :
    visits (Flat m q H) x≤cuts m H*(2*q-1) := by
  apply visits_boxes (fun i s=>1≤s ∧ i*H+1<s+q ∧ s≤i*H+q) (fun i=>i*H+1-q)
  intro j i _ v
  dsimp only;omega

theorem shift (m q H x : Nat) :
    ψ m q H x≤x ∧ x≤ψ m q H x+cuts m H*(2*q-1) := by
  unfold ψ;have := count_flat m q H x;omega

theorem psi_lip (m q H : Nat) (e : x≤y) :
    ψ m q H x≤ψ m q H y ∧ ψ m q H y≤ψ m q H x+(y-x) := by
  unfold ψ
  have := between_visits (Flat m q H) e
  omega

theorem sector_inc (H : Nat) (e : x≤y) : sector H x≤sector H y :=
  Nat.div_le_div_right (by omega)

theorem sector_near (p : 0<H) (f : 1≤x) (g : 1≤y) (le : sector H x≤sector H y) :
    x≤y+(H-1) := by
  have a := Nat.div_add_mod (x-1) H
  have b := Nat.div_add_mod (y-1) H
  have c := Nat.mod_lt (x-1) p
  unfold sector at le
  have := Nat.mul_le_mul_left H le
  omega

theorem different (p : 0<H) (t : s≤m) (a : Band q s x) (b : Band q s y)
    (le : sector H y<sector H x) : Jump m q H s := by
  unfold Band at a b
  have zx : sector H x≤cuts m H := sector_inc H (by omega)
  refine ⟨sector H x,⟨by omega,zx⟩,?_,?_⟩
  · have h : sector H x * H ≤ x-1 := (Nat.le_div_iff_mul_le p).mp (Nat.le_refl _)
    omega
  · have h : y-1<sector H x * H := (Nat.div_lt_iff_lt_mul p).mp le
    omega

theorem flat_on (a : Band q s x) (b : Band q s y) (e : x≤y) (w : Jump m q H s) :
    ψ m q H x=ψ m q H y := by
  obtain ⟨i,h,u,v⟩ := w
  unfold Band at a b
  have f := inside_visits (Flat m q H) e (fun j lo hi=>⟨i,h,by omega,by omega,by omega⟩)
  unfold ψ;omega

end
end PrefixETV.Terminal.Turn.Chord.Many

/- Energy and changes of slot -/
namespace PrefixETV.Terminal.Turn.Chord.Many
noncomputable section
open Classical
variable {z : Sign} {N m q d i j a b c e r s n h l k u v x y p w g : Nat}
variable {X Y T : Row}
variable {H B : Nat} {P : Board z N m d} {W : Nat → Prop}

def extra (m d q H s : Nat) := visits (Jump m q H) s * ((d-1)*q)
def fee (m d q H : Nat) (T : Row) (i : Nat) (X : Row) :=
    if Jump m q H (T i) then loadAt d (ψ m q H) T i else loadAt d (ψ m q H) X i

theorem extra_le (e : x≤y) :
    extra m d q H x≤extra m d q H y :=
  Nat.mul_le_mul_right _ (between_visits _ e).1

theorem extra_step (e : x<y) (v : Jump m q H y) :
    extra m d q H x+(d-1)*q≤extra m d q H y := by
  have h : visits (Jump m q H) x+1≤visits (Jump m q H) y := by
    cases y with
    | zero => omega
    | succ k =>
      rw [next_visit,bit,if_pos v]
      have := (between_visits (Jump m q H) (x:=x) (y:=k) (by omega)).1
      omega
  unfold extra
  rw [←Nat.succ_mul]
  exact Nat.mul_le_mul_right _ h

theorem drop_valid (hi : Index d i) (f : Fits q d T X) (j : Nat) (hj : Index (d-1) j) :
    Band q (drop i T j) (drop i X j) := by
  unfold Index at hi hj
  unfold drop;split
  · exact f j ⟨by omega,by omega⟩
  · exact f (j+1) ⟨by omega,by omega⟩

theorem drop_fixed (X : Row) (i : Nat) : drop (i+1) (swap X i)=drop i X := by
  funext j
  unfold drop
  by_cases a : j<i
  · rw [if_pos a,if_pos (by omega),sw3 _ (by omega) (by omega)]
  by_cases b : j=i
  · subst j;rw [if_pos (by omega),if_neg (by omega),sw1]
  rw [if_neg (by omega),if_neg (by omega),sw3 _ (by omega) (by omega)]

theorem drop_mono (g : Good d m T) (_hi : Index d i) (hj : Index d j) (e : i≤j)
    (r : Nat) (v : Index (d-1) r) : drop j T r≤drop i T r := by
  unfold Index at hj v
  unfold drop;split <;> split <;> (first | omega | exact g.2 _ _ (by omega) (by omega) (by omega))

theorem load_upper (hi : Index d i) (f : Fits q d T X) :
    loadAt d (ψ m q H) T i≤loadAt d (ψ m q H) X i+(d-1)*q := by
  have z : loadAt d (ψ m q H) T i ≤
      tallyN (d-1) (fun j=>ψ m q H (drop i X j)+q) := by
    apply total_le;intro j u
    have a := drop_valid hi f j u
    have := psi_lip m q H a.2.1
    unfold Band at a
    omega
  have e : tallyN (d-1) (fun _=>q)=(d-1)*q := sumConst _ _
  rwa [total_add,e] at z

theorem fee_load (hi : Index d i) (f : Fits q d T X) :
    loadAt d (ψ m q H) X i≤fee m d q H T i X ∧
    fee m d q H T i X≤loadAt d (ψ m q H) X i+(d-1)*q := by
  unfold fee;split
  · have z := load_upper (m:=m) (H:=H) hi f
    exact ⟨total_le (fun j u=>(psi_lip _ _ _ (drop_valid hi f j u).2.1).1),z⟩
  omega

theorem fee_tilt (g : Good d m T) (f : Fits q d T X)
    (a : Index d i) (b : Index d (i+1)) :
    fee m d q H T (i+1) (swap X i)+extra m d q H (T i) ≤
        fee m d q H T i X+extra m d q H (T (i+1)) := by
  have le := g.2 i (i+1) a.1 (by omega) b.2
  have e : loadAt d (ψ m q H) (swap X i) (i+1)=loadAt d (ψ m q H) X i := by
    unfold loadAt;rw [drop_fixed]
  have dr : loadAt d (ψ m q H) T (i+1)≤loadAt d (ψ m q H) T i :=
    total_le (fun r h => (psi_lip _ _ _ (drop_mono g a b (by omega) r h)).1)
  have step := extra_le (m:=m) (q:=q) (d:=d) (H:=H) le
  have := load_upper (m:=m) (H:=H) a f
  have f1 := fee_load (m:=m) (H:=H) a f
  unfold fee at *
  rw [e]
  by_cases h : Jump m q H (T i)
  · simp only [if_pos h] at *
    split <;> omega
  simp only [if_neg h] at *
  split
  next u =>
    have ne : T i≠T (i+1) := by intro p;rw [p] at h;contradiction
    have := extra_step (d:=d) (x:=T i) (by omega) u
    omega
  omega

end
end PrefixETV.Terminal.Turn.Chord.Many

/- Score certificates -/
namespace PrefixETV.Terminal.Turn.Chord.Many
noncomputable section
open Classical
variable {z : Sign} {N m q d i j a b c e r s n h l k u v x y p w g : Nat}
variable {X Y T : Row}
variable {H B : Nat} {P : Board z N m d} {W : Nat → Prop}

def Rise (P : Board z N m d) :=
  ∀ ⦃x y w⦄, x<y → y<w → w<N → P.c x y≤P.c y w → z x y w=true

def Line (P : Board z N m d) (x y i r : Nat) :=
  (x=y ∧ r=0) ∨ ∃ b c, Walk z x b c y r ∧ P.c c y≤i

theorem line_add (up : Rise P) (f : Line P x y i r) (lt : y<w)
    (wn : w<N) (col : P.c y w=i) : Line P x w i (r+1) := by
  right
  rcases f with ⟨rfl,rfl⟩|⟨b,c,h,le⟩
  · exact ⟨w,x,.one lt,by omega⟩
  exact ⟨b,y,h.more lt (up h.order.2.2.1 lt wn (by omega)),by omega⟩

def Origin (d m q H : Nat) (T X : Row) :=
  ∀ j, Index (d-1) j → Band q (T (j+1)) (X j) ∧ X j≤m ∧ sector H (X j)≤sector H (T (j+1))
def Over (d H : Nat) (X Y : Row) :=
  ∀ j, Index (d-1) j → sector H (X j)≤sector H (Y j)

def Cert (P : Board z N m d) (W : Nat → Prop) (q H y i : Nat) (X : Row) (s : Nat) :=
  ∃ x r L, x<N ∧ W x ∧ Line P x y i r ∧ P.t x 1+r≤P.t y i ∧ s≤r+1 ∧
    Origin d m q H (P.t x) L ∧ Over d H L (drop i X) ∧
    fee m d q H (P.t y) i X+s ≤
      mass (d-1) (ψ m q H) L + (r+1)+extra m d q H (P.t y i)

def best (P : Board z N m d) (W : Nat → Prop) (q H y i : Nat) (X : Row) :=
  max (P.t y i-q) (mx (Cert P W q H y i X) m)

theorem atmost (yn : y<N) (hi : Index d i) (h : Cert P W q H y i X s) :
    s≤P.t y i ∧ s≤m := by
  obtain ⟨x,_,_,xn,_,_,p,v,_⟩ := h
  have := (P.good x xn).1 1 (by decide) (by have := P.wide;omega)
  have := (P.good y yn).1 i hi.1 hi.2
  omega

theorem account (yn : y<N) (hi : Index d i) (h : Cert P W q H y i X s) :
    s≤best P W q H y i X :=
  Nat.le_trans (le_mx (atmost yn hi h).2 h) (Nat.le_max_right _ _)

theorem witness (gt : P.t y i-q<best P W q H y i X) :
    Cert P W q H y i X (best P W q H y i X) := by
  unfold best at *
  rw [Nat.max_eq_right (by omega)]
  exact mx_get (by omega)

theorem start_ok (g : Good d m T) (f : Fits q d T X) (hi : Index d i) (lo : T i≤q) :
    Origin d m q H T (drop i X) := by
  intro j hj
  have ord : Band q (T (j+1)) (drop i X j) := by
    by_cases l : j<i
    · have b := f j ⟨hj.1,by have := hi.2;omega⟩
      have := g.2 j (j+1) hj.1 (by omega) (by have := hi.2;omega)
      have := g.2 (j+1) i (by omega) l hi.2
      unfold Band at *
      rw [show drop i X j=X j from if_pos l]
      omega
    have := drop_valid hi f j hj
    rwa [show drop i T j=T (j+1) from if_neg l] at this
  have := g.1 (j+1) (by omega) (by unfold Index at hj;omega)
  exact ⟨ord,Nat.le_trans ord.2.1 this.2,sector_inc H ord.2.1⟩

theorem initial (yn : y<N) (wy : W y) (hi : Index d i)
    (f : Fits q d (P.t y) X) (s : P.t y i≤q) : Cert P W q H y i X 1 := by
  have le := mono P yn (by decide) hi.1 hi.2
  refine ⟨y,0,drop i X,yn,wy,Or.inl ⟨rfl,rfl⟩,by omega,by decide,
    start_ok (P.good y yn) f hi s,fun _ _=>Nat.le_refl _,?_⟩
  change fee m d q H (P.t y) i X+1 ≤ loadAt d (ψ m q H) X i+(0+1)+extra m d q H (P.t y i)
  by_cases h : Jump m q H (P.t y i)
  · have a := (P.good y yn).1 i hi.1 hi.2
    have := extra_step (d:=d) (x:=0) a.1 h
    have := fee_load (m:=m) (H:=H) hi f
    omega
  rw [fee,if_neg h];omega

end
end PrefixETV.Terminal.Turn.Chord.Many

/- The local game for a board -/
namespace PrefixETV.Terminal.Turn.Chord.Many
noncomputable section
open Classical
variable {z : Sign} {N m q d i j a b c e r s n h l k u v x y p w g : Nat}
variable {X Y T : Row}
variable {H B : Nat} {P : Board z N m d} {W : Nat → Prop}

def Tagged (m q H : Nat) (T : Row) (j : Nat) := Jump m q H (T j)

theorem over_inc (h : 0<H) (g : Good d m T)
    (f : Fits q d T X) (e : Fits q d T Y)
    (z0 : SpecialUp d (Tagged m q H T) i X Y) : Over d H (drop i X) (drop i Y) := by
  have a (k : Nat) (b : Index d k) (ne : k≠i) : sector H (X k)≤sector H (Y k) := by
    apply Nat.le_of_not_lt
    intro l
    have sp := different h (g.1 k b.1 b.2).2 (f k b) (e k b) l
    have := sector_inc H (z0 k b ne sp)
    omega
  intro j hj
  unfold Index at hj
  unfold drop
  split
  · exact a _ ⟨by omega,by omega⟩ (by omega)
  · exact a _ ⟨by omega,by omega⟩ (by omega)

theorem trade (yn : y<N) (hi : Index d i) (f : Over d H (drop i X) (drop i Y))
    (p : fee m d q H (P.t y) i Y ≤ fee m d q H (P.t y) i X+c) :
    best P W q H y i X ≤ best P W q H y i Y+c := by
  have b : P.t y i-q≤best P W q H y i Y := Nat.le_max_left _ _
  by_cases h : P.t y i-q<best P W q H y i X
  · obtain ⟨x,r,L,xn,w,u,k,e,s,t,a⟩ := witness h
    by_cases j : c≤best P W q H y i X
    · have h2 : Cert P W q H y i Y (best P W q H y i X-c) :=
        ⟨x,r,L,xn,w,u,k,by omega,s,fun l g=>Nat.le_trans (t l g) (f l g),by omega⟩
      have := account yn hi h2
      omega
    omega
  omega

theorem tilt (yn : y<N) (j : 1≤i) (k : i<d) (f : Fits q d (P.t y) X) :
    best P W q H y i X≤best P W q H y (i+1) (swap X i) := by
  have le := mono P yn j (j:=i+1) (by omega) k
  have b : P.t y (i+1)-q≤best P W q H y (i+1) (swap X i) := Nat.le_max_left _ _
  by_cases h : P.t y i-q<best P W q H y i X
  · obtain ⟨x,r,L,xn,w,u,v,e,s,t,a⟩ := witness h
    have ok : Index d (i+1) := ⟨by omega,k⟩
    have l : Line P x y (i+1) r := by
      rcases u with u|⟨b,c,z,lt⟩
      · exact Or.inl u
      exact Or.inr ⟨b,c,z,by omega⟩
    have := fee_tilt (H:=H) (P.good y yn) f ⟨j,by omega⟩ ok
    exact account yn ok ⟨x,r,L,xn,w,l,by omega,e,s,by rwa [drop_fixed],by omega⟩
  omega

def boardGame (P : Board z N m d) (q H : Nat) (h : 0<H) (y : Nat) (yn : y<N)
    (W : Nat → Prop) (wy : W y) : Game m d q where
  t := P.t y
  ok := P.good y yn
  ψ := ψ m q H
  bounded := fun a _ ha=>Nat.le_trans (shift _ _ _ a).1 ha
  lips := fun _ _ _ e _=>psi_lip _ _ _ e
  S := Tagged m q H (P.t y)
  F := best P W q H y
  near := by
    intro i X hi f
    have ge : P.t y i-q≤best P W q H y i X := Nat.le_max_left _ _
    have p : 1≤best P W q H y i X := by
      by_cases e : P.t y i≤q
      · exact account yn hi (initial yn wy hi f e)
      omega
    unfold Band
    by_cases gt : P.t y i-q<best P W q H y i X
    · have := (atmost yn hi (witness gt)).1;omega
    omega
  free := by
    intro i X Y hi f e a j
    have b := over_inc h (P.good y yn) f e a
    unfold Tagged at j
    exact trade (c:=0) yn hi b (by simp [fee,j])
  paid := by
    intro i X Y hi f e a j
    have b := over_inc h (P.good y yn) f e a
    unfold Tagged at j
    apply trade yn hi b
    simp only [fee,if_neg j]
    omega
  tilt := fun {_ _} a b c _ => tilt yn a b c

def Ready (P : Board z N m d) (W : Nat → Prop) (q H y : Nat) (X : Row) :=
  Fits q d (P.t y) X ∧ (∀ i, Index d i → best P W q H y i X=X i) ∧ Good d m X

theorem ready (h : 0<H) (yn : y<N) (wy : W y) (P : Board z N m d) (q : Nat) :
    ∃ X, Ready P W q H y X := by
  obtain ⟨X,⟨a,b⟩,c⟩ := (boardGame P q H h y yn W wy).sorted
  exact ⟨X,a,b,c⟩

end
end PrefixETV.Terminal.Turn.Chord.Many

/- Injectivity up to a high score -/
namespace PrefixETV.Terminal.Turn.Chord.Many
noncomputable section
open Classical
variable {z : Sign} {N m q d i j a b c e r s n h l k u v x y p w g : Nat}
variable {X Y T : Row}
variable {H B : Nat} {P : Board z N m d} {W : Nat → Prop}

def Equal (d : Nat) (X Y : Row) := ∀ j, Index d j → X j=Y j

theorem drop_eq (e : Equal d X Y) (i : Nat) : Equal (d-1) (drop i X) (drop i Y) := by
  intro j hj
  unfold Index at hj
  unfold drop;split <;> exact e _ ⟨by omega,by omega⟩

theorem step_paid (up : Rise P) (p : y<w) (wn : w<N) (col : P.c y w=i)
    (a : Ready P W q H y X) (b : Ready P W q H w Y)
    (e : Equal d X Y) : False := by
  have hi : Index d i := col ▸ P.gc p wn
  have s : P.t y i<P.t w i := by rw [←col];have := P.step p wn;omega
  have v := e i hi
  have f := b.1 i hi
  have ai := a.2.1 i hi
  have bi := b.2.1 i hi
  unfold Band at f
  have h : P.t y i-q<best P W q H y i X := by omega
  obtain ⟨x,r,L,xn,wx,u,t,j,o,g,score⟩ := witness h
  have eq := drop_eq e i
  have h2 : Cert P W q H w i Y (best P W q H y i X+1) := by
    refine ⟨x,r+1,L,xn,wx,line_add up u p wn col,by omega,by omega,o,?_,?_⟩
    · intro l hl;rw [←eq l hl];exact g l hl
    have m1 := fee_load (H:=H) (m:=m) hi a.1
    have m2 := fee_load (H:=H) (m:=m) hi b.1
    have same : loadAt d (ψ m q H) X i=loadAt d (ψ m q H) Y i := by
      apply total_eq;intro l hl;rw [eq l hl]
    by_cases j0 : Jump m q H (P.t w i)
    · have := extra_step (d:=d) s j0
      omega
    have l := extra_le (m:=m) (d:=d) (H:=H) (q:=q) (Nat.le_of_lt s)
    rw [fee,if_neg j0];omega
  have := account wn hi h2
  omega

theorem high (up : Rise P) (p : 0<H) (v : box d (m-q)<(pick N W).length) :
    ∃ y i X, y<N ∧ W y ∧ Index d i ∧ Fits q d (P.t y) X ∧
      m-q<X i ∧ Cert P W q H y i X (X i) := by
  have r : ∀ y, ∃ X, y<N → W y → Ready P W q H y X := by
    intro y
    by_cases a : y<N ∧ W y
    · obtain ⟨X,o⟩ := ready p a.1 a.2 P q;exact ⟨X,fun _ _=>o⟩
    exact ⟨fun _=>0,fun h w=>False.elim (a ⟨h,w⟩)⟩
  let V : Nat → Row := fun y=>Classical.choose (r y)
  have ok (y : Nat) (yn : y<N) (wy : W y) : Ready P W q H y (V y) :=
    Classical.choose_spec (r y) yn wy
  apply Classical.byContradiction;intro neg
  apply Nat.not_le_of_lt v
  apply size W V
  · intro y yn wy
    have a := ok y yn wy
    refine ⟨?_,a.2.2.2⟩
    intro i h k
    have hi : Index d i := ⟨h,k⟩
    have b := a.2.2.1 i h k
    refine ⟨b.1,Nat.le_of_not_lt ?_⟩
    intro lt
    have l := (P.good y yn).1 i h k
    have e := a.2.1 i hi
    apply neg
    refine ⟨y,i,V y,yn,wy,hi,a.1,lt,?_⟩
    have w := witness (P:=P) (W:=W) (H:=H) (X:=V y) (q:=q) (y:=y) (i:=i) (by omega)
    rwa [e] at w
  · intro y w l wn wy ww
    apply Classical.byContradiction;intro ne
    apply step_paid up l wn rfl (ok y (by omega) wy) (ok w wn ww)
    intro i hi
    exact Classical.byContradiction fun h=>ne ⟨i,hi.1,hi.2,h⟩

end
end PrefixETV.Terminal.Turn.Chord.Many

/- Endpoint bounds -/
namespace PrefixETV.Terminal.Turn.Chord.Many
noncomputable section
open Classical
variable {z : Sign} {N m q d i j a b c e r s n h l k u v x y p w g : Nat}
variable {X Y T : Row}
variable {H B : Nat} {P : Board z N m d} {W : Nat → Prop}

def radius (m d q H : Nat) :=
  max (d-2) 1*(H-1)+(2*q-1) + cuts m H*(2*q-1)+cuts m H*q*((d-1)*q)

theorem omit_le (hi : Index d i) (e : ∀ j, Index d j → X j≤Y j+h) :
    tallyN d X+Y i≤tallyN d Y+X i+(d-1)*h := by
  have u : tallyN (d-1) (drop i X)≤tallyN (d-1) (fun j=>drop i Y j+h) := by
    apply total_le;intro j hj
    unfold Index at hj
    unfold drop;split <;> exact e _ ⟨by omega,by omega⟩
  rw [total_add,show tallyN (d-1) (fun _=>h)=(d-1)*h from sumConst _ _] at u
  have := drop_total hi X
  have := drop_total hi Y
  omega

theorem drop_end (g : Good d m T) (f : Fits q d T X)
    (hi : Index d i) (gt : m-q<X i) (hj : Index (d-1) j) :
    1≤drop i X j ∧ T j≤drop i X j+q ∧ drop i X j+1≤T j+q := by
  have a := drop_valid hi f j hj
  have b := f i hi
  have m0 := g.1 i hi.1 hi.2
  unfold Index at hi hj
  have p := g.1 (j+1) (by omega) (by omega)
  unfold Band at a b
  unfold drop at *
  split <;> rename_i w
  · simp only [if_pos w] at *
    omega
  have := g.2 i j hi.1 (by omega) (by omega)
  have := g.2 j (j+1) hj.1 (by omega) (by omega)
  simp only [if_neg w] at *
  omega

def Close (d D : Nat) (T X : Row) :=
  ∀ j, Index (d-1) j → T (j+1)≤X j+D ∧ X j≤T (j+1)+D

theorem drift {A L : Row} (h : 0<H) (g : Good d m T) (f : Fits q d T X)
    (hi : Index d i) (gt : m-q<X i) (o : Origin d m q H A L)
    (v : Over d H L (drop i X)) (len : r+1≤m)
    (score : fee m d q H T i X+X i ≤ mass (d-1) (ψ m q H) L + (r+1)+extra m d q H (T i)) :
    Close d (radius m d q H) A T := by
  have each (j : Nat) (hj : Index (d-1) j) : L j≤drop i X j+(H-1) :=
    sector_near h (o j hj).1.1 (drop_end g f hi gt hj).1 (v j hj)
  have eachψ (j : Nat) (hj : Index (d-1) j) :
      ψ m q H (L j)≤ψ m q H (drop i X j)+(H-1) := by
    have a := each j hj
    by_cases t : L j≤drop i X j
    · exact Nat.le_trans (psi_lip _ _ _ t).1 (Nat.le_add_right _ _)
    have := psi_lip m q H (x:=drop i X j) (y:=L j) (by omega)
    omega
  intro j hj
  have l := each j hj
  have u := (o j hj).1
  have e := drop_end g f hi gt hj
  have a : mass (d-1) (ψ m q H) L+ψ m q H (drop i X j)≤
      loadAt d (ψ m q H) X i+ψ m q H (L j)+(d-2)*(H-1) :=
    omit_le (X:=fun j=>ψ m q H (L j)) (Y:=fun j=>ψ m q H (drop i X j)) hj eachψ
  have r1 := (shift m q H (L j)).1
  have r2 := (shift m q H (drop i X j)).2
  have w := (fee_load (m:=m) (H:=H) hi f).1
  have b : extra m d q H (T i)≤cuts m H*q*((d-1)*q) :=
    Nat.mul_le_mul_right _ (count_jump _ _ _ _)
  have d1 := Nat.mul_le_mul_right (H-1) (Nat.le_max_left (d-2) 1)
  have d2 := Nat.mul_le_mul_right (H-1) (Nat.le_max_right (d-2) 1)
  rw [Nat.one_mul] at d2
  unfold Band at u
  unfold radius;omega

end
end PrefixETV.Terminal.Turn.Chord.Many

/- Compression and prescribed length -/
namespace PrefixETV.Terminal.Turn.Chord.Many
noncomputable section
open Classical
variable {z : Sign} {N m q d i j a b c e r s n h l k u v x y p w g : Nat}
variable {X Y T : Row}
variable {H B : Nat} {P : Board z N m d} {W : Nat → Prop}

theorem cut_last (h : Four z N) (yn : y<N) (w : Walk z x b c y (r+1)) (p : 0<r) :
    ∃ v u, Walk z x v u y r := by
  cases w with
  | one => omega
  | more a l s =>
    cases a with
    | one w => exact ⟨_,_,.one (Nat.lt_trans w l)⟩
    | more w ev t =>
      exact ⟨_,_,.more w (Nat.lt_trans ev l) (both h w.order.2.2.1 ev l yn t s).1⟩

theorem cut_to (h : Four z N) (yn : y<N) (w : Walk z x b c y r) (p : 0<l) (e : l≤r) :
    ∃ v u, Walk z x v u y l := by
  induction r generalizing b c with
  | zero => omega
  | succ r ih =>
    by_cases a : l=r+1
    · subst l;exact ⟨_,_,w⟩
    obtain ⟨j,k,g⟩ := cut_last h yn w (by omega)
    exact ih g (by omega)

theorem compress (up : Rise P) (h : 0<H) (qm : q<m) (v : box d (m-q)<(pick N W).length) :
    ∃ x y b c r, x<N ∧ y<N ∧ W x ∧ W y ∧ m-q≤r ∧ Walk z x b c y r ∧
      P.t x 1≤q ∧ m-q<P.t y d ∧ Close d (radius m d q H) (P.t x) (P.t y) := by
  obtain ⟨y,i,X,yn,wy,hi,f,gt,x,r,L,xn,wx,w,e,l,o,t,s⟩ := high up h v
  have a := ((P.good x xn).1 1 (by decide) (by have := P.wide;omega)).1
  have b := ((P.good y yn).1 i hi.1 hi.2).2
  have c := (f i hi).2.1
  have u := mono P yn hi.1 hi.2 (Nat.le_refl _)
  rcases w with ⟨_,a⟩|⟨v,w,rw,_⟩
  · omega
  exact ⟨x,y,v,w,r,xn,yn,wx,wy,by omega,rw,by omega,by omega,
    drift h (P.good y yn) f hi gt o t (by omega) s⟩

theorem matched (four : Four z N) (up : Rise P) (h : 0<H) (qm : q<m)
    (v : box d (m-q)<(pick N W).length) :
    ∃ x y b c, x<N ∧ y<N ∧ W x ∧ W y ∧ Walk z x b c y (m-q) ∧
      P.t x 1≤q ∧ m-q<P.t y d ∧ Close d (radius m d q H) (P.t x) (P.t y) := by
  obtain ⟨x,y,b,c,r,xn,yn,wx,wy,rl,w,a,t⟩ := compress up h qm v
  obtain ⟨j,k,u⟩ := cut_to four yn w (by omega) rl
  exact ⟨x,y,j,k,xn,yn,wx,wy,u,a,t⟩

end
end PrefixETV.Terminal.Turn.Chord.Many

/- Splicing two caps -/
namespace PrefixETV.Terminal.Turn.Chord.Many
noncomputable section
open Classical
variable {z : Sign} {N m q d i j a b c e r s n h l k u v x y p w g : Nat}
variable {X Y T : Row}
variable {H B : Nat} {P : Board z N m d} {W : Nat → Prop}

structure Passage (P : Board z N m d) (l : Nat) (R : Row) : Prop where
  valid : ∀ i, i≤l → R i<N
  inc : ∀ i, i<l → R i<R (i+1)
  down : ∀ i, i+1<l → P.u (R (i+1)) (R (i+2)) ≤ P.u (R i) (R (i+1))

variable {R S : Row}

theorem Passage.turn (p : Passage P l R) (j : i+1<l) :
    flip z (R i) (R (i+1)) (R (i+2))=true := by
  have a : z (R i) (R (i+1)) (R (i+2))≠true :=
    fun e=>Nat.not_lt_of_ge (p.down i j)
      (P.grow (p.inc i (by omega)) (p.inc (i+1) j) (p.valid (i+2) (by omega)) e)
  simp [flip,a]

theorem cross (four : Four z N) (xr : x<r) (rf : r<f) (fy : f<y) (yn : y<N)
    (a : z x r y=true) (b : z x f y=true) (P : Board z N m d) : P.u x r < P.u f y := by
  have ry := Nat.lt_trans rf fy
  have xf := Nat.lt_trans xr rf
  rcases four xr rf fy yn with p|p
  · have := P.grow rf fy yn (p.2.2 b)
    have := P.bu rf fy yn
    have := P.grow xr ry yn a
    omega
  · have := P.grow xr rf (by omega) (p.2.2 a)
    have := P.bu xr rf (by omega)
    have := P.grow xf fy yn b
    omega

structure Paired (P : Board z N m d) (l : Nat) (R S : Row) : Prop where
  left : Passage P l R
  right : Passage P l S
  before : ∀ i j, i≤l → j≤l → R i<S j
  bound : ∀ i, i<l → P.u (S i) (S (i+1))≤P.u (R i) (R (i+1))

def LeftOK (z : Sign) (R S : Row) (i : Nat) :=
  0<i → flip z (R (i-1)) (R i) (S i)=true
def RightOK (z : Sign) (R S : Row) (l i : Nat) :=
  i<l → flip z (R i) (S i) (S (i+1))=true

theorem index_join (four : Four z N) (b : Paired P l R S) :
    ∃ i, i≤l ∧ LeftOK z R S i ∧ RightOK z R S l i := by
  apply Classical.byContradiction;intro neg
  have at_i (i : Nat) (il : i≤l) : LeftOK z R S i := by
    induction i with
    | zero => intro p;omega
    | succ i ih =>
      have r : ¬RightOK z R S l i := fun v=>neg ⟨i,by omega,ih (by omega),v⟩
      have t : z (R i) (S i) (S (i+1))=true := by
        cases h : z (R i) (S i) (S (i+1))
        · exact False.elim (r fun _=>by simp [flip,h])
        · rfl
      intro _
      rw [Nat.add_sub_cancel]
      cases h : z (R i) (R (i+1)) (S (i+1))
      · simp [flip,h]
      have v := cross four (b.left.inc _ il) (b.before _ i il (by omega))
        (b.right.inc _ il) (b.right.valid _ il) h t P
      have := b.bound _ il
      omega
  exact neg ⟨l,by omega,at_i l (by omega),fun j=>False.elim (Nat.lt_irrefl _ j)⟩

def paste (R S : Row) (i : Nat) : Row := fun j=>if j≤i then R j else S (j-1)

theorem pasted_step (b : Paired P l R S) (il : i≤l) (j : Nat) (u : j<l+1) :
    paste R S i j<paste R S i (j+1) := by
  unfold paste;rw [Nat.add_sub_cancel]
  by_cases t : j<i
  · rw [if_pos (by omega),if_pos (by omega)];exact b.left.inc j (by omega)
  by_cases t' : j=i
  · rw [if_pos (by omega),if_neg (by omega)];exact b.before _ _ (by omega) (by omega)
  rw [if_neg (by omega),if_neg (by omega)]
  have := b.right.inc (j-1) (by omega)
  rwa [show j-1+1=j by omega] at this

theorem pasted_turn (b : Paired P l R S) (il : i≤l) (a : LeftOK z R S i) (v : RightOK z R S l i)
    (j : Nat) (u : j+1<l+1) :
    flip z (paste R S i j) (paste R S i (j+1)) (paste R S i (j+2))=true := by
  unfold paste
  by_cases t : j+2≤i
  · rw [if_pos (by omega),if_pos (by omega),if_pos t]
    exact b.left.turn (i:=j) (by omega)
  rw [if_neg t,show j+2-1=j+1 by omega]
  by_cases s : j+1=i
  · subst i;rw [if_pos (by omega),if_pos (by omega)]
    have := a (by omega);rwa [Nat.add_sub_cancel] at this
  rw [if_neg (by omega : ¬j+1≤i),Nat.add_sub_cancel]
  by_cases e : j=i
  · subst i;rw [if_pos (by omega)];exact v (by omega)
  rw [if_neg (by omega)]
  have := b.right.turn (i:=j-1) (by omega)
  rwa [show j-1+2=j+1 by omega,show j-1+1=j by omega] at this

theorem splice (four : Four z N) (b : Paired P l R S) :
    ∃ v w, Walk (flip z) (R 0) v w (S l) (l+1) := by
  obtain ⟨i,il,a,v⟩ := index_join four b
  obtain ⟨u,h⟩ := walk_seq (paste R S i) (by omega : 1≤l+1) (pasted_step b il) (pasted_turn b il a v)
  rw [show paste R S i 0=R 0 from if_pos (by omega),
      show paste R S i (l+1)=S l from if_neg (by omega)] at h
  exact ⟨_,_,h⟩

end
end PrefixETV.Terminal.Turn.Chord.Many

/- Counts of selected points -/
namespace PrefixETV.Terminal.Turn.Chord.Many
noncomputable section
open Classical
variable {z : Sign} {N m q d i j a b c e r s n h l k u v x y p w g : Nat}
variable {X Y T : Row}
variable {H B : Nat} {P : Board z N m d} {W : Nat → Prop}

variable {A B' C : Nat → Prop}
def count (N : Nat) (A : Nat → Prop) := (pick N A).length

theorem cnt_next (N : Nat) (A : Nat → Prop) :
    count (N+1) A=count N A+bit (A N) := by
  unfold count pick bit;rw [List.range_succ,List.filter_append,List.length_append]
  by_cases h : A N <;> simp [h]

theorem cnt_all (N : Nat) : count N (fun _=>True)=N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [cnt_next,ih,bit,if_pos trivial]
theorem cnt_nil (N : Nat) : count N (fun _=>False)=0 := by simp [count,pick]

theorem cnt_union (e : ∀ x, x<N → A x → B' x ∨ C x) :
    count N A≤count N B'+count N C := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have := ih (fun x y=>e x (by omega))
    rw [cnt_next,cnt_next,cnt_next]
    by_cases j : A n
    · rcases e n (by omega) j with t|t
      · rw [bit,if_pos j,bit,if_pos t];omega
      have bt : bit (C n)=1 := if_pos t
      rw [bit,if_pos j,bt];omega
    rw [bit,if_neg j];omega

theorem cnt_sub (e : ∀ x, x<N → A x → B' x) : count N A≤count N B' := by
  have := cnt_union (N:=N) (A:=A) (B':=B') (C:=fun _=>False) (fun x h l=>Or.inl (e x h l))
  rwa [cnt_nil,Nat.add_zero] at this

theorem cnt_family (F : Nat → Nat → Prop)
    (e : ∀ x, x<N → A x → ∃ j, Index k j ∧ F j x)
    (b : ∀ j, Index k j → count N (F j) ≤ r) : count N A≤k*r := by
  induction k generalizing A with
  | zero =>
    have c : count N A≤count N (fun _=>False) := by
      apply cnt_sub
      intro x l u
      obtain ⟨j,jh,_⟩ := e x l u;unfold Index at jh;omega
    rw [Nat.zero_mul];rwa [cnt_nil] at c
  | succ k ih =>
    let T := fun x=>∃ j, Index k j ∧ F j x
    have c := ih (A:=T) (fun _ _=>id) (fun j h=>b j ⟨h.1,by have := h.2;omega⟩)
    have v := b (k+1) ⟨by omega,by omega⟩
    have u : count N A≤count N T+count N (F (k+1)) := by
      apply cnt_union
      intro x xn a
      obtain ⟨j,hj,w⟩ := e x xn a;unfold Index at hj
      by_cases t : j=k+1
      · right;rwa [←t]
      exact Or.inl ⟨j,⟨hj.1,by omega⟩,w⟩
    rw [Nat.succ_mul];omega

theorem cnt_label (L : Row) (e : ∀ x, x<N → A x → Index k (L x))
    (b : ∀ j, Index k j → count N (fun x=>A x ∧ L x=j) ≤ r) : count N A≤k*r :=
  cnt_family (fun j x=>A x ∧ L x=j) (fun x h u=>⟨L x,e x h u,u,rfl⟩) b

theorem drop_good (a : Good d m X) (i : Nat) : Good (d-1) m (drop i X) := by
  constructor
  · intro j x y;unfold drop;split <;> exact a.1 _ (by omega) (by omega)
  intro j k x y u
  unfold drop;split <;> split <;> (first | omega | exact a.2 _ _ (by omega) (by omega) (by omega))

theorem drop_same (a : Equal (d-1) (drop i X) (drop i Y)) (hi : Index d i)
    (hj : Index d j) (ne : j≠i) : X j=Y j := by
  unfold Index at hi hj
  by_cases l : j<i
  · have := a j ⟨by omega,by omega⟩
    simpa [drop,l] using this
  have := a (j-1) ⟨by omega,by omega⟩
  simpa [drop,show ¬j-1<i by omega,show j-1+1=j by omega] using this

end
end PrefixETV.Terminal.Turn.Chord.Many

/- Omitting two coordinates -/
namespace PrefixETV.Terminal.Turn.Chord.Many
noncomputable section
open Classical
variable {z : Sign} {N m q d i j a b c e r s n h l k u v x y p w g : Nat}
variable {X Y T : Row}
variable {H B : Nat} {P : Board z N m d} {W : Nat → Prop}

def Except (d j : Nat) (X Y : Row) := ∀ i, Index d i → i≠j → X i=Y i

theorem except_diff (P : Board z N m d) (xy : x<y) (yn : y<N)
    (a : Except d j (P.t x) (P.t y)) : P.c x y=j ∧ P.t x j≤P.u x y ∧ P.u x y<P.t y j := by
  have h := P.step xy yn
  by_cases e : P.c x y=j
  · exact ⟨e,by rwa [e] at h⟩
  have := a _ (P.gc xy yn) e
  omega

def face (P : Board z N m d) (s x : Nat) :=
  if s=1 then P.t x s else m+1-P.t x s

theorem face_id (P : Board z N m d) (hs : Index d s) (xn : x<N) (yn : y<N)
    (eq : face P s x=face P s y) : P.t x s=P.t y s := by
  have := (P.good x xn).1 s hs.1 hs.2
  have := (P.good y yn).1 s hs.1 hs.2
  unfold face at eq
  by_cases e : s=1
  · simpa only [if_pos e] using eq
  simp only [if_neg e] at eq;omega

theorem face_ge (P : Board z N m d) (hs : Index d s) (xn : x<N) : 1≤face P s x := by
  have := (P.good x xn).1 s hs.1 hs.2
  unfold face;split <;> omega

def strip (s j : Nat) (X : Row) := drop (if j<s then j else j-1) (drop s X)

theorem strip_same (hs : Index d s) (hj : Index d j) (ne : s≠j)
    (eq : X s=Y s) (a : Equal (d-2) (strip s j X) (strip s j Y)) :
    Except d j X Y := by
  intro i hi n
  by_cases t : i=s
  · rw [t,eq]
  unfold Index at hi hj hs
  let k := if j<s then j else j-1
  have hk : Index (d-1) k := by unfold k Index;split <;> omega
  have h : Equal (d-1-1) (drop k (drop s X)) (drop k (drop s Y)) := a
  by_cases v : i<s
  · have w := drop_same h hk (j:=i) ⟨by omega,by omega⟩ (by unfold k;split <;> omega)
    simpa only [drop,if_pos v] using w
  have w := drop_same h hk (j:=i-1) ⟨by omega,by omega⟩ (by unfold k;split <;> omega)
  simpa only [drop,if_neg (show ¬i-1<s by omega),show i-1+1=i by omega] using w

def rate (m d q : Nat) := q*box (d-2) m

theorem strips (P : Board z N m d) (hs : Index d s) (hj : Index d j) (ne : s≠j)
    (L : Row) (ok : ∀ x, x<N → W x → face P s x≤q ∧ Index k (L x))
    (nd : ∀ x y, x<y → y<N → W x → W y → L x=L y → Except d j (P.t x) (P.t y) → False) :
    count N W≤k*rate m d q := by
  apply cnt_label L (fun x h w=>(ok x h w).2)
  intro a _
  apply cnt_label (face P s) (fun x h w=>⟨face_ge P hs h,(ok x h w.1).1⟩)
  intro b _
  apply size _ (fun x=>strip s j (P.t x))
  · intro x xn _
    exact drop_good (drop_good (P.good x xn) s) _
  intro x y xy yn wx wy
  apply Classical.byContradiction;intro ng
  have u := face_id P hs (by omega : x<N) yn (Eq.trans wx.2 wy.2.symm)
  apply nd x y xy yn wx.1.1 wy.1.1 (Eq.trans wx.1.2 wy.1.2.symm)
  apply strip_same hs hj ne u
  intro i hi
  exact Classical.byContradiction fun v=>ng ⟨i,hi.1,hi.2,v⟩

def Axis (P : Board z N m d) (g j x y : Nat) :=
  x<y ∧ Except d j (P.t x) (P.t y) ∧ P.t y j≤P.t x j+g

def hungry (P : Board z N m d) (g s j q : Nat) (W : Nat → Prop) (x : Nat) :=
  face P s x≤q ∧ W x ∧ ¬∃ y, y<N ∧ W y ∧
    (if s=1 then Axis P g j x y else Axis P g j y x)

theorem hungry_le (P : Board z N m d) (hs : Index d s) (hj : Index d j) (ne : s≠j) (pg : 0<g) :
    count N (hungry P g s j q W)≤(cuts m g+1)*rate m d q := by
  apply strips P hs hj ne (fun x=>sector g (P.t x j)+1)
  · intro x xn w
    have le := sector_inc g ((P.good x xn).1 j hj.1 hj.2).2
    exact ⟨w.1,by omega,Nat.succ_le_succ le⟩
  intro x y xy yn a b same e
  have xn : x<N := by omega
  have v := sector_near pg ((P.good y yn).1 j hj.1 hj.2).1 ((P.good x xn).1 j hj.1 hj.2).1
    (Nat.le_of_eq (Nat.succ.inj same).symm)
  have u : Axis P g j x y := ⟨xy,e,by omega⟩
  by_cases h : s=1
  · exact a.2.2 ⟨y,yn,b.2.1,by rwa [if_pos h]⟩
  exact b.2.2 ⟨x,xn,a.2.1,by rwa [if_neg h]⟩

end
end PrefixETV.Terminal.Turn.Chord.Many

/- Constructing helper chains -/
namespace PrefixETV.Terminal.Turn.Chord.Many
noncomputable section
open Classical
variable {z : Sign} {N m q d i j a b c e r s n h l k u v x y p w g : Nat}
variable {X Y T : Row}
variable {H B : Nat} {P : Board z N m d} {W : Nat → Prop}

def West (P : Board z N m d) (g l x : Nat) :=
  ∃ R : Row, R 0=x ∧ (∀ i, i≤l → R i<N) ∧
    ∀ i, i<l → Axis P g (l+2-i) (R i) (R (i+1))

def East (P : Board z N m d) (g l y : Nat) :=
  ∃ S : Row, S l=y ∧ (∀ i, i≤l → S i<N) ∧
    ∀ i, i<l → Axis P g (d-2-i) (S i) (S (i+1))

theorem west_start (P : Board z N m d) (g : Nat) (xn : x<N) : West P g 0 x :=
  ⟨fun _=>x,rfl,fun _ _=>xn,fun _ a=>False.elim (Nat.not_lt_zero _ a)⟩
theorem east_start (P : Board z N m d) (g : Nat) (xn : x<N) : East P g 0 x :=
  ⟨fun _=>x,rfl,fun _ _=>xn,fun _ a=>False.elim (Nat.not_lt_zero _ a)⟩

theorem west_step (xn : x<N) (a : Axis P g (l+3) x y) (h : West P g l y) :
    West P g (l+1) x := by
  obtain ⟨R,r,t,v⟩ := h
  refine ⟨fun i=>if i=0 then x else R (i-1),rfl,?_,?_⟩
  · intro i b;dsimp only;split
    · exact xn
    exact t _ (by omega)
  intro i b
  cases i with
  | zero => simpa [r] using a
  | succ i =>
    simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,show l+1+2-(i+1)=l+2-i by omega]
    exact v i (by omega)

theorem east_step (yn : y<N) (a : Axis P g (d-2-l) x y) (h : East P g l x) :
    East P g (l+1) y := by
  obtain ⟨S,r,t,v⟩ := h
  refine ⟨fun i=>if i≤l then S i else y,if_neg (by omega),?_,?_⟩
  · intro i b;dsimp only;split
    · exact t _ (by omega)
    exact yn
  intro i b
  dsimp only
  by_cases e : i=l
  · subst i;rw [if_pos (by omega),if_neg (by omega),r];exact a
  rw [if_pos (by omega),if_pos (by omega)]
  exact v i (by omega)

def missing (P : Board z N m d) (s q : Nat) (A : Nat → Prop) (x : Nat) :=
  face P s x≤q ∧ ¬A x

theorem base_le (P : Board z N m d) (A : Nat → Prop) (f : ∀ x, x<N → A x) :
    count N (missing P s q A)≤0 := by
  have v := cnt_sub (A:=missing P s q A) (B':=fun _=>False) (N:=N)
    (fun x xn h=>h.2 (f _ xn))
  rwa [cnt_nil] at v

theorem missing_step (P : Board z N m d) (A B' : Nat → Prop) (pg : 0<g)
    (hs : Index d s) (hj : Index d j) (ne : s≠j)
    (mk : ∀ x y, x<N → y<N → (if s=1 then Axis P g j x y else Axis P g j y x) → A y → B' x)
    (h : count N (missing P s q A)≤l*((cuts m g+1)*rate m d q)) :
    count N (missing P s q B')≤(l+1)*((cuts m g+1)*rate m d q) := by
  have u := hungry_le (q:=q) (W:=A) P hs hj ne pg
  have b : count N (missing P s q B')≤count N (missing P s q A)+count N (hungry P g s j q A) := by
    apply cnt_union
    intro x xn w
    by_cases a : A x
    · right
      refine ⟨w.1,a,?_⟩
      rintro ⟨y,yn,v,z⟩
      exact w.2 (mk x y xn yn z v)
    exact Or.inl ⟨w.1,a⟩
  rw [Nat.succ_mul];omega

theorem west_le (P : Board z N m d) (pg : 0<g) (r : l≤d-2) :
    count N (missing P 1 q (West P g l))≤l*((cuts m g+1)*rate m d q) := by
  have w := P.wide
  induction l with
  | zero => rw [Nat.zero_mul];exact base_le P _ (fun _ h=>west_start P g h)
  | succ l ih =>
    apply missing_step (j:=l+3) P _ _ pg ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
      (by omega) _ (ih (by omega))
    intro x y xn _ v t
    rw [if_pos rfl] at v
    exact west_step xn v t

theorem east_le (P : Board z N m d) (pg : 0<g) (r : l≤d-2) :
    count N (missing P d q (East P g l))≤l*((cuts m g+1)*rate m d q) := by
  have w := P.wide
  induction l with
  | zero => rw [Nat.zero_mul];exact base_le P _ (fun _ h=>east_start P g h)
  | succ l ih =>
    apply missing_step (j:=d-2-l) P _ _ pg ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
      (by omega) _ (ih (by omega))
    intro x y xn _ v t
    rw [if_neg (by omega)] at v
    exact east_step xn v t

end
end PrefixETV.Terminal.Turn.Chord.Many

/- Counting narrow gaps -/
namespace PrefixETV.Terminal.Turn.Chord.Many
noncomputable section
open Classical
variable {z : Sign} {N m q d i j a b c e r s n h l k u v x y p w g : Nat}
variable {X Y T : Row}
variable {H B : Nat} {P : Board z N m d} {W : Nat → Prop}

variable {D : Nat}

def small2 (P : Board z N m d) (q a x : Nat) := face P 1 x≤q ∧ P.t x 2≤a
def largeD (P : Board z N m d) (q a x : Nat) := face P 1 x≤q ∧ m<P.t x d+a
def snug (P : Board z N m d) (s q L j x : Nat) :=
  face P s x≤q ∧ P.t x (j+1)<P.t x j+L
def tight (P : Board z N m d) (s q L a n x : Nat) :=
  ∃ j, Index n j ∧ snug P s q L (j+a) x

theorem small2_le (P : Board z N m d) : count N (small2 P q a)≤a*rate m d q := by
  have w := P.wide
  apply strips (s:=1) (j:=2) P ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega) (fun x=>P.t x 2)
  · intro x xn t;exact ⟨t.1,((P.good x xn).1 _ (by omega) w).1,t.2⟩
  intro x y xy yn _ _ eq e
  have := except_diff P xy yn e;omega

theorem largeD_le (P : Board z N m d) : count N (largeD P q a)≤a*rate m d q := by
  have w := P.wide
  apply strips (s:=1) (j:=d) P ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega)
    (fun x=>m+1-P.t x d)
  · intro x xn t
    have := ((P.good x xn).1 d (by omega) (by omega)).2
    exact ⟨t.1,by omega,by have := t.2;omega⟩
  intro x y xy yn _ _ eq e
  have := except_diff P xy yn e
  have := ((P.good y yn).1 d (by omega) (by omega)).2
  omega

theorem snug_le (P : Board z N m d) (hs : Index d s)
    (lo : 1≤j) (hi : j<d) (ne : s≠j+1) : count N (snug P s q l j)≤l*rate m d q := by
  apply strips (j:=j+1) P hs ⟨by omega,by omega⟩ ne (fun x=>P.t x (j+1)-P.t x j+1)
  · intro x xn t
    have := mono P xn lo (j:=j+1) (by omega) hi
    exact ⟨t.1,by omega,by have := t.2;omega⟩
  intro x y xy yn _ _ eq e
  have := e j ⟨lo,by omega⟩ (by omega)
  have := except_diff P xy yn e
  have := mono P yn lo (j:=j+1) (by omega) hi
  have := mono P (by omega : x<N) lo (j:=j+1) (by omega) hi
  omega

theorem tight_le (P : Board z N m d) (hs : Index d s) (hi : n+a<d)
    (ne : ∀ j, Index n j → s≠j+a+1) :
    count N (tight P s q l a n)≤n*(l*rate m d q) := by
  apply cnt_family (fun j=>snug P s q l (j+a)) (fun _ _ h=>h)
  intro j hj;have h := ne _ hj;unfold Index at hj
  exact snug_le P hs (by omega) (by omega) h

def Unsafe (P : Board z N m d) (q D g x : Nat) :=
  missing P 1 q (West P g (d-2)) x ∨ missing P d q (East P g (d-2)) x ∨
  small2 P q (D+q+g) x ∨ largeD P q (q+g) x ∨
  tight P 1 q (D+2*g+1) 1 (d-2) x ∨ tight P d q g 0 (d-3) x

def loss (m d q D g : Nat) :=
  2*((d-2)*((cuts m g+1)*rate m d q))+(D+q+g)*rate m d q+(q+g)*rate m d q+
    (d-2)*((D+2*g+1)*rate m d q)+(d-3)*(g*rate m d q)

theorem cnt_or (A B : Nat → Prop) : count N (fun x=>A x ∨ B x)≤count N A+count N B :=
  cnt_union (fun _ _ v=>v)

theorem unsafe_le (P : Board z N m d) (sd : 3≤d) (pg : 0<g) :
    count N (Unsafe P q D g) ≤ loss m d q D g := by
  have a := west_le (q:=q) P pg (Nat.le_refl (d-2))
  have b := east_le (q:=q) P pg (Nat.le_refl (d-2))
  have c := small2_le (a:=D+q+g) (q:=q) P
  have e := largeD_le (a:=q+g) (q:=q) P
  have f := tight_le (s:=1) (a:=1) (q:=q) (l:=D+2*g+1) (n:=d-2) P
    ⟨by omega,by omega⟩ (by omega) (by intro j v;omega)
  have v := tight_le (s:=d) (a:=0) (q:=q) (l:=g) (n:=d-3) P
    ⟨by omega,by omega⟩ (by omega) (by intro j v;unfold Index at v;omega)
  unfold Unsafe
  have co {A B : Nat → Prop} {r t : Nat} (u : count N A≤r) (w : count N B≤t) :
      count N (fun x=>A x ∨ B x)≤r+t :=
    Nat.le_trans (cnt_or A B) (Nat.add_le_add u w)
  have all := co a (co b (co c (co e (co f v))))
  exact Nat.le_trans all (by unfold loss;omega)

end
end PrefixETV.Terminal.Turn.Chord.Many

/- Tracking one-coordinate steps -/
namespace PrefixETV.Terminal.Turn.Chord.Many
noncomputable section
open Classical
variable {z : Sign} {N m q d i j a b c e r s n h l k u v x y p w g : Nat}
variable {X Y T : Row}
variable {H B : Nat} {P : Board z N m d} {W : Nat → Prop}

structure Rail (P : Board z N m d) (g l n : Nat) (R : Row) : Prop where
  valid : ∀ i, i≤n → R i<N
  move : ∀ i, i<n → Axis P g (l-i) (R i) (R (i+1))

namespace Rail
variable {R : Row} (f : Rail P g l n R)
include f

theorem start (hi : i≤n) (hj : Index d j) (h : j≤l-i) : P.t (R i) j=P.t (R 0) j := by
  induction i with
  | zero => rfl
  | succ i ih =>
    unfold Index at hj
    have v := (f.move i hi).2.1 j hj (by omega)
    exact Eq.trans v.symm (ih (by omega) (by omega))

theorem stop (hi : i≤n) (hj : Index d j) (h : l-i<j) : P.t (R i) j=P.t (R n) j := by
  suffices (∀ k, i≤k → k≤n → P.t (R i) j=P.t (R k) j) from this n hi (by omega)
  intro k
  induction k with
  | zero =>
    intro u _;rw [show i=0 by omega]
  | succ k ih =>
    intro u v
    by_cases e : k+1=i
    · rw [e]
    exact Eq.trans (ih (by omega) (by omega)) ((f.move k v).2.1 j hj (by omega))

theorem low (hi : i≤n) (hj : Index d j) : P.t (R i) j≤P.t (R 0) j+g := by
  induction i with
  | zero => omega
  | succ i ih =>
    have v := f.move i hi
    by_cases e : j=l-i
    · have k := f.start (i:=i) (by omega) hj (by omega)
      have b := v.2.2
      rw [←e,k] at b;exact b
    rw [←v.2.1 j hj e]
    exact ih (by omega)

theorem high (hi : i≤n) (hj : Index d j) : P.t (R n) j≤P.t (R i) j+g := by
  suffices (∀ k, i≤k → k≤n → P.t (R k) j≤P.t (R i) j+g) from this n hi (by omega)
  intro k
  induction k with
  | zero =>
    intro u _;rw [show i=0 by omega];omega
  | succ k ih =>
    intro u v
    by_cases e : k+1=i
    · rw [e];omega
    have w := f.move k v
    by_cases eq : j=l-k
    · have u0 := f.start (i:=i) hi hj (by omega)
      have v0 := f.start (i:=k) (by omega) hj (by omega)
      have b := w.2.2
      rw [←eq,v0,←u0] at b;exact b
    rw [←w.2.1 j hj eq]
    exact ih (by omega) (by omega)

theorem ink (hi : i<n) (hj : Index d (l-i)) :
    P.t (R 0) (l-i)≤P.u (R i) (R (i+1)) ∧ P.u (R i) (R (i+1))<P.t (R n) (l-i) ∧
    P.t (R n) (l-i)≤P.t (R 0) (l-i)+g := by
  have v := f.move i hi
  have a := except_diff P v.1 (f.valid (i+1) hi) v.2.1
  have b := v.2.2
  have j := hj.1
  rw [f.start (i:=i) (by omega) hj (by omega),f.stop hi hj (by omega)] at a b
  exact ⟨a.2.1,a.2.2,b⟩

theorem passage (sz : n≤l) (sm : l≤d)
    (room : ∀ i, i+1<n → P.t (R n) (l-(i+1))≤P.t (R 0) (l-i)) : Passage P n R := by
  refine ⟨f.valid,fun i h=>(f.move i h).1,?_⟩
  intro i h
  have a := f.ink (i:=i) (by omega) ⟨by omega,by omega⟩
  have b := f.ink h ⟨by omega,by omega⟩
  exact Nat.le_trans (Nat.le_of_lt b.2.1) (Nat.le_trans (room i h) a.1)

end Rail

end
end PrefixETV.Terminal.Turn.Chord.Many

/- Comparing the two chains -/
namespace PrefixETV.Terminal.Turn.Chord.Many
noncomputable section
open Classical
variable {z : Sign} {N m q d i j a b c e r s n h l k u v x y p w g : Nat}
variable {X Y T : Row}
variable {H B : Nat} {P : Board z N m d} {W : Nat → Prop}

variable {R S : Row} {D : Nat}

structure Margins (P : Board z N m d) (q D g x y : Nat) : Prop where
  src : P.t x 1≤q
  dst : m-q<P.t y d
  close : Close d D (P.t x) (P.t y)
  low : D+q+g<P.t x 2
  high : P.t x d+(q+g)≤m
  left : ∀ j, 2≤j → j<d → P.t x j+(D+2*g)<P.t x (j+1)
  right : ∀ j, 1≤j → j<d-2 → P.t y j+g≤P.t y (j+1)

theorem margins (sd : 3≤d) (_xn : x<N) (_yn : y<N)
    (wx : ¬Unsafe P q D g x) (wy : ¬Unsafe P q D g y)
    (a : P.t x 1≤q) (b : m-q<P.t y d) (e : Close d D (P.t x) (P.t y)) :
    Margins P q D g x y ∧ West P g (d-2) x ∧ East P g (d-2) y := by
  have h : face P 1 x≤q := by simpa [face] using a
  have u : face P d y≤q := by rw [face,if_neg (by omega)];omega
  have w : West P g (d-2) x := Classical.byContradiction
    (fun ng=>wx (Or.inl ⟨h,ng⟩))
  have t : East P g (d-2) y := Classical.byContradiction
    (fun ng=>wy (Or.inr (Or.inl ⟨u,ng⟩)))
  refine ⟨⟨a,b,e,?_,?_,?_,?_⟩,w,t⟩
  · exact Nat.lt_of_not_ge fun z=>wx (Or.inr (Or.inr (Or.inl ⟨h,z⟩)))
  · exact Nat.le_of_not_lt fun z=>wx (Or.inr (Or.inr (Or.inr (Or.inl ⟨h,z⟩))))
  · intro j p l
    apply Nat.lt_of_not_ge;intro z
    apply wx;right;right;right;right;left
    refine ⟨j-1,⟨by omega,by omega⟩,h,?_⟩
    rw [show j-1+1=j by omega];omega
  intro j p l
  apply Nat.le_of_not_lt;intro z
  apply wy;right;right;right;right;right
  exact ⟨j,⟨p,by omega⟩,u,z⟩

theorem order_rows (P : Board z N m d) (xn : x<N) (yn : y<N)
    (le : ∀ j, Index d j → P.t x j<P.t y j) : x<y := by
  rcases Nat.lt_trichotomy x y with h|h|h
  · exact h
  · subst y
    have := le 1 ⟨by omega,by have := P.wide;omega⟩;omega
  have := le _ (P.gc h xn)
  have := P.step h xn;omega

theorem ordered (sd : 3≤d) (a : Rail P g d (d-2) R) (b : Rail P g (d-2) (d-2) S)
    (h : Margins P q D g (R 0) (S (d-2))) (p : i≤d-2) (r : j≤d-2) : R i<S j := by
  apply order_rows P (a.valid _ p) (b.valid _ r)
  intro k hk
  have x := a.low p hk
  have y := b.high r hk
  by_cases t : k=1
  · subst k
    have v := a.start p hk (by omega)
    have e := h.close 1 ⟨by omega,by omega⟩
    rw [show 1+1=2 from rfl] at e
    have := h.low
    have := h.src
    omega
  by_cases u : k=d
  · subst k
    have v := b.stop r hk (by omega)
    have := h.high
    have := h.dst
    omega
  unfold Index at hk
  have l := h.left k (by omega) (by omega)
  have e := h.close k ⟨by omega,by omega⟩
  omega

theorem paired (sd : 3≤d) (a : Rail P g d (d-2) R) (b : Rail P g (d-2) (d-2) S)
    (h : Margins P q D g (R 0) (S (d-2))) : Paired P (d-2) R S := by
  refine ⟨a.passage (by omega) (by omega) ?_,b.passage (by omega) (by omega) ?_,
    fun _ _ p r=>ordered sd a b h p r,?_⟩
  · intro i w
    have u := h.left (d-(i+1)) (by omega) (by omega)
    rw [show d-(i+1)+1=d-i by omega] at u
    have := a.low (Nat.le_refl _) (j:=d-(i+1)) ⟨by omega,by omega⟩
    omega
  · intro i w
    have u := h.right (d-2-(i+1)) (by omega) (by omega)
    rw [show d-2-(i+1)+1=d-2-i by omega] at u
    have := b.high (i:=0) (by omega) (j:=d-2-i) ⟨by omega,by omega⟩
    omega
  intro i w
  have a1 := a.ink w ⟨by omega,by omega⟩
  have b1 := b.ink w ⟨by omega,by omega⟩
  have u := h.left (d-2-i+1) (by omega) (by omega)
  rw [show d-2-i+1+1=d-i by omega] at u
  have := h.close (d-2-i) ⟨by omega,by omega⟩
  omega

end
end PrefixETV.Terminal.Turn.Chord.Many

/- The finite bound -/
namespace PrefixETV.Terminal.Turn.Chord.Many
noncomputable section
open Classical
variable {z : Sign} {N m q d i j a b c e r s n h l k u v x y p w g : Nat}
variable {X Y T : Row}
variable {H B : Nat} {P : Board z N m d} {W : Nat → Prop}

theorem joined (P : Board z N m d) (four : Four z N) (sd : 3≤d) (xn : x<N) (yn : y<N)
    (wx : ¬Unsafe P q k g x) (wy : ¬Unsafe P q k g y)
    (a : P.t x 1≤q) (b : m-q<P.t y d) (e : Close d k (P.t x) (P.t y)) :
    ∃ f u, Walk (flip z) x f u y (d-1) := by
  obtain ⟨h,⟨R,r,v,w⟩,⟨S,s,o,p⟩⟩ := margins sd xn yn wx wy a b e
  have f : Rail P g d (d-2) R := ⟨v,by rwa [show d-2+2=d by omega] at w⟩
  have t : Rail P g (d-2) (d-2) S := ⟨o,p⟩
  subst x;subst y
  rw [show d-1=d-2+1 by omega]
  exact splice four (paired sd f t h)

theorem count_via_board (four : Four z N) (up : Rise P) (sd : 3≤d) (qm : q<m)
    (h : 0<H) (pg : 0<g) (sep : Separate z N (m-q) (d-1)) :
    N≤box d (m-q)+loss m d q (radius m d q H) g := by
  let U := Unsafe P q (radius m d q H) g
  let V := fun x=>¬U x
  have a : count N U≤loss m d q (radius m d q H) g := unsafe_le P sd pg
  have b : count N V≤box d (m-q) := by
    apply Nat.le_of_not_lt;intro v
    obtain ⟨x,y,_,_,xn,yn,wx,wy,w,s,t,k⟩ := matched four up h qm v
    obtain ⟨_,_,u⟩ := joined P four sd xn yn wx wy s t k
    exact sep w u yn
  have c : count N (fun _=>True)≤count N V+count N U :=
    cnt_union fun x _ _=>Classical.em (U x) |>.symm
  rw [cnt_all] at c;omega

theorem loss_eq (_sd : 3≤d) :
    loss m d q k g =
    (k+q+g+(q+g)+(d-2)*(k+2*g+1)+(d-3)*g+2*(d-2)*(cuts m g+1))*rate m d q := by
  unfold loss
  simp only [Nat.add_mul,Nat.mul_assoc]
  ac_rfl

theorem loss_simple (sd : 3≤d) :
    loss m d q k g =
    ((d-1)*k+(3*d-5)*g+2*q+(d-2)+2*(d-2)*(cuts m g+1))*rate m d q := by
  rw [loss_eq sd,show d-1=d-2+1 by omega,show 3*d-5=2+(d-2)*2+(d-3) by omega]
  congr 1
  rw [Nat.succ_mul (d-2) k,Nat.add_mul (2+(d-2)*2) (d-3) g,Nat.add_mul 2 ((d-2)*2) g,Nat.mul_add (d-2),Nat.mul_add (d-2),
    Nat.mul_one,Nat.mul_assoc (d-2) 2 g]
  omega

def err (m d q H g : Nat) :=
    ((d-1)*radius m d q H+(3*d-5)*g+2*q+(d-2)+2*(d-2)*(cuts m g+1))*
      (q*choose (m+d-3) (d-2))

theorem multi_shift (four : Four z N) (sm : 3≤m) (sd : 3≤d) (qm : q<m)
    (h : 0<H) (pg : 0<g) (cup : Short z 0 N (m-1)) (cap : Short (flip z) 0 N d)
    (sep : Separate z N (m-q) (d-1)) : N≤choose (m-q+d-1) d+err m d q H g := by
  have up : Rise (make four sm (by omega : 2≤d) cup cap) := by
    intro x y w xy yw wn le
    exact step_rev (range_rank (by omega : 1≤d)) (growth_rank (four_flip four) (by omega) cap)
      xy yw wn le
  have b := count_via_board four up sd qm h pg sep
  rw [box_val _ _ (by omega),show d+(m-q)-1=m-q+d-1 by omega,loss_simple sd] at b
  unfold rate at b
  rw [box_val _ _ (by omega),show d-2+m-1=m+d-3 by omega] at b
  exact b

#print axioms multi_shift

end
end PrefixETV.Terminal.Turn.Chord.Many

