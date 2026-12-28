import Std
/-!
# A transversal for cyclic words and maximum convex polygons
Lean 4.24.0, Std only. See 最大多边形的截集.md.
EdgeCover.hit proves the 4 M (M-1)/D² bound from rotation and exchange of
directed segments. Levels start at zero. Pairs are counted in both orders.
EdgeCover.polygon_count applies it to words of expanded lengths.
EdgeCover.half checks the superlinear range for retaining half the points.
The geometric exchange, expansion of each directed edge to an ordered block,
and the conversion of chosen symbols to endpoints are in the accompanying text.
-/


namespace EdgeCover
noncomputable section
open Classical

variable {α : Type} {F : List α → Prop} {D i j l : Nat}
variable {a x y : α} {p q r s t u : List α}

/-- Rotations and directed exchanges, with a lower bound on the length. -/
structure Exchange (F : List α → Prop) (D : Nat) : Prop where
  long : ∀ {w}, F w → D ≤ w.length
  unique : ∀ {w}, F w → w.Nodup
  rotate : ∀ {p q}, F (p ++ q) → F (q ++ p)
  change : ∀ {x y p q r s t}, x ≠ y →
    F (p ++ x :: (q ++ y :: r)) → F (x :: (s ++ y :: t)) →
    F (p ++ x :: (s ++ y :: r))

def Through (F : List α → Prop) (a : α) (w : List α) := F w ∧ w.head? = some a

def Seen (F : List α → Prop) (a x : α) (n : Nat) :=
  ∃ p r : List α, Through F a (p ++ x :: r) ∧ p.length = n

def Active (F : List α → Prop) (a x : α) := ∃ n, Seen F a x n

theorem leastNat {P : Nat → Prop} (ok : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n,h⟩ := ok
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases k : ∃ m, P m ∧ m < n
    · obtain ⟨m,hm,lt⟩ := k
      exact ih m lt hm
    exact ⟨n,h,fun m hm => Nat.le_of_not_lt fun lt => k ⟨m,hm,lt⟩⟩

def level (F : List α → Prop) (D : Nat) (a x : α) :=
  if h : Active F a x then (leastNat h).choose else D

theorem level_min (D : Nat) (h : Through F a (p ++ x :: r)) :
    level F D a x ≤ p.length := by
  have ac : Active F a x := ⟨_,p,r,h,rfl⟩
  rw [level, dif_pos ac]
  exact (leastNat ac).choose_spec.2 _ ⟨p,r,h,rfl⟩

theorem level_spec (h : Active F a x) (D : Nat) : Seen F a x (level F D a x) := by
  rw [level, dif_pos h]
  exact (leastNat h).choose_spec.1

theorem level_real (h : level F D a x < D) : Seen F a x (level F D a x) := by
  by_cases ac : Active F a x
  · exact level_spec ac D
  rw [level, dif_neg ac] at h
  omega

theorem root_zero (D : Nat) (h : F (a::t)) : level F D a a = 0 := by
  have e := level_min (p:=[]) (x:=a) D (a:=a) (r:=t) ⟨h,rfl⟩
  simpa using e

theorem earlier (h : Exchange F D) (H : Through F a (p ++ x :: r))
    (K : Through F a (q ++ x :: t)) : Through F a (q ++ x :: r) := by
  cases p with
  | nil =>
    have eq : x = a := by simpa using H.2
    subst x
    cases q with
    | nil => exact H
    | cons b u =>
      have e : b=a := by simpa using K.2
      subst b
      have v := h.unique K.1
      simp at v
  | cons b u =>
    have e : b=a := by simpa using H.2
    subst b
    have ne : a ≠ x := by
      intro ex
      subst x
      have v := h.unique H.1
      simp at v
    cases q with
    | nil => exact False.elim (ne (by simpa using K.2.symm))
    | cons b v =>
      have e : b=a := by simpa using K.2
      subst b
      exact ⟨h.change (p:=[]) (q:=u) (s:=v) ne H.1 K.1, rfl⟩

theorem shortest (h : Exchange F D) (H : Through F a (p ++ x :: r)) :
    ∃ q : List α, Through F a (q ++ x :: r) ∧ q.length = level F D a x := by
  obtain ⟨q,t,K,eq⟩ := level_spec (a:=a) (x:=x) (F:=F) ⟨_,p,r,H,rfl⟩ D
  exact ⟨q,earlier h H K,eq⟩

theorem step (h : Exchange F D) (H : Through F a (p ++ x :: y :: r)) :
    level F D a y ≤ level F D a x + 1 := by
  obtain ⟨q,K,e⟩ := shortest h H
  have H' : Through F a ((q ++ [x]) ++ y :: r) := by simpa using K
  simpa [e] using level_min D H'

theorem finish (h : Exchange F D) (H : Through F a (p ++ [x])) :
    D ≤ level F D a x + 1 := by
  obtain ⟨q,K,e⟩ := shortest h (r:=[]) H
  simpa [e] using h.long K.1

end
end EdgeCover


namespace EdgeCover
noncomputable section
open Classical

variable {α : Type} {F : List α → Prop} {D i j l : Nat}
variable {a x y : α} {p q r s t u : List α}

def Before (F : List α → Prop) (a x y : α) :=
  ∃ p q r, Through F a (p ++ x :: (q ++ y :: r))

def Both (F : List α → Prop) (x y : α) :=
  x ≠ y ∧ ∃ w, F w ∧ x ∈ w ∧ y ∈ w

theorem Before.both (o : Before F a x y) (ne : x ≠ y) : Both F x y := by
  obtain ⟨p,q,r,h⟩ := o
  exact ⟨ne,_,h.1,by simp,by simp⟩

theorem Both.rev (h : Both F x y) : Both F y x := by
  obtain ⟨ne,w,b,c,d⟩ := h
  exact ⟨Ne.symm ne,w,b,d,c⟩

theorem Both.openUp (h : Exchange F D) (b : Both F x y) :
    ∃ q r : List α, F (x :: (q ++ y :: r)) := by
  obtain ⟨ne,w,fw,xx,yy⟩ := b
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp xx
  have z : y ∈ t ++ s := by
    simp at yy
    simp
    grind
  obtain ⟨u,v,e⟩ := List.mem_iff_append.mp z
  exact ⟨u,v,by rw [←e]; exact h.rotate fw⟩

theorem climb (h : Exchange F D) (H : Through F a (p ++ x :: t))
    (low : level F D a x < i) (hi : i < D) :
    ∃ q y r, t = q ++ y :: r ∧ level F D a y = i := by
  induction t generalizing p x with
  | nil =>
    have e := finish h H
    omega
  | cons z t ih =>
    have byone := step h H
    by_cases eq : level F D a z = i
    · exact ⟨[],z,t,rfl,eq⟩
    have K : Through F a ((p++[x]) ++ z :: t) := by simpa using H
    obtain ⟨q,y,r,e,j⟩ := ih K (by omega)
    exact ⟨z::q,y,r,by simp [e],j⟩

theorem cross (h : Exchange F D) (H : Through F a (p ++ x :: (q ++ y :: r)))
    (low : level F D a x < i) (high : i < level F D a y) :
    ∃ z ∈ q, level F D a z = i := by
  induction q generalizing p x with
  | nil =>
    have k := step h (r:=r) (y:=y) H
    omega
  | cons z q ih =>
    have byone := step h H
    by_cases eq : level F D a z = i
    · exact ⟨z,by simp,eq⟩
    have K : Through F a ((p++[x]) ++ z :: (q ++ y :: r)) := by simpa using H
    obtain ⟨v,m,l⟩ := ih K (by omega)
    exact ⟨v,by simp [m],l⟩

theorem higher (h : Exchange F D) (lo : level F D a x < i) (hi : i < D) :
    ∃ y, Before F a x y ∧ level F D a y = i := by
  obtain ⟨p,t,H,_⟩ := level_real (Nat.lt_trans lo hi)
  obtain ⟨q,y,r,e,j⟩ := climb h H lo hi
  subst t
  exact ⟨y,⟨p,q,r,H⟩,j⟩

theorem lower (h : Exchange F D) (lo : i < level F D a x) (hi : level F D a x < D) :
    ∃ y, Before F a y x ∧ level F D a y = i := by
  obtain ⟨p,t,H,l⟩ := level_real hi
  cases p with
  | nil => simp at l; omega
  | cons b q =>
    have e : b=a := by simpa using H.2
    subst b
    have z : level F D a a = 0 := root_zero D H.1
    by_cases eq : i=0
    · exact ⟨a,⟨[],q,t,H⟩,by omega⟩
    obtain ⟨y,m,j⟩ := cross h (p:=[]) (x:=a) (q:=q) (r:=t) H (by omega) lo
    obtain ⟨r,s,rfl⟩ := List.mem_iff_append.mp m
    exact ⟨y,⟨a::r,s,t,by simpa using H⟩,j⟩

def Avoid (F : List α → Prop) (D : Nat) (a : α) (l : Nat) (w : List α) :=
  F w ∧ ∀ x ∈ w, level F D a x ≠ l

theorem killed (h : Exchange F D) (o : Before F a x y)
    (lt : level F D a x < level F D a y)
    (i : level F D a x ≤ l) (j : l ≤ level F D a y) :
    ¬Both (Avoid F D a l) x y := by
  rintro ⟨ne,w,⟨fw,miss⟩,xx,yy⟩
  have lo : level F D a x < l := by have := miss x xx; omega
  have hi : l < level F D a y := by have := miss y yy; omega
  obtain ⟨p,q,r,H⟩ := o
  obtain ⟨s,t,ww⟩ := List.mem_iff_append.mp xx
  subst w
  have m : y ∈ t ++ s := by simp at yy; simp; grind
  obtain ⟨v,u,e⟩ := List.mem_iff_append.mp m
  have K : F (x :: (v ++ y :: u)) := by rw [←e]; exact h.rotate fw
  have R : Through F a (p ++ x :: (v ++ y :: r)) := by
    refine ⟨h.change ne H.1 K,?_⟩
    cases p <;> exact H.2
  obtain ⟨z,mem,lev⟩ := cross h R lo hi
  have mem' : z ∈ t ++ s := by simp [e,mem]
  exact miss z (by simp at mem' ⊢; grind) lev

end
end EdgeCover


namespace EdgeCover
noncomputable section
open Classical
variable {α β : Type}

def tally : List α → (α → Nat) → Nat
| [], _ => 0
| x::L, f => f x + tally L f

theorem tal_plus (L : List α) (f g : α → Nat) :
    tally L (fun x => f x + g x) = tally L f + tally L g := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [tally,ih]; omega

theorem tal_const (L : List α) (n : Nat) :
    tally L (fun _ => n) = L.length * n := by
  induction L with
  | nil => simp [tally]
  | cons x L ih => simp [tally,ih,Nat.add_mul,Nat.add_comm]

theorem tal_zero (L : List α) : tally L (fun _ => 0) = 0 := by simp [tal_const]

theorem tal_mul (n : Nat) (L : List α) (f : α → Nat) :
    tally L (fun x => n * f x) = n * tally L f := by
  induction L with
  | nil => simp [tally]
  | cons x L ih => simp [tally,ih,Nat.mul_add]

theorem tal_app (A B : List α) (f : α → Nat) :
    tally (A++B) f = tally A f + tally B f := by
  induction A with
  | nil => simp [tally]
  | cons x A h => simp [tally,h,Nat.add_assoc]

theorem tal_le (L : List α) {f g : α → Nat}
    (p : ∀ x ∈ L, f x ≤ g x) : tally L f ≤ tally L g := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons x L ih =>
    exact Nat.add_le_add (p _ (by simp)) (ih fun y hy => p y (by simp [hy]))

theorem tal_eq (L : List α) {f g : α → Nat}
    (p : ∀ x ∈ L, f x = g x) : tally L f = tally L g :=
  Nat.le_antisymm (tal_le L fun x hx => Nat.le_of_eq (p x hx))
    (tal_le L fun x hx => Nat.le_of_eq (p x hx).symm)

theorem tal_swap (L : List α) (K : List β) (f : α → β → Nat) :
    tally L (fun x => tally K (f x)) =
    tally K (fun y => tally L (fun x => f x y)) := by
  induction L with
  | nil => simp only [tally,tal_zero]
  | cons x L ih =>
    simp only [tally]
    rw [ih,tal_plus]

theorem tal_hit {x : α} {L : List α} (f : α → Nat)
    (m : x ∈ L) : f x ≤ tally L f := by
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp m
  rw [tal_app,tally]
  omega

theorem tal_pick {L : List α} {f g : α → Nat}
    (ne : L ≠ []) (bound : tally L f ≤ tally L g) : ∃ x ∈ L, f x ≤ g x := by
  apply Classical.byContradiction
  intro h
  have p : ∀ x ∈ L, g x+1 ≤ f x :=
    fun x m => Nat.lt_of_not_le fun l => h ⟨x,m,l⟩
  have e := tal_le L (f:=fun x => g x+1) (g:=f) p
  rw [tal_plus,tal_const,Nat.mul_one] at e
  have := List.length_pos_iff.mpr ne
  omega

def mark (P : Prop) : Nat := if P then 1 else 0

@[simp] theorem mark_true {P : Prop} (h : P) : mark P = 1 := if_pos h
@[simp] theorem mark_false {P : Prop} (h : ¬P) : mark P = 0 := if_neg h

theorem mark_mono {P Q : Prop} (h : P → Q) : mark P ≤ mark Q := by
  unfold mark; split <;> split <;> grind

theorem mark_sub {P Q : Prop} (h : Q → P) : mark (P ∧ ¬Q) + mark Q = mark P := by
  unfold mark; split <;> split <;> split <;> grind

theorem tal_filter (L : List α) (p : α → Prop) :
    tally L (fun x => mark (p x)) = (L.filter fun x => decide (p x)).length := by
  induction L with
  | nil => rfl
  | cons x L ih => by_cases h : p x <;> simp [tally,h,ih,mark,Nat.add_comm] at *

theorem tal_label (L : List α) (nd : L.Nodup) (x : α) :
    tally L (fun y => mark (y=x)) = mark (x∈L) := by
  induction L with
  | nil => simp [tally,mark]
  | cons y L ih =>
    obtain ⟨h,j⟩ := List.nodup_cons.mp nd
    rw [tally, ih j]
    by_cases e : y=x
    · subst y; simp [mark,h]
    simp [mark,e,Ne.symm e]

theorem tal_small (L : List α) (f : α → Nat) (g : α → Nat)
    (e : ∀ x ∈ L, f x ≤ g x) (h : ∃ x ∈ L, f x < g x) :
    tally L f < tally L g := by
  obtain ⟨x,m,p⟩ := h
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp m
  have a := tal_le u (f:=f) (g:=g) (fun y hy => e y (by simp [hy]))
  have b := tal_le v (f:=f) (g:=g) (fun y hy => e y (by simp [hy]))
  rw [tal_app,tal_app,tally,tally]
  omega

end
end EdgeCover


namespace EdgeCover
noncomputable section
open Classical

def span (i j l : Nat) := (i<j ∧ i≤l ∧ l≤j) ∨ (j<i ∧ j≤l ∧ l≤i)

def weight (i j : Nat) := if i=j then 0 else (i-j)+(j-i)+1

theorem total_span (D i j : Nat) (hi : i<D) (hj : j<D) :
    tally (List.range D) (fun l => mark (span i j l)) = weight i j := by
  have interval (a b : Nat) (ab : a<b) (top : b<D) :
      tally (List.range D) (fun l => mark (a≤l ∧ l≤b)) = b-a+1 := by
    have terms (c : Nat) (hc : c≤D) :
        tally (List.range D) (fun l => mark (l<c)) = c := by
      clear hi hj ab top
      induction D with
      | zero => simp [tally]; omega
      | succ n ih =>
        by_cases low : c ≤ n
        · rw [List.range_succ,tal_app,ih low]
          simp [tally,mark]; omega
        have eq : c=n+1 := by omega
        have hh : tally (List.range (n+1)) (fun l => mark (l<c)) =
            tally (List.range (n+1)) (fun _ => 1) := by
          exact tal_eq _ fun x hx => mark_true (by simp at hx; omega)
        rw [hh,tal_const,List.length_range]; omega
    have eq : tally (List.range D) (fun l => mark (a≤l ∧ l≤b)+mark (l<a)) =
        tally (List.range D) (fun l => mark (l<b+1)) := by
      apply tal_eq
      intro x _
      unfold mark
      split <;> split <;> split <;> omega
    rw [tal_plus,terms a (by omega),terms (b+1) (by omega)] at eq
    omega
  by_cases e : i=j
  · subst j; simp [span,weight,mark,tal_zero]
  by_cases h : i<j
  · simpa [span,h,show ¬j<i by omega,weight,e,show i-j=0 by omega] using interval i j h hj
  simpa [span,h,show j<i by omega,weight,e,show j-i=0 by omega] using interval j i (by omega) hi

theorem weight_eq (u v : Nat) :
    2 * tally (List.range (u+1+v)) (weight u) = u*u+v*v+3*(u+v) := by
  induction v with
  | zero =>
    have low (n : Nat) : 2*tally (List.range n) (fun j => (n-j)+1) = n*n+3*n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have eq : tally (List.range n) (fun j => n+1-j+1) =
            tally (List.range n) (fun j => (n-j+1)+1) :=
          tal_eq _ fun j hj => by simp at hj; omega
        rw [List.range_succ,tal_app,eq,tal_plus,tal_const,List.length_range]
        simp only [tally,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at *
        omega
    have eq : tally (List.range u) (weight u) =
        tally (List.range u) (fun j => u-j+1) := by
      apply tal_eq
      intro j hj
      simp at hj
      unfold weight
      split <;> omega
    rw [Nat.add_zero,List.range_succ,tal_app,eq]
    simpa [tally,weight] using low u
  | succ v ih =>
    rw [← Nat.add_assoc,List.range_succ,tal_app]
    have e : weight u (u+1+v) = v+2 := by unfold weight; split <;> omega
    simp only [tally,e,Nat.add_zero,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at *
    omega

theorem row_bound (D i : Nat) (d2 : 2≤D) (lt : i<D) :
    D*D ≤ 4*tally (List.range D) (fun l =>
      tally (List.range D) (fun j => mark (span i j l))) := by
  rw [tal_swap]
  have re : tally (List.range D) (fun j => tally (List.range D)
      (fun l => mark (span i j l))) = tally (List.range D) (weight i) := by
    exact tal_eq _ fun j hj => total_span D i j lt (List.mem_range.mp hj)
  rw [re]
  let v := D-i-1
  have e : i+1+v=D := by dsimp [v]; omega
  have h := weight_eq i v
  rw [e] at h
  have sq : 2*(i*v) ≤ i*i+v*v := by
    by_cases low : i≤v
    · have z := Nat.mul_le_mul_left (v-i) low
      rw [Nat.sub_mul v i i,Nat.sub_mul v i v,Nat.mul_comm v i] at z
      have t := Nat.mul_le_mul_left i low
      have y := Nat.mul_le_mul_right v low
      omega
    have z := Nat.mul_le_mul_left (i-v) (show v≤i by omega)
    rw [Nat.sub_mul i v v,Nat.sub_mul i v i,Nat.mul_comm v i] at z
    have t := Nat.mul_le_mul_left i (show v≤i by omega)
    have y := Nat.mul_le_mul_right v (show v≤i by omega)
    omega
  have prod : D*D = i*i+v*v+2*(i*v)+2*(i+v)+1 := by
    rw [←e]
    simp only [Nat.add_mul, Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_comm v i]
    omega
  omega

end
end EdgeCover


namespace EdgeCover
noncomputable section
open Classical

variable {α : Type} {F : List α → Prop} {D i j l : Nat} {a x y : α}
variable {A : List α}

def InList (F : List α → Prop) (A : List α) :=
  ∀ ⦃w⦄, F w → ∀ x ∈ w, x ∈ A

def lost (F : List α → Prop) (D : Nat) (a : α) (l : Nat) (x y : α) :=
  mark (Both F x y ∧ ¬Both (Avoid F D a l) x y)

theorem witness (h : Exchange F D) (ok : InList F A)
    (hi : level F D a x < D) (hj : j < D) (z : span (level F D a x) j l) :
    ∃ y ∈ A, level F D a y = j ∧ lost F D a l x y = 1 := by
  rcases z with ⟨p,q,r⟩|⟨p,q,r⟩
  · obtain ⟨y,o,e⟩ := higher h p hj
    subst j
    have b := o.both (fun eq => by rw [eq] at p; omega)
    have m : y∈A := by
      obtain ⟨w,H,_,H'⟩ := b.2
      exact ok H y H'
    exact ⟨y,m,rfl,mark_true ⟨b,killed h o p q r⟩⟩
  obtain ⟨y,o,e⟩ := lower h p hi
  subst j
  have b := o.both (fun eq => by rw [eq] at p; omega)
  have m : y∈A := by
    obtain ⟨w,H,H',_⟩ := b.2
    exact ok H y H'
  exact ⟨y,m,rfl,mark_true ⟨b.rev,fun c => killed h o p q r c.rev⟩⟩

theorem one_layer (h : Exchange F D) (ok : InList F A)
    (hi : level F D a x < D) (l : Nat) :
    tally (List.range D) (fun j => mark (span (level F D a x) j l)) ≤
      tally A (lost F D a l x) := by
  let f := fun (j : Nat) (y : α) => mark (j=level F D a y) * lost F D a l x y
  have u : tally (List.range D) (fun j => mark (span (level F D a x) j l)) ≤
      tally (List.range D) (fun j => tally A (f j)) := by
    apply tal_le
    intro j mj
    by_cases s : span (level F D a x) j l
    · obtain ⟨y,m,e,r⟩ := witness h ok hi (List.mem_range.mp mj) s
      have q := tal_hit (f j) m
      simpa [s,f,e,r] using q
    simp [s]
  rw [tal_swap] at u
  refine Nat.le_trans u (tal_le _ ?_)
  intro y _
  dsimp [f]
  simp only [Nat.mul_comm _ (lost F D a l x y),tal_mul,
    tal_label (List.range D) List.nodup_range]
  unfold mark
  split <;> simp

theorem row (h : Exchange F D) (ok : InList F A) (d2 : 2≤D) (a x : α) :
    D*D * tally (List.range D) (fun l => mark (l=level F D a x)) ≤
      4 * tally (List.range D) (fun l => tally A (lost F D a l x)) := by
  rw [tal_label _ List.nodup_range, List.mem_range]
  by_cases hi : level F D a x < D
  · rw [mark_true hi,Nat.mul_one]
    exact Nat.le_trans (row_bound _ _ d2 hi)
      (Nat.mul_le_mul_left 4 (tal_le _ (fun l _ => one_layer h ok hi l)))
  simp [hi]

def pairs (A : List α) (F : List α → Prop) :=
  tally A (fun x => tally A (fun y => mark (Both F x y)))

def spent (A : List α) (F : List α → Prop) (D : Nat) (a : α) (l : Nat) :=
  tally A (fun x => tally A (lost F D a l x))

def price (A : List α) (F : List α → Prop) (D : Nat) (a : α) (l : Nat) :=
  tally A (fun x => mark (l=level F D a x))

theorem exists_layer (h : Exchange F D) (ok : InList F A) (d2 : 2≤D) (a : α) :
    ∃ l ∈ List.range D, D*D * price A F D a l ≤ 4 * spent A F D a l := by
  have e := tal_le A (fun x _ => row h ok d2 a x)
  rw [tal_mul,tal_mul,tal_swap,tal_swap (f:=fun x l => tally A (lost F D a l x))] at e
  apply tal_pick (f:=fun l => D*D * price A F D a l)
    (g:=fun l => 4*spent A F D a l)
  · have t : 0 < (List.range D).length := by simp; omega
    exact List.length_pos_iff.mp t
  rw [tal_mul,tal_mul]
  exact e

theorem balance (A : List α) (F : List α → Prop) (D : Nat) (a : α) (l : Nat) :
    spent A F D a l + pairs A (Avoid F D a l) = pairs A F := by
  unfold pairs spent
  rw [←tal_plus]
  apply tal_eq
  intro x _
  rw [←tal_plus]
  apply tal_eq
  intro y _
  apply mark_sub
  rintro ⟨ne,w,b,c,d⟩
  exact ⟨ne,w,b.1,c,d⟩

end
end EdgeCover


namespace EdgeCover
noncomputable section
open Classical

variable {α : Type} {F : List α → Prop} {D : Nat} {a x : α}
variable {A w : List α}

theorem retain (h : Exchange F D) (a : α) (l : Nat) : Exchange (Avoid F D a l) D := by
  constructor
  · exact fun b => h.long b.1
  · exact fun b => h.unique b.1
  · intro p q b
    refine ⟨h.rotate b.1,fun v m => b.2 v ?_⟩
    simp at m ⊢; grind
  · intro x y p q r s t ne b c
    refine ⟨h.change ne b.1 c.1,fun v m => ?_⟩
    have i := b.2 v
    have j := c.2 v
    simp at i j m
    grind

theorem price_pos (h : Exchange F D) (ok : InList F A)
    (root : F (a::w)) {l : Nat} (hl : l < D) : 1 ≤ price A F D a l := by
  have m := root_zero D root
  have v : ∃ x ∈ A, level F D a x=l := by
    by_cases z : l=0
    · exact ⟨a,ok root _ (by simp),by omega⟩
    obtain ⟨x,B,j⟩ := higher h (show level F D a a < l by omega) hl
    obtain ⟨p,q,r,H⟩ := B
    exact ⟨x,ok H.1 _ (by simp),j⟩
  obtain ⟨x,t,u⟩ := v
  have y := tal_hit (fun x => mark (l=level F D a x)) t
  dsimp only at y
  rw [mark_true u.symm] at y
  exact y

def Hits (F : List α → Prop) (S : List α) := ∀ ⦃w⦄, F w → ∃ x ∈ w, x ∈ S

theorem eliminate (A : List α) (D : Nat) (d2 : 2≤D) (F : List α → Prop)
    (h : Exchange F D) (ok : InList F A) :
    ∃ S : List α, Hits F S ∧ D*D*S.length ≤ 4*pairs A F := by
  suffices step : ∀ b : Nat, ∀ G : List α → Prop, Exchange G D → InList G A →
      pairs A G = b → ∃ S : List α, Hits G S ∧ D*D*S.length ≤ 4*b by
    exact step _ F h ok rfl
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro G ex listed eq
    by_cases live : ∃ w, G w
    · obtain ⟨w,gw⟩ := live
      cases w with
      | nil =>
        have := ex.long gw
        simp at this; omega
      | cons a w =>
        obtain ⟨l,mem,cut⟩ := exists_layer ex listed d2 a
        have pos := price_pos ex listed gw (List.mem_range.mp mem)
        have bd : 0 < D*D*price A G D a l :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) pos
        have bal := balance A G D a l
        have drop : pairs A (Avoid G D a l) < b := by omega
        obtain ⟨S,T,sz⟩ := ih _ drop (Avoid G D a l) (retain ex a l)
          (fun _ c => listed c.1) rfl
        let U := A.filter (fun x => @decide (l=level G D a x) (Classical.propDecidable _))
        refine ⟨U++S,?_,?_⟩
        · intro r H
          by_cases m : ∃ x ∈ r, level G D a x=l
          · obtain ⟨x,hx,le⟩ := m
            have ux : x ∈ U := List.mem_filter.mpr ⟨listed H x hx, by simp [le]⟩
            exact ⟨x,hx,List.mem_append.mpr (Or.inl ux)⟩
          obtain ⟨x,hx,sx⟩ := T (w:=r) ⟨H,fun y hy e => m ⟨y,hy,e⟩⟩
          exact ⟨x,hx,List.mem_append.mpr (Or.inr sx)⟩
        · have pu : U.length = price A G D a l := (tal_filter A (fun x => l=level G D a x)).symm
          rw [List.length_append,Nat.mul_add,pu]
          omega
    exact ⟨[],fun _ H => False.elim (live ⟨_,H⟩),by simp⟩

theorem pair_upper (A : List α) (F : List α → Prop) :
    pairs A F ≤ A.length*(A.length-1) := by
  unfold pairs
  rw [←tal_const]
  apply tal_le
  intro x hx
  have lt : tally A (fun y => mark (Both F x y)) < tally A (fun _ => 1) := by
    apply tal_small
    · intro y _
      unfold mark; split <;> omega
    exact ⟨x,hx,by simp [mark,Both]⟩
  rw [tal_const,Nat.mul_one] at lt
  omega

/-- At most 4 M (M-1) / D^2 letters suffice, including when the family is empty. -/
theorem hit (A : List α) (D : Nat) (d2 : 2≤D) (F : List α → Prop)
    (h : Exchange F D) (ok : InList F A) :
    ∃ S : List α, Hits F S ∧ D*D*S.length ≤ 4*(A.length*(A.length-1)) := by
  obtain ⟨S,T,k⟩ := eliminate A D d2 F h ok
  exact ⟨S,T,Nat.le_trans k (Nat.mul_le_mul_left 4 (pair_upper A F))⟩

end
end EdgeCover


namespace EdgeCover
noncomputable section

def supply (N k : Nat) := tally (List.range (N-1))
  (fun d => 2*(N-(d+1))*(4*N-k*(d+1)))

def amount (N k : Nat) (gaps : List Nat) :=
  tally gaps (fun d => 4*N-k*d)

theorem enough (N k : Nat) (gaps : List Nat) (len : gaps.length=k)
    (span : tally gaps id ≤ 2*N) : 2*N*k ≤ amount N k gaps := by
  have e : tally gaps (fun _ => 4*N) ≤
      tally gaps (fun d => (4*N-k*d)+k*d) :=
    tal_le _ fun d _ => by omega
  rw [tal_const,len,tal_plus,tal_mul k gaps (fun d => d)] at e
  have z := Nat.mul_le_mul_left k span
  change k * tally gaps (fun d => d) ≤ _ at z
  unfold amount
  rw [Nat.mul_left_comm k] at e z
  rw [Nat.mul_assoc, Nat.mul_comm N k]
  omega

theorem strips (B k m : Nat) :
    2*k*tally (List.range m) (fun d => B-k*(d+1)) + (B-k*m)*(B-k*m) ≤ B*B := by
  induction m with
  | zero => simp [tally]
  | succ m ih =>
    rw [List.range_succ,tal_app,tally,tally,Nat.add_zero,Nat.mul_add]
    let q := B-k*(m+1)
    change _ + 2*k*q + q*q ≤ _
    have small : 2*k*q+q*q ≤ (B-k*m)*(B-k*m) := by
      by_cases lo : k*(m+1)≤B
      · have eq : B-k*m=q+k := by dsimp [q]; rw [Nat.mul_add,Nat.mul_one] at *; omega
        rw [eq,Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm q k,Nat.mul_assoc]
        omega
      have eq : q=0 := by dsimp [q]; omega
      simp [eq]
    omega

theorem supply_bound (N k : Nat) : k*supply N k ≤ 16*N^3 := by
  let L := List.range (N-1)
  have le : tally L (fun d => 2*(N-(d+1))*(4*N-k*(d+1))) ≤
      tally L (fun d => (2*N)*(4*N-k*(d+1))) := by
    apply tal_le
    intro d _
    exact Nat.mul_le_mul_right _ (by omega)
  rw [tal_mul] at le
  have p := strips (4*N) k (N-1)
  have p' : 2*k*tally L (fun d => 4*N-k*(d+1)) ≤ 4*N*(4*N) := by
    exact Nat.le_trans (Nat.le_add_right _ _) p
  refine Nat.le_trans (Nat.mul_le_mul_left k le) ?_
  rw [show k*(2*N*tally L (fun d => 4*N-k*(d+1))) =
      N*(2*k*tally L (fun d => 4*N-k*(d+1))) by ac_rfl]
  refine Nat.le_trans (Nat.mul_le_mul_left _ p') (Nat.le_of_eq ?_)
  rw [show 16=4*4 by decide, show N^3=N*N*N by simp [Nat.pow_succ]]
  ac_rfl

theorem final_size (N k M s : Nat) (pos : 0<N)
    (m : k*M ≤ 16*N^3) (c : (2*N*k)*(2*N*k)*s ≤ 4*(M*(M-1))) :
    k^4*s ≤ 256*N^4 := by
  have c' := Nat.le_trans c (Nat.mul_le_mul_left 4
    (Nat.mul_le_mul_left M (show M-1≤M by omega)))
  have p := Nat.mul_le_mul_left (k*k) c'
  rw [show k*k*(4*(M*M)) = 4*((k*M)*(k*M)) by ac_rfl] at p
  have q := Nat.le_trans p (Nat.mul_le_mul_left 4 (Nat.mul_le_mul m m))
  have e : k*k*(2*N*k*(2*N*k)*s) = 4*(N*N)*(k^4*s) := by
    rw [show 4=2*2 by decide,show k^(2*2)=k*k*k*k by simp [Nat.pow_succ]]
    ac_rfl
  have u : 4*(16*N^3*(16*N^3)) = 4*(N*N)*(256*N^4) := by
    rw [show 256=16*16 by decide,show N^3=N*N*N by simp [Nat.pow_succ],
      show N^4=N*N*N*N by simp [Nat.pow_succ]]
    ac_rfl
  rw [e,u] at q
  exact Nat.le_of_mul_le_mul_left q (by exact Nat.mul_pos (by decide) (Nat.mul_pos pos pos))

theorem half (N k s : Nat) (pos : 0<N)
    (upper : k^4*s ≤ 256*N^4) (cond : 512*N^3 ≤ k^4) :
    2*s ≤ N := by
  have q := Nat.le_trans (Nat.mul_le_mul_right s cond) upper
  rw [show 512*N^3*s=256*N^3*(2*s) by rw [show 512=256*2 by decide]; ac_rfl,
      show 256*N^4=256*N^3*N by rw [Nat.pow_succ,Nat.mul_assoc]] at q
  exact Nat.le_of_mul_le_mul_left q (Nat.mul_pos (by decide) (Nat.pow_pos pos))

/-- Applied to the expanded words. No metric geometry is assumed by the lemma.
The input conditions describe the expansion, the span of each polygon, and exchange. -/
theorem polygon_count {α : Type} (N k : Nat) (np : 0<N) (kp : 0<k)
    (A : List α) (m : A.length ≤ supply N k) (F : List α → Prop)
    (ex : Exchange F 0) (ok : InList F A)
    (extent : ∀ w, F w → ∃ g : List Nat,
      g.length=k ∧ tally g id ≤ 2*N ∧ w.length = amount N k g) :
    ∃ S : List α, Hits F S ∧ k^4*S.length ≤ 256*N^4 := by
  have d : 2 ≤ 2*N*k := by
    have u := Nat.mul_le_mul (show 1≤N from np) (show 1≤k from kp)
    rw [Nat.mul_assoc]; omega
  have H : Exchange F (2*N*k) := by
    refine ⟨?_,ex.unique,ex.rotate,ex.change⟩
    intro w fw
    obtain ⟨g,len,sp,l⟩ := extent w fw
    rw [l]
    exact enough N k g len sp
  obtain ⟨S,T,c⟩ := hit A _ d F H ok
  exact ⟨S,T,final_size _ _ _ _ np
    (Nat.le_trans (Nat.mul_le_mul_left k m) (supply_bound N k)) c⟩

end
end EdgeCover

