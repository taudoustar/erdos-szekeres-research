import ThresholdCube
/-!
# Rectangle comparisons on three distinct ordered blocks

See 中间坐标与分界费用.md. Coordinates run from zero through A,B,C inclusive.
Only the elementary list sum results from ThresholdCube are used.
The boards have a strict point order and an edge label between the two
short labels. Scores need only the stated comparisons on two-dimensional slices.
-/

namespace MiddleRect
open Boxes ThresholdCube
open Classical
noncomputable section
variable {A B C p q r a b c x y z t u d e k j l h m n : Nat}

structure Cell where
  a : Nat
  b : Nat
  c : Nat

def In (A B C : Nat) (z : Cell) := z.a ≤ A ∧ z.b ≤ B ∧ z.c ≤ C

structure Board (A B C : Nat) where
  atT : Cell → Nat
  edge : Cell → Cell → Nat
  inj : ∀ x y, In A B C x → In A B C y → atT x = atT y → x = y
  inc : ∀ x y, In A B C x → In A B C y → atT x < atT y →
    (edge x y = 0 ∧ x.a < y.a) ∨ (edge x y = 1 ∧ x.b < y.b) ∨
    (edge x y = 2 ∧ x.c < y.c)
  between : ∀ x y z, In A B C x → In A B C y → In A B C z →
    atT x < atT y → atT y < atT z →
    min (edge x y) (edge y z) ≤ edge x z ∧ edge x z ≤ max (edge x y) (edge y z)

namespace Board
variable (G : Board A B C)
def T (a b c : Nat) := G.atT ⟨a,b,c⟩

theorem split (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C)
    (hx : x ≤ A) (hy : y ≤ B) (hz : z ≤ C)
    (h : a ≠ x ∨ b ≠ y ∨ c ≠ z) :
    G.T a b c < G.T x y z ∨ G.T x y z < G.T a b c := by
  apply Nat.lt_or_gt_of_ne
  intro e
  have := G.inj ⟨a,b,c⟩ ⟨x,y,z⟩ ⟨ha,hb,hc⟩ ⟨hx,hy,hz⟩ e
  simp only [Cell.mk.injEq] at this;omega

theorem leT (hx : x ≤ A) (hy : y ≤ B) (hz : z ≤ C)
    (ax : a ≤ x) (by' : b ≤ y) (cz : c ≤ z) : G.T a b c ≤ G.T x y z := by
  apply Nat.le_of_not_gt
  intro e
  have := G.inc ⟨x,y,z⟩ ⟨a,b,c⟩ ⟨hx,hy,hz⟩ ⟨by dsimp;omega,by dsimp;omega,by dsimp;omega⟩ e
  dsimp at this;omega

theorem ltT (hx : x ≤ A) (hy : y ≤ B) (hz : z ≤ C)
    (ax : a ≤ x) (by' : b ≤ y) (cz : c ≤ z)
    (h : a < x ∨ b < y ∨ c < z) : G.T a b c < G.T x y z := by
  have := G.split (a:=a) (b:=b) (c:=c) (by omega) (by omega) (by omega)
    hx hy hz (by omega)
  have := G.leT hx hy hz ax by' cz
  omega

theorem lowerRect (hx : x ≤ A) (hy : y ≤ B) (hz : z ≤ C)
    (ax : a ≤ x) (by' : b < y) (cz : c ≤ z)
    (l : G.T x b c < G.T a y c) (u : G.T a b z < G.T a y c) :
    G.T x b z < G.T a y c := by
  by_cases eq : a = x
  · subst x;exact u
  by_cases ez : c = z
  · subst z;exact l
  apply Or.resolve_right (G.split hx (by omega) hz (by omega) hy (by omega) (by omega))
  intro w
  have P : In A B C ⟨x,b,c⟩ := ⟨hx,by dsimp;omega,by dsimp;omega⟩
  have Q : In A B C ⟨a,b,z⟩ := ⟨by dsimp;omega,by dsimp;omega,hz⟩
  have Y : In A B C ⟨a,y,c⟩ := ⟨by dsimp;omega,hy,by dsimp;omega⟩
  have W : In A B C ⟨x,b,z⟩ := ⟨hx,by dsimp;omega,hz⟩
  have V := G.between _ _ _ P Y W l w
  have H := G.between _ _ _ Q Y W u w
  have h1 := G.inc _ _ P Y l
  have h2 := G.inc _ _ Q Y u
  have h3 := G.inc _ _ P W (Nat.lt_trans l w)
  have h4 := G.inc _ _ Q W (Nat.lt_trans u w)
  dsimp at h1 h2 h3 h4
  omega

theorem upperRect (hx : x ≤ A) (hy : y ≤ B) (hz : z ≤ C)
    (ax : a ≤ x) (by' : b < y) (cz : c ≤ z)
    (l : G.T x b z < G.T x y c) (u : G.T x b z < G.T a y z) :
    G.T x b z < G.T a y c := by
  by_cases eq : a = x
  · subst x;exact l
  by_cases ez : c = z
  · subst z;exact u
  apply Or.resolve_right (G.split hx (by omega) hz (by omega) hy (by omega) (by omega))
  intro w
  have P : In A B C ⟨x,y,c⟩ := ⟨hx,hy,by dsimp;omega⟩
  have Q : In A B C ⟨a,y,z⟩ := ⟨by dsimp;omega,hy,hz⟩
  have Y : In A B C ⟨a,y,c⟩ := ⟨by dsimp;omega,hy,by dsimp;omega⟩
  have W : In A B C ⟨x,b,z⟩ := ⟨hx,by dsimp;omega,hz⟩
  have V := G.between _ _ _ Y W P w l
  have H := G.between _ _ _ Y W Q w u
  have h1 := G.inc _ _ W P l
  have h2 := G.inc _ _ W Q u
  have h3 := G.inc _ _ Y P (Nat.lt_trans w l)
  have h4 := G.inc _ _ Y Q (Nat.lt_trans w u)
  dsimp at h1 h2 h3 h4
  omega
end Board

end
end MiddleRect

namespace MiddleRect
open Boxes ThresholdCube
open Classical
noncomputable section
variable {A B C p q r a b c x y z t u d e k j l h m n : Nat}

variable {G : Board A B C}

structure Scores (G : Board A B C) (p q r : Nat) where
  f : Nat → Nat → Nat → Int
  g : Nat → Nat → Nat → Int
  h : Nat → Nat → Nat → Int
  near : ∀ a b c, a ≤ A → b ≤ B → c ≤ C →
    (f a b c ≤ c ∧ (c : Int) < f a b c + r) ∧
    (g a b c ≤ a ∧ (a : Int) < g a b c + p) ∧
    (h a b c ≤ b ∧ (b : Int) < h a b c + q)
  mA : ∀ a b c z, a < A → b ≤ B → z ≤ c → c ≤ C →
    G.T a b c < G.T (a+1) b z → f a b c ≤ f (a+1) b z
  mB : ∀ a b c x, a ≤ x → x ≤ A → b < B → c ≤ C →
    G.T x b c < G.T a (b+1) c → g x b c ≤ g a (b+1) c
  mC : ∀ a b c y, a ≤ A → b ≤ y → y ≤ B → c < C →
    G.T a y c < G.T a b (c+1) → h a y c ≤ h a b (c+1)

namespace Scores
variable (S : Scores G p q r)
include S

theorem winA (ha : a+p ≤ A) (hb : b < B) (hc : c ≤ C) :
    G.T a (b+1) c < G.T (a+p) b c := by
  apply Or.resolve_right (G.split (by omega) (by omega) hc ha (by omega) hc (by omega))
  intro e
  have := S.mB a b c (a+p) (by omega) ha hb hc e
  have := (S.near a (b+1) c (by omega) hb hc).2.1
  have := (S.near (a+p) b c ha (by omega) hc).2.1
  omega

theorem winB (ha : a ≤ A) (hb : b+q ≤ B) (hc : c < C) :
    G.T a b (c+1) < G.T a (b+q) c := by
  apply Or.resolve_right (G.split ha (by omega) (by omega) ha hb (by omega) (by omega))
  intro e
  have := S.mC a b c (b+q) ha (by omega) hb hc e
  have := (S.near a b (c+1) ha (by omega) hc).2.2
  have := (S.near a (b+q) c ha hb (by omega)).2.2
  omega

theorem manyA (ha : a+p*k ≤ A) (hb : b+k ≤ B) (hc : c ≤ C) :
    G.T a (b+k) c ≤ G.T (a+p*k) b c := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc] at ha ⊢
    have u := S.winA (a:=a) (b:=b+k) (by omega) (by omega) hc
    have w := ih (a:=a+p) (by omega) (by omega)
    rw [show a+p+p*k = a+(p*k+p) by omega] at w
    exact Nat.le_trans (Nat.le_of_lt u) w

theorem manyB (ha : a ≤ A) (hb : b+q*k ≤ B) (hc : c+k ≤ C) :
    G.T a b (c+k) ≤ G.T a (b+q*k) c := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc] at hb ⊢
    have u := S.winB (b:=b) (c:=c+k) ha (by omega) (by omega)
    have w := ih (b:=b+q) (by omega) (by omega)
    rw [show b+q+q*k = b+(q*k+q) by omega] at w
    exact Nat.le_trans (Nat.le_of_lt u) w

theorem level (hx : x ≤ A) (ax : a ≤ x) (hy : y ≤ B) (s : b+q ≤ y)
    (pq : 0 < q) (hz : c ≤ C) :
    G.T x b c < G.T a y c ↔ G.T x b 0 < G.T a y 0 := by
  induction c with
  | zero => exact Iff.rfl
  | succ c ih =>
    have e (t : Nat) (ht : t ≤ A) : G.T t b (c+1) < G.T t y c :=
      Nat.lt_of_lt_of_le (S.winB ht (by omega) (by omega))
        (G.leT ht hy (by omega) (by omega) s (by omega))
    rw [← ih (by omega)]
    constructor
    · intro z
      have H := G.upperRect hx hy hz ax (by omega) (by omega) (e x hx) z
      exact Nat.lt_of_le_of_lt (G.leT hx (by omega) hz (by omega) (by omega) (by omega)) H
    · intro z
      have H := G.lowerRect hx hy hz ax (by omega) (by omega) z (e a (by omega))
      exact Nat.lt_of_lt_of_le H (G.leT (by omega) hy hz (by omega) (by omega) (by omega))
end Scores

end
end MiddleRect

namespace MiddleRect
open Boxes ThresholdCube
open Classical
noncomputable section
variable {A B C p q r a b c x y z t u d e k j l h m n : Nat}

variable {G : Board A B C}

theorem cross (P : Nat → Prop) (l : a ≤ x) (u : P a) (v : ¬P x) :
    ∃ t, a ≤ t ∧ t < x ∧ P t ∧ ¬P (t+1) := by
  induction x with
  | zero =>
    have := Nat.eq_zero_of_le_zero l
    exact False.elim (v (this ▸ u))
  | succ x ih =>
    have j : a≠x+1 := fun b=>v (b ▸ u)
    by_cases k : P x
    · exact ⟨x,by omega,by omega,k,v⟩
    obtain ⟨t,h,h',g,g'⟩ := ih (by omega) k
    exact ⟨t,h,by omega,g,g'⟩

def Jump (G : Board A B C) (b t l : Nat) :=
  ∀ c z, z ≤ c → c ≤ z+l → c ≤ C → G.T t b c < G.T (t+1) b z

namespace Scores
variable (S : Scores G p q r)
include S

theorem window (pq : 0 < q) (pl : 0 < l) (ha : a+p*q*l ≤ A) (hb : b+q*l ≤ B) :
    ∃ t, a ≤ t ∧ t < a+p*q*l ∧ Jump G b t l := by
  let y := b+q*l
  have m := Nat.mul_pos pq pl
  have py : b < y := by unfold y;omega
  have qy : b+q ≤ y := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pl) b
  have d := S.manyA (a:=a) (k:=q*l) (by rw [← Nat.mul_assoc];exact ha) hb (Nat.zero_le C)
  rw [← Nat.mul_assoc] at d
  let P := fun x=>G.T x b 0 < G.T a y 0
  have st : P a := G.ltT (by omega) hb (by omega) (by omega) (by omega) (by omega) (by omega)
  have en : ¬P (a+p*q*l) := Nat.not_lt_of_ge d
  obtain ⟨t,h,h',g,g'⟩ := cross P (by omega) st en
  refine ⟨t,h,h',?_⟩
  intro c z zc cz hc
  have left := (S.level (x:=t) (by omega) h hb qy pq (show z ≤ C by omega)).mpr g
  have nxt : ¬G.T (t+1) b z < G.T a y z :=
    fun e=>g' ((S.level (x:=t+1) (by omega) (by omega) hb qy pq (by omega)).mp e)
  have right : G.T a y z < G.T (t+1) b z :=
    Or.resolve_left (G.split (by omega) (by omega) (by omega) (by omega) hb (by omega) (by omega)) nxt
  have back := S.manyB (a:=a) (b:=b) (c:=z) (k:=c-z) (by omega)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left q (by omega : c-z≤l)) b) hb)
    (by omega)
  rw [Nat.add_sub_of_le zc] at back
  have co : G.T a b c < G.T a y z := by
    have p1 := G.leT (a:=a) (b:=b+q*(c-z)) (c:=z) (x:=a)
        (by omega) hb (by omega) (by omega)
        (Nat.add_le_add_left (Nat.mul_le_mul_left q (by omega : c-z≤l)) b)
        (show z ≤ z by omega)
    exact Or.resolve_right (G.split (by omega) (by omega) hc (by omega) hb (by omega)
      (by omega)) (Nat.not_lt_of_ge (Nat.le_trans back p1))
  exact Nat.lt_trans (G.lowerRect (by omega) hb hc h py zc left co) right
end Scores

end
end MiddleRect

namespace MiddleRect
open Boxes ThresholdCube
open Classical
noncomputable section
variable {A B C p q r a b c x y z t u d e k j l h m n : Nat}

variable {G : Board A B C}

def mark (G : Board A B C) (b t j : Nat) := if Jump G b t (j+1) then 1 else 0

def weight (G : Board A B C) (b t n : Nat) :=
  mass (List.range n) (mark G b t)

theorem pays (ht : t < A) (hb : b ≤ B) (n : Nat) :
    Jump G b t (weight G b t n) := by
  induction n with
  | zero =>
    intro c z zc cz hc
    have eq : z=c := by simp [weight,mass] at cz;omega
    subst z
    exact G.ltT ht hb hc (by omega) (by omega) (by omega) (by omega)
  | succ n ih =>
    have upper : weight G b t n ≤ n := by
      have p (u) (_ : u ∈ List.range n) : mark G b t u ≤ 1 := by
        unfold mark;split <;> omega
      simpa [weight] using mass_le p
    rw [weight,tail,← weight]
    by_cases yes : Jump G b t (n+1)
    · have e : mark G b t n=1 := if_pos yes
      rw [e]
      intro c z zc cz hc
      exact yes c z zc (by omega) hc
    rw [show mark G b t n=0 from if_neg yes,Nat.add_zero]
    exact ih

namespace Scores
variable (S : Scores G p q r)
include S

theorem cost (hb : b ≤ B) (hc : r ≤ C) (n : Nat) :
    mass (List.range A) (fun t=>weight G b t n) < r := by
  let F := fun t=>weight G b t n
  let W := fun a=>mass (List.range a) F
  have inv (a) (ha : a ≤ A) : 0 < S.f a b (r-W a) := by
    induction a with
    | zero =>
      have := (S.near 0 b r (by omega) hb hc).1
      simp [W,mass];omega
    | succ a ih =>
      have e : W (a+1) = W a+F a := tail a F
      have m : r-W (a+1) ≤ r-W a := by omega
      have j := pays (G:=G) ha hb n (r-W a) (r-W (a+1)) m
        (show r-W a ≤ r-W (a+1)+F a by omega) (by omega)
      exact Int.lt_of_lt_of_le (ih (by omega)) (S.mA a b _ _ ha hb m (by omega) j)
  have := inv A (by omega)
  have := (S.near A b (r-W A) (by omega) hb (by omega)).1
  change W A < r
  omega

theorem byLevel (pq : 0 < q) (hb : b+q*(j+1) ≤ B) :
    A / (p*q*(j+1)) ≤ mass (List.range A) (fun t=>mark G b t j) := by
  let D := p*q*(j+1)
  have f (i : Nat) (_h : i < A / D) : ∃ t, i*D ≤ t ∧ t < (i+1)*D ∧ Jump G b t (j+1) := by
    have k := Nat.le_trans (Nat.mul_le_mul_right D _h) (Nat.div_mul_le_self A D)
    rw [Nat.succ_mul] at k ⊢
    exact S.window pq (by omega) k hb
  let g := fun i=>if k : i < A / D then choose (f i k) else 0
  have u (i) (v : i ∈ List.range (A / D)) :
      i*D ≤ g i ∧ g i < (i+1)*D ∧ Jump G b (g i) (j+1) := by
    have k := List.mem_range.mp v
    simp only [g,dif_pos k]
    exact choose_spec (f i k)
  have box (i) (v : i ∈ List.range (A / D)) : g i ∈ List.range A :=
    List.mem_range.mpr (Nat.lt_of_lt_of_le (u i v).2.1
      (Nat.le_trans (Nat.mul_le_mul_right D (List.mem_range.mp v)) (Nat.div_mul_le_self A D)))
  have mon (i) (v : i ∈ List.range (A / D)) (k) (w : k ∈ List.range (A / D)) (l : i < k) :
      g i < g k := Nat.lt_of_lt_of_le (u i v).2.1
        (Nat.le_trans (Nat.mul_le_mul_right D l) (u k w).1)
  have inj (i) (v : i ∈ List.range (A / D)) (k) (w : k ∈ List.range (A / D)) (l : g i=g k) :
      i=k := by
    have := mon i v k w
    have := mon k w i v
    omega
  have tab (i) (v : i ∈ List.range (A / D)) : mark G b (g i) j=1 := if_pos (u i v).2.2
  have cnt := msend List.nodup_range g box inj (fun t=>mark G b t j)
  rw [meq tab,mconst,List.length_range,Nat.mul_one] at cnt
  exact cnt

theorem bill (pq : 0 < q) (hb : b+q*n ≤ B) (hc : r ≤ C) :
    mass (List.range n) (fun j=>A/(p*q*(j+1))) < r := by
  have d := S.cost (b:=b) (by omega) hc n
  unfold weight at d
  rw [mgrid] at d
  apply Nat.lt_of_le_of_lt _ d
  apply mle;intro j v
  exact S.byLevel pq (Nat.le_trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left q (List.mem_range.mp v)) b) hb)
end Scores

end
end MiddleRect

namespace MiddleRect
open Boxes ThresholdCube
open Classical
noncomputable section
variable {A B C p q r a b c x y z t u d e k j l h m n : Nat}

def Sum (w : Nat → Nat) (a : Nat) := mass (List.range a) w

theorem monoSum (w : Nat → Nat) (l : a ≤ x) : Sum w a ≤ Sum w x := by
  induction x with
  | zero => simp [Nat.eq_zero_of_le_zero l]
  | succ x ih =>
    by_cases e : a=x+1
    · simp [e]
    have p := ih (by omega)
    rw [Sum,Sum,tail]
    exact Nat.le_trans p (Nat.le_add_right _ _)

theorem splitSize (am : a ≤ t) (mx : t < x) (pd : 0 < d) :
    (x-a)/d+1 ≤ ((t-a)/d+1)+((x-(t+1))/d+1) := by
  apply Nat.succ_le_of_lt
  rw [Nat.div_lt_iff_lt_mul pd,Nat.add_mul]
  have h1 := Nat.lt_mul_div_succ (t-a) pd
  have h2 := Nat.lt_mul_div_succ (x-(t+1)) pd
  rw [Nat.mul_comm d] at h1 h2
  omega

theorem price (w : Nat → Nat) (pd : 0 < d)
    (hit : ∀ a x, a ≤ x → x ≤ A → 0 < (x-a)/d →
      ∃ t, a ≤ t ∧ t < x ∧ (x-a)/d ≤ w t)
    (k : Nat) (ax : a ≤ x) (hx : x ≤ A) :
    k*((x-a)/d+1)+1+Sum w a ≤ 2^k+Sum w x := by
  induction k generalizing a x with
  | zero => have := monoSum w ax;simp;omega
  | succ k ih =>
    by_cases c : (x-a)/d=0
    · have u := Nat.lt_pow_self (n:=k+1) (show 1<2 by omega)
      have := monoSum w ax
      rw [c,Nat.zero_add,Nat.mul_one]
      omega
    obtain ⟨t,am,mx,e⟩ := hit a x ax hx (Nat.pos_of_ne_zero c)
    have f := ih am (by omega)
    have g := ih (a:=t+1) (Nat.succ_le_of_lt mx) hx
    have m := Nat.mul_le_mul_left k (splitSize am mx pd)
    have r : Sum w (t+1)=Sum w t+w t := tail t w
    rw [Nat.mul_add k ((t-a)/d+1)] at m
    rw [Nat.pow_succ,Nat.succ_mul]
    omega

variable {G : Board A B C}

theorem rank (k : Nat) (u : Jump G b t k) (v : k ≤ n) : k ≤ weight G b t n := by
  have f (j) (l : j ∈ List.range k) : mark G b t j=1 := by
    have h := List.mem_range.mp l
    apply if_pos
    intro c z zc cz hc;exact u c z zc (by omega) hc
  have s := monoSum (mark G b t) v
  rw [Sum,meq f,mconst,List.length_range,Nat.mul_one] at s
  exact s

namespace Scores
variable (S : Scores G p q r)
include S

theorem below (pq : 0 < q) (pp : 0 < p) (pr : 0 < r) (hb : b+q*r ≤ B) (hc : r ≤ C) :
    A/(p*q) < r := by
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos pp pq),Nat.mul_comm r]
  apply Nat.lt_of_not_ge
  intro l
  obtain ⟨t,_,ht,h⟩ := S.window (a:=0) pq pr (by simpa using l) hb
  have c := S.cost (b:=b) (by omega) hc r
  have u := rank r h (Nat.le_refl r)
  have s := single (List.range A) t (List.mem_range.mpr (by omega)) (fun t=>weight G b t r)
  omega

theorem tree (pq : 0 < q) (pp : 0 < p) (pr : 0 < r) (hb : b+q*r ≤ B) (hc : r ≤ C)
    (k : Nat) : k*(A/(p*q)+1)+2 ≤ 2^k+r := by
  have t0 := S.below pq pp pr hb hc
  let w := fun t=>weight G b t r
  have hit (a x : Nat) (ax : a ≤ x) (hx : x ≤ A) (h : 0 < (x-a)/(p*q)) :
      ∃ t, a ≤ t ∧ t < x ∧ (x-a)/(p*q) ≤ w t := by
    have bnd := Nat.le_trans (Nat.div_le_div_right (show x-a ≤ A by omega)) (Nat.le_of_lt t0)
    have m := Nat.mul_div_le (x-a) (p*q)
    obtain ⟨t,l,u,e⟩ := S.window (a:=a) pq h (by omega)
      (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left q bnd) b) hb)
    exact ⟨t,l,by omega,rank _ e bnd⟩
  have e := price w (Nat.mul_pos pp pq) hit k (Nat.zero_le A) (Nat.le_refl A)
  have u : Sum w A < r := S.cost (b:=b) (by omega) hc r
  rw [Nat.sub_zero] at e
  omega
end Scores

end
end MiddleRect

#print axioms MiddleRect.Board.lowerRect
#print axioms MiddleRect.Board.upperRect
#print axioms MiddleRect.Scores.level
#print axioms MiddleRect.Scores.window
#print axioms MiddleRect.Scores.cost
#print axioms MiddleRect.Scores.bill
#print axioms MiddleRect.Scores.tree
