import TurnStrips
/-!
# Comparing the two sums in the overlap case
Section 4 of 嵌套分割与偶子集.md. Only Lean 4.24 Std and TurnStrips are used.
The variables n, d and s below are one less than in the note.
-/
open Twin
namespace Nested

variable {i j k n d s h a b c x y : Nat}

theorem pos (a b : Nat) : 0 < pas a b := by
  have t := pas_up a (show 0 ≤ b by omega)
  rw [pas_zero] at t
  omega

theorem pas_left (ab : a ≤ b) (i : Nat) : pas a i ≤ pas b i := by
  rw [pas_sym a, pas_sym b]
  exact pas_up _ ab

theorem pas_ratio (n i : Nat) :
    (n+1) * pas (n+1) i = (n+1+i) * pas n i := by
  induction i generalizing n with
  | zero => simp [pas_zero]
  | succ i hi =>
    induction n with
    | zero =>
      specialize hi 0
      rw [pas_step, pas_sym 0 i, pas_zero] at *
      simp only [Nat.zero_add,Nat.one_mul] at hi
      rw [pas_sym 0 (i+1), pas_zero]
      simp
      omega
    | succ n hn =>
      specialize hi (n+1)
      rw [pas_step (i:=n+1)]
      rw [pas_step (i:=n) (j:=i)] at hn
      rw [Nat.mul_add, hi]
      rw [Nat.mul_add] at hn
      rw [pas_step (i:=n) (j:=i), Nat.mul_add]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul] at *
      omega

theorem conv (a b s : Nat) :
    total (s+1) (fun i => pas a i * pas b (s-i)) = pas (a+b+1) s := by
  induction b generalizing s with
  | zero =>
    simp only [show ∀ i, pas 0 i = 1 by intro i; rw [pas_sym,pas_zero],
      Nat.mul_one,Nat.add_zero]
    induction s with
    | zero => simp [step,pas_zero]
    | succ s ih =>
      rw [step, ih, pas_step]
      omega
  | succ b ih =>
    induction s with
    | zero => simp [step,pas_zero]
    | succ s hs =>
      have e : total (s+1) (fun i => pas a i * pas (b+1) (s+1-i)) =
          total (s+1) (fun i => pas a i * pas b (s+1-i)) +
          total (s+1) (fun i => pas a i * pas (b+1) (s-i)) := by
        rw [← splitSum]
        apply Twin.congr
        intro i hi
        rw [show s+1-i=s-i+1 by omega,pas_step,Nat.mul_add]
      have t := ih (s+1)
      rw [step] at t
      rw [step,e,hs, ← Nat.add_assoc,pas_step (i:=a+b+1) (j:=s)]
      simp only [Nat.sub_self,pas_zero,Nat.mul_one] at *
      omega


def gain (d x y i : Nat) := pas x i * pas (d+1) y
def loss (d x y i : Nat) := pas (x+1) i * pas d y
def num (d x i : Nat) := (x+1+i) * (d+1)
def den (d x y : Nat) := (x+1) * (d+1+y)

theorem gain_pos (d x y i : Nat) : 0 < gain d x y i :=
  Nat.mul_pos (pos _ _) (pos _ _)

theorem den_pos (d x y : Nat) : 0 < den d x y :=
  Nat.mul_pos (by omega) (by omega)

theorem ratio (d x y i : Nat) :
    den d x y * loss d x y i = num d x i * gain d x y i := by
  unfold den loss num gain
  calc
    _ = ((x+1)*pas (x+1) i) * ((d+1+y)*pas d y) := by ac_rfl
    _ = ((x+1+i)*pas x i) * ((d+1)*pas (d+1) y) := by rw [pas_ratio,pas_ratio d y]
    _ = _ := by ac_rfl

theorem ratio_le (nx : n ≤ x) (ij : i ≤ j) (cy : c ≤ y) :
    den d n c * loss d x y i ≤ num d n j * gain d x y i := by
  have u : (n+1)*(x+1+i) ≤ (x+1)*(n+1+j) := by
    rw [Nat.mul_add (n+1) (x+1), Nat.mul_add (x+1) (n+1), Nat.mul_comm (x+1) (n+1)]
    exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) ij) _
  have v : den d n c * num d x i ≤ den d x y * num d n j := by
    unfold den num
    calc
      _ = (n+1)*(x+1+i) * ((d+1+c)*(d+1)) := by ac_rfl
      _ ≤ (x+1)*(n+1+j) * ((d+1+y)*(d+1)) :=
        Nat.mul_le_mul u (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ac_rfl
  apply Nat.le_of_mul_le_mul_left (hc:=den_pos d x y)
  calc
    _ = den d n c * (den d x y * loss d x y i) := by ac_rfl
    _ = den d n c * (num d x i * gain d x y i) := by rw [ratio]
    _ = (den d n c * num d x i) * gain d x y i := by ac_rfl
    _ ≤ (den d x y * num d n j) * gain d x y i := Nat.mul_le_mul_right _ v
    _ = _ := by ac_rfl

theorem rev_le (ij : i ≤ j) (cy : c ≤ y) :
    num d n i * gain d n c j ≤ den d n y * loss d n c j := by
  have u : num d n i ≤ num d n j :=
    Nat.mul_le_mul_right _ (by omega)
  have v : den d n c ≤ den d n y :=
    Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_right _ u) (by
    rw [← ratio]
    exact Nat.mul_le_mul_right _ v)

theorem more_weight (nx : n ≤ x) (cy : c ≤ y) :
    gain d n c i ≤ gain d x y i := Nat.mul_le_mul (pas_left nx _) (pas_up _ cy)

theorem local_change (nx : n ≤ x) (cy : c ≤ y) (ij : i ≤ j) (bc : b ≤ c) :
    den d n b * loss d x y i + num d n j * gain d n c i ≤
    num d n j * gain d x y i + den d n b * loss d n c i := by
  have h := ratio_le (d:=d) nx (Nat.le_refl i) cy
  have r := more_weight (i:=i) (d:=d) nx cy
  have z : den d n c * (loss d x y i - loss d n c i) ≤
      num d n i * (gain d x y i - gain d n c i) := by
    simp only [Nat.mul_sub]
    rw [ratio d n c i]
    exact Nat.sub_le_sub_right h _
  have dn : den d n b ≤ den d n c := Nat.mul_le_mul_left _ (by omega)
  have nu : num d n i ≤ num d n j := Nat.mul_le_mul_right _ (by omega)
  have t := Nat.le_trans (Nat.mul_le_mul_right _ dn)
    (Nat.le_trans z (Nat.mul_le_mul_right _ nu))
  rw [Nat.mul_sub, Nat.mul_sub] at t
  have q := Nat.mul_le_mul_left (num d n j) r
  omega



theorem scale (a n : Nat) (f : Row) :
    total n (fun i => a * f i) = a * total n f := by
  induction n with
  | zero => simp
  | succ n ih => rw [step,ih,step,Nat.mul_add]

theorem strict0 {f g : Row} (h0 : f 0 < g 0) (hh : ∀ i, i ≤ h → f i ≤ g i) :
    total (h+1) f < total (h+1) g := by
  induction h with
  | zero => simpa [step] using h0
  | succ h ih =>
    rw [step,step]
    exact Nat.add_lt_add_of_lt_of_le (ih fun i hi => hh i (by omega)) (hh _ (by omega))

def gains (d : Nat) (x y : Row) (i : Nat) := gain d (x i) (y i) i
def losses (d : Nat) (x y : Row) (i : Nat) := loss d (x i) (y i) i

theorem strict_ratio {u v : Row} (hs : h < s)
    (hu : ∀ i, i ≤ h → n ≤ u i) (hv : ∀ i, i ≤ h → s-i ≤ v i)
    (balance : total (h+1) (gains d u v) ≤ total (h+1) (losses d u v)) :
    den d n (s-h) < num d n h := by
  by_cases r : num d n h ≤ den d n (s-h)
  · have w : ∀ i, i ≤ h → losses d u v i ≤ gains d u v i := by
      intro i hi
      refine Nat.le_of_mul_le_mul_left ?_ (den_pos d n (s-h))
      exact Nat.le_trans (ratio_le (hu i hi) hi (Nat.le_trans (by omega) (hv _ hi)))
        (Nat.mul_le_mul_right _ r)
    have z0 : losses d u v 0 < gains d u v 0 := by
      simp only [losses,gains,loss,gain,pas_zero,Nat.one_mul]
      have v0 := hv 0 (by omega)
      obtain ⟨k,hk⟩ : ∃ k, v 0 = k+1 := ⟨v 0-1,by omega⟩
      rw [hk,pas_step]
      have t := pos (d+1) k
      omega
    have := strict0 z0 w
    omega
  omega

theorem final_balance {g t r : Nat}
    (lt : b < a) (cmp : g ≤ t) (eq : b*t + a*r ≤ a*g + b*r) : r ≤ g := by
  by_cases bad : g < r
  · have v := Nat.mul_lt_mul_of_pos_right lt (show 0 < r-g by omega)
    rw [Nat.mul_sub,Nat.mul_sub] at v
    have u := Nat.mul_le_mul_left b cmp
    omega
  omega

/-- The gain after (4) is at least binom(n+d+2+s,s). The arguments in
the note are n+1, d+1 and s+1. The case h≤s-2 there becomes h<s here. -/
theorem overlap {u v : Row} (hs : h < s)
    (hu : ∀ i, i ≤ h → n ≤ u i) (hv : ∀ i, i ≤ h → s-i ≤ v i)
    (balance : total (h+1) (gains d u v) ≤ total (h+1) (losses d u v)) :
    pas (n+d+2) s ≤ total (h+1) (gains d u v) := by
  let a := num d n h
  let b := den d n (s-h)
  let G := gains d u v
  let L := losses d u v
  let B : Row := fun i => gain d n (s-i) i
  let D : Row := fun i => loss d n (s-i) i
  have ab : b < a := strict_ratio hs hu hv balance
  have sumB : total (s+1) B = pas (n+d+2) s := by
    unfold B gain
    rw [conv,show n+(d+1)+1=n+d+2 by omega]
  have sumD : total (s+1) D = pas (n+d+2) s := by
    unfold D loss
    rw [conv,show n+1+d+1=n+d+2 by omega]
  let z : Row → Row := fun f i => if i < h+1 then f i else 0
  have head : ∀ f : Row, total (s+1) (z f) = total (h+1) f :=
    fun f => indicator f (h+1) (by omega)
  have w : total (s+1) (fun i => b*z L i + a*B i) ≤
      total (s+1) (fun i => a*z G i + b*D i) := by
    apply mono
    intro i _
    by_cases hi : i < h+1
    · simp only [z,if_pos hi]
      exact local_change (hu i (by omega)) (hv i (by omega)) (by omega) (by omega)
    · simp only [z,if_neg hi,Nat.mul_zero,Nat.zero_add]
      exact rev_le (by omega) (by omega)
  change total (s+1) (fun i => (fun j => b*z L j) i + (fun j => a*B j) i) ≤
      total (s+1) (fun i => (fun j => a*z G j) i + (fun j => b*D j) i) at w
  rw [splitSum,splitSum,scale,scale,scale,scale,head,head,sumB,sumD] at w
  exact final_balance ab balance w



/-- The convolution counting independent choices from two disjoint sets. -/
def vSum (a b k : Nat) := total (k+1) (fun j => choose a j * choose b (k-j))

theorem v_eval (a b k : Nat) : vSum a b k = choose (a+b) k := by
  unfold vSum
  induction b generalizing k with
  | zero =>
    cases k with
    | zero => simp [step,choose]
    | succ k =>
      have e : total (k+1) (fun j => choose a j * choose 0 (k+1-j)) = 0 := by
        refine Eq.trans ?_ (all_zero (k+1))
        apply Twin.congr
        intro i hi
        simp only [show k+1-i=k-i+1 by omega,choose, Nat.mul_zero]
      rw [step,e,Nat.sub_self]
      simp [choose]
  | succ b ih =>
    cases k with
    | zero => simp [step,choose]
    | succ k =>
      have w : total (k+1) (fun j => choose a j * choose (b+1) (k+1-j)) =
          total (k+1) (fun j => choose a j * choose b (k-j)) +
          total (k+1) (fun j => choose a j * choose b (k+1-j)) := by
        rw [← splitSum]
        apply Twin.congr
        intro i hi
        rw [show k+1-i=k-i+1 by omega,addChoice,Nat.mul_add]
      have z := ih (k+1)
      rw [step] at z
      rw [step,w,ih,← Nat.add_assoc,addChoice]
      simp only [Nat.sub_self,show ∀ r, choose r 0 = 1 by intro r; simp [choose], Nat.mul_one] at *
      omega

/-- Complementing the second selection gives the two factors in (4).
In gRaw, the i=0 convention is reproduced by the zero-size selection. -/
def gRaw (d x y i : Nat) :=
  vSum (x+1) (i-1) i * vSum (y+1) d (d+1)

def lRaw (d x y i : Nat) :=
  vSum (x+1) i i * vSum y d d

theorem g_eval (d x y i : Nat) : gRaw d x y i = gain d x y i := by
  unfold gRaw gain
  rw [v_eval, v_eval, pas_sym x i]
  have e : choose (x+1+(i-1)) i = pas i x := by
    cases i with
    | zero => simp [pas,choose]
    | succ i =>
      unfold pas
      rw [show x+1+(i+1-1)=i+1+x by omega]
  rw [e, show y+1+d=d+1+y by omega]
  rfl

theorem l_eval (d x y i : Nat) : lRaw d x y i = loss d x y i := by
  unfold lRaw loss
  rw [v_eval,v_eval,pas_sym (x+1) i, Nat.add_comm (x+1) i, Nat.add_comm y d]
  rfl

/-- Section 4, following the classification of sets. Use n=a-p-1, d=m-a-1,
s=block size minus one, and h=a-q. Index i uses u i=a-x_i-1 and v i=x_i-i. -/
theorem counted_overlap {u v : Row} (hs : h < s)
    (hu : ∀ i, i ≤ h → n ≤ u i) (hv : ∀ i, i ≤ h → s-i ≤ v i)
    (balance : total (h+1) (fun i => gRaw d (u i) (v i) i) ≤
      total (h+1) (fun i => lRaw d (u i) (v i) i)) :
    choose (n+d+2+s) s ≤ total (h+1) (fun i => gRaw d (u i) (v i) i) := by
  simp only [g_eval,l_eval] at *
  have z := overlap (d:=d) hs hu hv balance
  rw [pas_sym, pas, Nat.add_comm s] at z
  exact z


end Nested
