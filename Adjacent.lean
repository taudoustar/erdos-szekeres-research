import Std
/-!
# Paths with nearby end labels in a triangular array

A standalone proof in Lean 4.24.0 with Std. No geometry or solver certificates are required.
The tags and positions in the statements use zero-based coordinates.
False denotes a red step, true denotes a blue step.

* Nearby.Panel.nearby proves existence.
* Nearby.Panel.count_at counts the different possible vertices at any fixed rank.
* Nearby.identity is the summation formula.
* Nearby.Chart.area_bound is the estimate for a closed circuit.
-/


namespace Nearby
noncomputable section
open Classical
variable {X Y : Type}

def acc : List X → (X → Int) → Int
| [],_ => 0
| x::xs,f => f x + acc xs f

theorem acc_more (l m : List X) (f : X → Int) :
    acc (l++m) f = acc l f + acc m f := by
  induction l with
  | nil => simp [acc]
  | cons x l ih => simp [acc,ih,Int.add_assoc]

theorem acc_map (l : List X) (g : X → Y) (f : Y → Int) :
    acc (l.map g) f = acc l (fun i => f (g i)) := by
  induction l <;> simp_all [acc]

theorem acc_grid (l : List X) (m : List Y) (f : X × Y → Int) :
    acc (l.flatMap fun i => m.map fun j => (i,j)) f =
      acc l (fun i => acc m (fun j => f (i,j))) := by
  induction l <;> simp_all [acc,acc_map,acc_more]

theorem acc_sum (l : List X) (f g : X → Int) :
    acc l (fun i => f i+g i) = acc l f + acc l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [acc,ih];omega

theorem acc_le (l : List X) {f g : X → Int} (h : ∀ i, f i ≤ g i) :
    acc l f ≤ acc l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons x xs ih => exact Int.add_le_add (h x) ih

theorem acc_c (l : List X) (a : Int) :
    acc l (fun _ => a) = l.length*a := by
  induction l with
  | nil => simp [acc]
  | cons x xs ih => simp [acc,ih,Int.add_mul,Int.add_comm]

theorem acc_mul (l : List X) (a : Int) (f : X → Int) :
    acc l (fun i => a*f i) = a*acc l f := by
  induction l <;> simp_all [acc,Int.mul_add]

theorem acc_comm (l : List X) (m : List Y) (f : X → Y → Int) :
    acc l (fun i => acc m (f i)) = acc m (fun j => acc l (fun i => f i j)) := by
  induction l with
  | nil => simp [acc,acc_c]
  | cons x xs ih => simp only [acc,ih,acc_sum]

class Enum (X : Type) [DecidableEq X] where
  items : List X
  unit : ∀ (x : X) (a : Int), acc items (fun y => if y=x then a else 0) = a

def indices : (n : Nat) → List (Fin n)
| 0 => []
| n+1 => ((indices n).map Fin.castSucc) ++ [Fin.last n]

theorem indices_len (n : Nat) : (indices n).length = n := by
  induction n <;> simp_all [indices]

theorem indices_hit (n : Nat) (x : Fin n) (a : Int) :
    acc (indices n) (fun y => if y=x then a else 0) = a := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    rw [indices,acc_more,acc_map]
    by_cases h : x = Fin.last n
    · subst x
      have eq : (fun y : Fin n => if y.castSucc=Fin.last n then a else 0)
          = fun _ => 0 := by
        funext i;rw [if_neg];simp [Fin.ext_iff];omega
      rw [eq];simp [acc_c,acc]
    · have hn : x.val ≠ n := fun he => h (Fin.ext he)
      let i : Fin n := ⟨x.val,by omega⟩
      have eq : x=i.castSucc := Fin.ext rfl
      rw [eq]
      have h2 : Fin.last n ≠ i.castSucc := by simp [Fin.ext_iff];omega
      have step (j : Fin n) : j.castSucc=i.castSucc ↔ j=i := by simp [Fin.ext_iff]
      simp only [acc,h2,↓reduceIte,step,ih,Int.add_zero]

instance finEnum (n : Nat) : Enum (Fin n) := ⟨indices n,indices_hit n⟩

variable [DecidableEq X] [DecidableEq Y] [Enum X] [Enum Y]
def tot (f : X → Int) : Int := acc Enum.items f
theorem single (x : X) (a : Int) : tot (fun y => if y=x then a else 0) = a := Enum.unit x a

theorem const_sum (n : Nat) (a : Int) : tot (fun _ : Fin n => a) = n*a := by
  change acc (indices n) _=_
  rw [acc_c,indices_len]

theorem tzero : tot (fun _ : X => 0) = 0 := by simp [tot,acc_c]
theorem tadd (f g : X → Int) :
    tot (fun i => f i + g i) = tot f + tot g := acc_sum .. 
theorem tle {f g : X → Int} (h : ∀ i, f i ≤ g i) : tot f ≤ tot g := acc_le _ h
theorem tmul (a : Int) (f : X → Int) : tot (fun i => a*f i) = a*tot f := acc_mul ..
theorem tmulR (a : Int) (f : X → Int) : tot (fun i => f i*a) = tot f*a := by
  simp only [Int.mul_comm _ a,tmul]
theorem tsub (f g : X → Int) :
    tot (fun i => f i - g i) = tot f - tot g := by
  have h := tadd (fun i => f i-g i) g
  simp only [Int.sub_add_cancel] at h
  change tot f = tot (fun i => f i - g i) + tot g at h
  omega
theorem tswap (f : X → Y → Int) :
    tot (fun i => tot (f i)) = tot (fun j => tot (fun i => f i j)) := acc_comm ..
theorem teq {f g : X → Int} (h : ∀ i, f i = g i) : tot f = tot g :=
  congrArg tot (funext h)

theorem prod_hit (x : X × Y) (a : Int) :
    acc ((Enum.items (X:=X)).flatMap fun i =>
      (Enum.items (X:=Y)).map fun j => (i,j)) (fun y => if y=x then a else 0) = a := by
  rw [acc_grid]
  apply Eq.trans _ (single x.1 a)
  apply teq
  intro i
  by_cases e : i=x.1
  · rw [if_pos e,e]
    cases x with
    | mk u v => simpa [Prod.mk.injEq] using single v a
  · rw [if_neg e]
    apply Eq.trans _ (tzero (X:=Y))
    apply teq
    intro j
    rw [if_neg (show (i,j)≠x from fun q => e (congrArg Prod.fst q))]

instance prodEnum : Enum (X × Y) :=
  ⟨Enum.items.flatMap (fun i => Enum.items.map fun j => (i,j)),prod_hit⟩

theorem grid (f : X × Y → Int) :
    tot f = tot (fun i => tot (fun j => f (i,j))) := acc_grid Enum.items Enum.items f

theorem pick (a : X) (f : X → Int) :
    tot (fun y => if y=a then f y else 0) = f a := by
  apply Eq.trans _ (single a (f a))
  apply teq; intro i;split <;> simp_all

theorem shift {g : X → Y} {h : Y → X}
    (u : ∀ x, h (g x)=x) (v : ∀ y, g (h y)=y) (f : Y → Int) :
    tot (fun i => f (g i)) = tot f := by
  let k := fun i y => if y=g i then f y else 0
  have a : ∀ i, tot (k i) = f (g i) := fun i => pick _ _
  rw [←teq a,tswap]
  apply teq;intro j
  apply Eq.trans _ (single (h j) (f j))
  apply teq;intro i
  have e : j=g i ↔ i=h j := ⟨fun q => by rw [q,u],fun q => by rw [q,v]⟩
  simp [k,e]

end
end Nearby

namespace Nearby
noncomputable section
open Classical
variable {m n : Nat}

def rt (i : Fin n) : Fin n :=
  ⟨if i.val+1=n then 0 else i.val+1, by split <;> omega⟩
def lt (i : Fin n) : Fin n :=
  ⟨if i.val=0 then n-1 else i.val-1, by split <;> omega⟩
theorem rtv (i : Fin n) : (rt i).val = if i.val+1=n then 0 else i.val+1 := rfl
theorem ltv (i : Fin n) : (lt i).val = if i.val=0 then n-1 else i.val-1 := rfl

@[simp] theorem rl (i : Fin n) : rt (lt i) = i := by
  apply Fin.ext; rw [rtv,ltv];split <;> split <;> omega
@[simp] theorem lr (i : Fin n) : lt (rt i) = i := by
  apply Fin.ext; rw [ltv,rtv];split <;> split <;> omega

theorem rsum (f : Fin n → Int) : tot (fun i => f (rt i))=tot f := shift lr rl f
theorem lsum (f : Fin n → Int) : tot (fun i => f (lt i))=tot f := shift rl lr f

def hop (i : Fin n) : Nat → Fin n
| 0 => i
| t+1 => rt (hop i t)

@[simp] theorem h0 (i : Fin n) : hop i 0 = i := rfl
theorem hadd (i : Fin n) (a b : Nat) :
    hop (hop i a) b = hop i (a+b) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [hop,ih];rfl

@[simp] theorem hr (i : Fin n) (a : Nat) : hop (rt i) a = rt (hop i a) := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [hop,ih]
@[simp] theorem hl (i : Fin n) (a : Nat) : hop (lt i) a = lt (hop i a) := by
  have h := hr (lt i) a
  rw [rl] at h;rw [h,lr]

theorem hval (i : Fin n) {a : Nat} (h : a ≤ n) :
    (hop i a).val = if i.val+a<n then i.val+a else i.val+a-n := by
  induction a with
  | zero => simp [i.isLt]
  | succ a ih =>
    rw [hop,rtv,ih (by omega)]
    split <;> split <;> split <;> omega

@[simp] theorem hcycle (i : Fin n) : hop i n=i := by
  apply Fin.ext;rw [hval _ (by omega)]; split <;> omega

theorem hsum (a : Nat) (f : Fin n → Int) :
    tot (fun i => f (hop i a)) = tot f := by
  induction a generalizing f with
  | zero => rfl
  | succ a ih => exact (ih (fun i => f (rt i))).trans (rsum f)

theorem rconst {f : Fin n → Int} (step : ∀ i, f (rt i)=f i) (x y : Fin n) :
    f x=f y := by
  let a := if x.val ≤ y.val then y.val-x.val else n-x.val+y.val
  have z : hop x a=y := by
    apply Fin.ext
    have an : a ≤ n := by unfold a;split <;> omega
    rw [hval _ an];unfold a;split <;> split <;> omega
  have e : ∀ b, f (hop x b)=f x := by
    intro b;induction b with
    | zero => rfl
    | succ b ih => rw [hop,step,ih]
  exact (e a).symm.trans (congrArg f z)

abbrev Col (m : Nat) := Fin (m+1)
abbrev Site (m : Nat) := Col m × Fin m
abbrev Weight (m : Nat) := Site m → Int
def top (m : Nat) : Col m := Fin.last m
theorem topv (m : Nat) : (top m).val=m := rfl
theorem rev_v (p : Col m) : p.rev.val=m-p.val := by simp

def tau (u : Site m) : Site m := (u.1.rev,hop u.2 u.1.val)

@[simp] theorem tt (u : Site m) : tau (tau u)=u := by
  rcases u with ⟨p,r⟩
  have e : p.val+p.rev.val=m := by rw [rev_v];omega
  simp only [tau,hadd,e,hcycle,Fin.rev_rev]

@[simp] theorem rtop (m : Nat) : rt (top m)=0 := by
  apply Fin.ext;rw [rtv,topv];simp
@[simp] theorem lzero (m : Nat) : lt (0 : Col m) = top m := by
  apply Fin.ext;rw [ltv,topv];simp
@[simp] theorem top_rev (m : Nat) : (top m).rev=0 := by
  apply Fin.ext;rw [rev_v,topv];simp
@[simp] theorem zero_rev (m : Nat) : (0 : Col m).rev=top m := by
  apply Fin.ext;rw [rev_v,topv];simp
@[simp] theorem tau_zero (r : Fin m) : tau (0,r)=(top m,r) := by simp [tau,top]
@[simp] theorem tau_top (r : Fin m) : tau (top m,r)=(0,r) := by simp [tau,topv]
@[simp] theorem tau_ltRow (p : Col m) (r : Fin m) :
    tau (p,lt r)=(p.rev,lt (hop r p.val)) := by simp [tau]
theorem tau_ltCol (p : Col m) (r : Fin m) (h : p ≠ 0) :
    tau (lt p,r)=(rt p.rev,lt (hop r p.val)) := by
  have h0 : p.val ≠ 0 := fun e => h (Fin.ext e)
  have pos : 0<p.val := by omega
  have a : (lt p).val+1=p.val := by rw [ltv];split <;> omega
  have b : (lt p).rev = rt p.rev := by
    apply Fin.ext;rw [rev_v,rtv,rev_v];split <;> omega
  have c := congrArg (hop r) a
  rw [hop] at c
  change ((lt p).rev,hop r (lt p).val)=_
  rw [b,←c,lr]

theorem sgrid (f : Weight m) :
    tot f=tot (fun p => tot (fun r => f (p,r))) := grid f
def bracket (f g : Weight m) : Int := tot (fun u => f u * g (tau u))
theorem bsym (f g : Weight m) : bracket f g=bracket g f := by
  unfold bracket
  rw [← shift tt tt (fun u => f u*g (tau u))]
  apply teq;intro u;rw [tt,Int.mul_comm]
end
end Nearby

namespace Nearby
noncomputable section
open Classical
variable {m : Nat}

def flux (h v : Weight m) (p : Col m) (r : Fin m) := h (p,r) - v (p,r)
def Closed (h v : Weight m) :=
  ∀ p r, flux h v p r = h (rt p,r) - v (rt p,lt r)

variable {h v a b : Weight m} {n w : Int}

theorem cflow (c : Closed h v) (p : Col m) (r : Fin m) :
    flux h v (lt p) r = h (p,r) - v (p,lt r) := by
  simpa only [rl] using c (lt p) r

theorem cstep (c : Closed h v) (p : Col m) (r : Fin m) :
    h (p,rt r) - h (p,r) = flux h v (lt p) (rt r) - flux h v p r := by
  rw [cflow c,lr];unfold flux;omega

theorem vertical (c : Closed h v) (pos : 0<m) (amt : tot v=m*w) (r : Fin m) :
    tot (fun p => v (p,r))=w := by
  let f := fun r => tot (fun p => v (p,r))
  have step : ∀ t, f (rt t)=f t := by
    intro t
    have e := teq (fun p => c p (rt t))
    simp only [flux,lr,tsub] at e
    rw [rsum (fun p => h (p,rt t)),rsum (fun p => v (p,t))] at e
    exact (show ∀ a b c : Int, a-b=a-c → b=c by intros;omega) _ _ _ e
  have e : tot (fun _ : Fin m => f r) = tot v := by
    rw [grid v,tswap (fun p r => v (p,r))]
    apply teq;intro t
    exact rconst step r t
  rw [const_sum,amt] at e
  exact Int.eq_of_mul_eq_mul_left (by omega) e

theorem horizontal (c : Closed h v) (amt : tot h-tot v=(m+1:Int)*n)
    (p : Col m) : tot (flux h v p)=n := by
  let f := fun i => tot (flux h v i)
  have step : ∀ i, f (rt i)=f i := by
    intro i
    have e := teq (c i)
    rw [tsub,lsum (fun r => v (rt i,r))] at e
    show tot (fun r => h (rt i,r)-v (rt i,r))=tot (flux h v i)
    rw [tsub,e]
  have e : tot (fun _ : Col m => f p) = tot h-tot v := by
    rw [grid h,grid v,←tsub]
    apply teq;intro t
    rw [←tsub];exact rconst step p t
  rw [const_sum,amt,Int.natCast_add,Int.natCast_one] at e
  exact Int.eq_of_mul_eq_mul_left (by omega) e

def before (v : Weight m) (p : Col m) (r : Fin m) : Int :=
  tot (fun i : Col m => if i.val<p.val then v (i,r) else 0)
def after (v : Weight m) (p : Col m) (r : Fin m) : Int := before v p r + v (p,r)

theorem before_zero (v : Weight m) (r : Fin m) : before v 0 r=0 := by
  simp [before,tzero]
theorem after_eq (v : Weight m) (p : Col m) (r : Fin m) :
    after v p r=tot (fun i : Col m => if i.val≤p.val then v (i,r) else 0) := by
  have e : v (p,r) = tot (fun i => if i=p then v (i,r) else 0) :=
    (pick p (fun i => v (i,r))).symm
  unfold after
  conv => lhs; rhs; rw [e]
  unfold before
  rw [←tadd]
  apply teq;intro i
  by_cases eq : i=p
  · subst i;simp
  · have h0 : i.val ≠ p.val := fun e => eq (Fin.ext e)
    rw [if_neg eq];split <;> split <;> omega

theorem after_step (v : Weight m) (p : Col m) (r : Fin m) (ne : p ≠ top m) :
    after v p r=before v (rt p) r := by
  have ne' : p.val≠m := fun e => ne (Fin.ext e)
  rw [after_eq];apply teq;intro i
  rw [rtv];split <;> split <;> split <;> omega

theorem after_top (c : Closed h v) (pos : 0<m) (amt : tot v=m*w) (r : Fin m) :
    after v (top m) r=w := by
  rw [after_eq,←vertical c pos amt r]
  apply teq;intro i;rw [if_pos (by rw [topv];omega)]

theorem hor_split (c : Closed h v) (pos : 0<m) (amt : tot v=m*w)
    (p : Col m) (r : Fin m) :
    h (p,r)=flux h v (top m) r+after v p (lt r)-before v p r := by
  let f := fun i => h (i,r)-after v i (lt r)+before v i r
  have step : ∀ i, f (rt i)=f i := by
    intro i
    have e := c i r
    unfold flux at e
    by_cases hi : i=top m
    · subst i
      unfold f
      rw [rtop,before_zero,after_top c pos amt]
      have x := after_top c pos amt r
      unfold after at *
      rw [before_zero]
      rw [rtop] at e;omega
    · unfold f
      have y := after_step v i (lt r) hi
      have x := after_step v i r hi
      unfold after at x y ⊢;omega
  have e := rconst step p (top m)
  unfold f at e
  rw [after_top c pos amt] at e
  have x := after_top c pos amt r
  unfold after at x
  unfold flux;omega

end
end Nearby

namespace Nearby
noncomputable section
open Classical
variable {m : Nat} {h v a b : Weight m} {n w : Int}

def sumTurn (h : Weight m) (r : Fin m) := tot (fun p : Col m => h (tau (p,r)))

theorem tau_step (p : Col m) (r : Fin m) (ne : p ≠ top m) :
    tau (rt p,r) = (lt p.rev,rt (hop r p.val)) := by
  have a : p.val ≠ m := fun e => ne (Fin.ext e)
  have c : (rt p).val=p.val+1 := by rw [rtv];split <;> omega
  have d : (rt p).rev=lt p.rev := by
    apply Fin.ext;rw [rev_v,ltv,rev_v,c];split <;> omega
  simp only [tau,d,c,hop]

theorem turn_step (c : Closed h v) (p : Col m) (r : Fin m) :
    h (tau (p,rt r))-h (tau (p,r)) =
      (h (tau (rt p,r))-v (tau (rt p,r))) - (h (tau (p,r))-v (tau (p,r))) +
      if p=top m then flux h v (top m) (rt r)-flux h v (top m) r else 0 := by
  by_cases e : p=top m
  · subst p
    have a := cstep c 0 r
    rw [lzero] at a; unfold flux at a
    simp only [tau_top,rtop,tau_zero,↓reduceIte,flux]
    omega
  · rw [if_neg e,tau_step p r e]
    simp only [tau,hr,Int.add_zero]
    exact cstep c p.rev (hop r p.val)

theorem turn_fix (c : Closed h v) (r : Fin m) :
    sumTurn h (rt r)-flux h v (top m) (rt r) =
    sumTurn h r-flux h v (top m) r := by
  have e := teq (fun (p : Col m) => turn_step c p r)
  rw [tsub,tadd,single,tsub,
    rsum (fun p => h (tau (p,r)) - v (tau (p,r)))] at e
  unfold sumTurn
  exact (show ∀ a b d x y : Int, a-b=d-d+(x-y) → a-x=b-y by intros;omega)
    _ _ _ _ _ e

theorem turn_sum (c : Closed h v) (pos : 0<m)
    (x : tot h-tot v=(m+1:Int)*n) (y : tot v=m*w) (r : Fin m) :
    sumTurn h r = flux h v (top m) r + (n+w) := by
  let f := fun r => sumTurn h r - flux h v (top m) r
  have a : tot (fun _ : Fin m => f r) = tot f :=
    teq (fun s => rconst (f:=f) (turn_fix c) r s)
  have b' : tot (sumTurn h)=tot h := by
    unfold sumTurn
    rw [tswap (fun r p => h (tau (p,r)))]
    exact (grid (fun u => h (tau u))).symm.trans (shift tt tt h)
  unfold f at a
  rw [const_sum,tsub,b',horizontal c x] at a
  have b2 : tot h - n = (m:Int)*(n+w) := by
    rw [Int.add_mul,Int.one_mul] at x
    rw [Int.mul_add]
    omega
  rw [b2] at a
  have k := Int.eq_of_mul_eq_mul_left (by omega : (m:Int)≠0) a
  omega
end
end Nearby

namespace Nearby
noncomputable section
open Classical
variable {m : Nat} {h v a b : Weight m} {n w : Int}

def columnPair (h a : Weight m) (p : Col m) :=
  tot (fun r : Fin m => h (p,r) * a (tau (p,r)))

def partialPair (v a b : Weight m) (p : Col m) :=
  tot (fun r : Fin m => before v p r * (a (tau (p,r))-b (tau (p,r))))

def edgePair (v a b : Weight m) (p : Col m) :=
  tot (fun r : Fin m => after v p r * (flux a b (lt p.rev) (rt (hop r p.val))))

def startPair (h v a : Weight m) (p : Col m) :=
  tot (fun r : Fin m => flux h v (top m) r * a (tau (p,r)))

theorem b_columns (h a : Weight m) :
    bracket h a=tot (columnPair h a) := grid _

theorem split_column (c : Closed h v) (d : Closed a b)
    (pos : 0<m) (y : tot v=m*w) (p : Col m) :
    columnPair h a p - columnPair v b p =
    startPair h v a p + edgePair v a b p - partialPair v a b p := by
  have e :
      tot (fun r => after v p (lt r) * a (tau (p,r))) =
      tot (fun r => after v p r * a (tau (p,rt r))) := by
    rw [←rsum (fun r => after v p (lt r) * a (tau (p,r)))]
    simp only [lr]
  have u : edgePair v a b p =
      tot (fun r => after v p (lt r) * a (tau (p,r))) -
      tot (fun r => after v p r * b (tau (p,r))) := by
    rw [e,←tsub]
    apply teq;intro r
    rw [cflow d,lr,Int.mul_sub]
    simp only [tau,hr]
  unfold columnPair startPair partialPair
  rw [u,←tsub,←tsub,←tadd,←tsub]
  apply teq;intro r
  rw [hor_split c pos y]
  unfold after;grind

theorem pass (p : Col m) (ne : p≠top m) :
    edgePair v a b p=partialPair v a b (rt p) := by
  apply teq
  intro r;rw [tau_step p r ne,after_step v p r ne];rfl

theorem edge_end (c : Closed h v) (d : Closed a b) (pos : 0<m)
    (x : tot a-tot b=(m+1:Int)*n) (y : tot v=m*w) :
    edgePair v a b (top m)=w*n := by
  unfold edgePair
  simp only [topv,hcycle,top_rev,lzero,after_top c pos y]
  rw [tmul,rsum,horizontal d x]

theorem total_edge (c : Closed h v) (d : Closed a b) (pos : 0<m)
    (x : tot a-tot b=(m+1:Int)*n) (y : tot v=m*w) :
    tot (edgePair v a b) = tot (partialPair v a b)+w*n := by
  rw [←rsum (partialPair v a b),←single (top m) (w*n),←tadd]
  apply teq;intro p
  by_cases eq : p=top m
  · subst p
    rw [edge_end c d pos x y,rtop,if_pos rfl]
    simp [partialPair,before_zero,tzero]
  · rw [if_neg eq,pass p eq,Int.add_zero]

theorem total_start (c : Closed h v) (d : Closed a b) (pos : 0<m)
    (x : tot h-tot v=(m+1:Int)*n) (x' : tot a-tot b=(m+1:Int)*n) (y' : tot b=m*w) :
    tot (startPair h v a) =
    tot (fun r => flux h v (top m) r * flux a b (top m) r)+n*(n+w) := by
  unfold startPair
  rw [tswap (fun p r => flux h v (top m) r * a (tau (p,r)))]
  have u : ∀ r, tot (fun p : Col m => flux h v (top m) r*a (tau (p,r))) =
      flux h v (top m) r * flux a b (top m) r + flux h v (top m) r*(n+w) := by
    intro r;rw [tmul,←Int.mul_add,←turn_sum d pos x' y'];rfl
  rw [teq u,tadd,tmulR,horizontal c x]

theorem identity (c : Closed h v) (d : Closed a b) (pos : 0<m)
    (x : tot h-tot v=(m+1:Int)*n) (x' : tot a-tot b=(m+1:Int)*n)
    (y : tot v=m*w) (y' : tot b=m*w) :
    bracket h a - bracket v b = n*n+2*n*w+
      tot (fun r => flux h v (top m) r * flux a b (top m) r) := by
  rw [b_columns,b_columns,←tsub,teq (split_column c d pos y),tsub,tadd,
    total_edge c d pos x' y,total_start c d pos x x' y']
  grind

end
end Nearby

namespace Nearby
noncomputable section
open Classical
variable {m : Nat}

def rise (f : Weight m) : Weight m := fun u => f (u.1,rt u.2)
def next (f : Weight m) : Weight m := fun u => f (rt u.1,u.2)
def under (f : Weight m) : Weight m := fun u => f (rt u.1,lt u.2)

theorem trise (f : Weight m) : tot (rise f) = tot f :=
  shift (g:=fun u : Site m => (u.1,rt u.2)) (h:=fun u => (u.1,lt u.2))
    (by intro u;simp) (by intro u;simp) f
theorem tnext (f : Weight m) : tot (next f) = tot f :=
  shift (g:=fun u : Site m => (rt u.1,u.2)) (h:=fun u => (lt u.1,u.2))
    (by intro u;simp) (by intro u;simp) f
theorem tunder (f : Weight m) : tot (under f) = tot f :=
  shift (g:=fun u : Site m => (rt u.1,lt u.2)) (h:=fun u => (lt u.1,rt u.2))
    (by intro u;simp) (by intro u;simp) f

theorem riseB (f g : Weight m) : bracket (rise f) g =
    tot (fun u : Site m => f u * g (tau (u.1,lt u.2))) := by
  rw [←trise (fun u : Site m => f u * g (tau (u.1,lt u.2)))]
  unfold bracket rise
  apply teq;intro u;simp only [lr]

theorem nextB (f g : Weight m) : bracket (next f) g =
    tot (fun u : Site m => f u * g (tau (lt u.1,u.2))) := by
  rw [←tnext (fun u : Site m => f u * g (tau (lt u.1,u.2)))]
  unfold bracket next
  apply teq;intro u;simp only [lr]

theorem underB (f g : Weight m) : bracket (under f) g =
    tot (fun u : Site m => f u * g (tau (lt u.1,rt u.2))) := by
  rw [←tunder (fun u : Site m => f u * g (tau (lt u.1,rt u.2)))]
  unfold bracket under
  apply teq;intro u;simp only [lr,rl]

theorem both_rise (f g : Weight m) : bracket (rise f) (rise g)=bracket f g := by
  rw [riseB];unfold bracket; apply teq; intro u
  simp [rise,tau]

def Bit (x : Int) := 0≤x ∧ x≤1

structure Chart (m : Nat) where
  R : Weight m
  L : Weight m
  U : Weight m
  V : Weight m
  A : Weight m
  B : Weight m
  rBit : ∀ x, Bit (R x)
  lBit : ∀ x, Bit (L x)
  uBit : ∀ x, Bit (U x)
  vBit : ∀ x, Bit (V x)
  aBit : ∀ x, Bit (A x)
  bBit : ∀ x, Bit (B x)
  vertU : ∀ x, U x*U (tau x)=0
  vertV : ∀ x, V x*V (tau x)=0
  noUp : ∀ r, U (0,r)=0 ∧ U (top m,r)=0
  flow : ∀ p r, R (p,r) + L (rt p,r) + U (rt p,lt r) + V (p,r) +
        A (rt (rt p),lt r) + B (p,rt r) =
        R (rt p,r) + L (p,r) + U (p,r) + V (rt p,lt r) + A (p,r) + B (p,r)
  cap : ∀ p r, R (rt p,r) + L (p,r) + U (p,r) + V (rt p,lt r) + A (p,r) + B (p,r) ≤ 1

namespace Chart
variable (z : Chart m)
def H : Weight m := fun u => z.R u-z.L u-z.B u-z.A u
def H' : Weight m := fun u => z.R u-z.L u-z.B u-under z.A u
def W : Weight m := fun u => z.U u-z.V u-rise z.B u+next z.A u
def W' : Weight m := fun u => z.U u-z.V u-rise z.B u+z.A u
def back := tot z.L + tot z.A + tot z.B
def north := tot z.U-tot z.V-tot z.B+tot z.A

theorem enter (p : Col m) (r : Fin m) :
    z.R (p,r)+z.L (rt p,r)+z.U (rt p,lt r)+z.V (p,r)+
    z.A (rt (rt p),lt r)+z.B (p,rt r) ≤ 1 :=
  by rw [z.flow];exact z.cap p r

theorem closed : Closed z.H z.W := by
  intro p r;have e := z.flow p r
  simp only [flux,H,W,rise,next,rl];omega

theorem closed' : Closed z.H' z.W' := by
  intro p r;have e := z.flow p r
  simp only [flux,H',W',rise,under,rl];omega

theorem hSum : tot z.H=tot z.R-z.back := by
  unfold H;simp only [tsub,back];omega

theorem hSum' : tot z.H'=tot z.R-z.back := by
  unfold H';simp only [tsub,back,tunder];omega

theorem wSum : tot z.W=z.north := by
  unfold W;simp only [tsub,tadd,north,trise,tnext]

theorem wSum' : tot z.W'=z.north := by
  unfold W';simp only [tsub,tadd,north,trise]

end Chart
end
end Nearby

namespace Nearby
noncomputable section
open Classical
variable {m : Nat}

theorem baddL (f g h : Weight m) :
    bracket (fun x => f x+g x) h=bracket f h+bracket g h := by
  unfold bracket;simp only [Int.add_mul,tadd]
theorem baddR (f g h : Weight m) :
    bracket f (fun x => g x+h x)=bracket f g+bracket f h := by
  unfold bracket;simp only [Int.mul_add,tadd]
theorem bsubL (f g h : Weight m) :
    bracket (fun x => f x-g x) h=bracket f h-bracket g h := by
  unfold bracket;simp only [Int.sub_mul,tsub]
theorem bsubR (f g h : Weight m) :
    bracket f (fun x => g x-h x)=bracket f g-bracket f h := by
  unfold bracket;simp only [Int.mul_sub,tsub]
theorem bnon {f g : Weight m} (a : ∀ x, Bit (f x)) (b : ∀ x, Bit (g x)) :
    0≤bracket f g := by
  rw [←tzero (X:=Site m)]
  apply tle;intro u
  exact Int.mul_nonneg (a _).1 (b _).1
theorem bseam {f g : Weight m} (a : ∀ x, Bit (f x)) (b : ∀ x, Bit (g x)) :
    tot (fun r => f (0,r) * g (top m,r)) ≤ bracket f g := by
  unfold bracket;rw [grid]
  rw [←single (0:Col m) (tot (fun r => f (0,r)*g (top m,r)))]
  apply tle;intro p;split
  next e => subst p;simp
  next => rw [←tzero (X:=Fin m)];apply tle;intro r;exact Int.mul_nonneg (a _).1 (b _).1

namespace Chart
variable (z : Chart m)
def correction := tot (fun r => z.A (0,r)*(1-z.A (0,lt r)))
def rebate := tot (fun r => z.A (0,r)*(z.L (top m,r)+z.B (top m,r)))
def saveL : Weight m := fun x => 2*(z.L x*(1-z.R (tau x)))
def saveB : Weight m := fun x => 2*(z.B x*(1-z.R (tau x)-z.V (tau (x.1,lt x.2))))
def save1 : Weight m := fun x => z.A x*(1-z.R (tau x)-z.U (tau (lt x.1,x.2)))
def save2 : Weight m := fun x => z.A x*(1-z.R (tau (lt x.1,rt x.2))-z.U (tau x))
def saved := tot z.saveL+tot z.saveB+tot z.save1+tot z.save2+z.rebate
def bill :=
    2*bracket z.L z.R+2*bracket z.B z.R+2*bracket (rise z.B) z.V+
    bracket z.A z.R+bracket (next z.A) z.U+bracket (under z.A) z.R+bracket z.A z.U

theorem saving_eq : z.saved=2*z.back-z.bill+z.rebate := by
  unfold saved back bill saveL saveB save1 save2
  rw [riseB,nextB,underB]
  simp only [Int.mul_sub,Int.mul_one,tsub,tmul,bracket]
  omega

theorem sing_sq {x : Int} (h : Bit x) : x*x=x := by
  have a : x=0 ∨ x=1 := by unfold Bit at h;omega
  rcases a with a|a <;> rw [a] <;> decide

theorem sameA :
    bracket (next z.A) z.A - bracket z.A (under z.A) = z.correction := by
  rw [nextB];unfold bracket correction
  rw [←tsub,grid,←single (0:Col m) (tot (fun r => z.A (0,r)*(1-z.A (0,lt r))))]
  apply teq;intro p
  by_cases h : p=0
  · subst p;rw [if_pos rfl]
    apply teq;intro r
    simp only [lzero,tau_top,tau_zero,under,rtop,sing_sq (z.aBit _),Int.mul_sub,Int.mul_one]
  · rw [if_neg h];apply Eq.trans _ (tzero (X:=Fin m))
    apply teq;intro r
    rw [tau_ltCol p r h];simp only [under,tau,Int.sub_self]

theorem rebate_le : z.rebate ≤ bracket z.A z.L+bracket z.A z.B := by
  unfold rebate;simp only [Int.mul_add,tadd]
  exact Int.add_le_add (bseam z.aBit z.lBit) (bseam z.aBit z.bBit)

theorem uu : bracket z.U z.U=0 := (teq z.vertU).trans tzero
theorem vv : bracket z.V z.V=0 := (teq z.vertV).trans tzero

theorem expand :
    bracket z.R z.R-2*z.back+z.saved-z.correction ≤
      bracket z.H z.H'-bracket z.W z.W' := by
  have nb : ∀ x, Bit (rise z.B x) := fun _ => z.bBit _
  have na : ∀ x, Bit (next z.A x) := fun _ => z.aBit _
  have ua : ∀ x, Bit (under z.A x) := fun _ => z.aBit _
  have h1 := bnon z.lBit z.lBit
  have h2 := bnon z.lBit z.bBit
  have h3 := bnon z.lBit ua
  have h4 := bnon z.bBit ua
  have h5 := bnon z.uBit z.vBit
  have h6 := bnon z.uBit nb
  have h7 := bnon z.vBit z.aBit
  have h8 := bnon na z.vBit
  have h9 := bnon nb z.aBit
  have h10 := bnon na nb
  rw [z.saving_eq]
  unfold H H' W W' bill
  simp only [baddL,bsubL,baddR,bsubR,both_rise,z.uu,z.vv]
  rw [bsym z.R z.L,bsym z.R z.B,bsym z.R (under z.A),bsym z.B z.L,
      bsym z.V z.U,bsym (rise z.B) z.U,bsym z.V (rise z.B),bsym z.U z.A]
  have e := z.rebate_le
  have a := z.sameA
  omega
end Chart
end
end Nearby

namespace Nearby
noncomputable section
open Classical
variable {m : Nat}

theorem spare (a b : Int) (ba : Bit a) (bb : Bit b) (small : a+b≤1) :
    a*(1-b)=a := by
  unfold Bit at *
  have e : a=0 ∨ b=0 := by omega
  rcases e with e|e <;> simp [e]

theorem local_bound (b l u d j c s o e f : Int)
    (b0 : 0≤b) (l0 : 0≤l) (u0 : 0≤u) (d0 : 0≤d) (bj : Bit j)
    (c0 : 0≤c) (cs : c≤s) (o0 : 0≤o) (e0 : 0≤e) (f0 : 0≤f)
    (ef : b+l+u≤s+o+e+f) (cap : s+o+e+f≤1) :
    (s-l-u-d)*(s-l-u-j) + d*(1-j) - (s-l-u-d) ≤
      2*l+2*(o+e)+f*(u+l+d)+u*(j+f)+d*(o+e)+2*d-d*b-j*c := by
  let g := s+o+e+f
  have low := Int.mul_nonneg d0 (show 0 ≤ g-b-l-u by unfold g;omega)
  have last := Int.mul_nonneg bj.1 (show 0 ≤ s-c by omega)
  have ss := Chart.sing_sq (x:=s) (by unfold Bit;omega)
  have q := Chart.sing_sq (x:=l+u) (by unfold Bit;omega)
  have rest : 0 ≤ 2*(o+e)*(1-u)+2*u*(g-1)+l*(f+2*s-j) := by
    have hi := bj.2
    unfold g
    by_cases hu : u=1
    · have eq : l=0 := by omega
      rw [hu,eq];simp;omega
    · have eq : u=0 := by omega
      by_cases hl : l=1
      · rw [eq,hl];simp;omega
      · rw [eq,show l=0 by omega];simp;omega
  have e1 := Int.add_nonneg (Int.add_nonneg rest low) last
  unfold g at e1
  have id :
      2*l+2*(o+e)+f*(u+l+d)+u*(j+f)+d*(o+e)+2*d-d*b-j*c -
        ((s-l-u-d)*(s-l-u-j) + d*(1-j) - (s-l-u-d)) =
      2*(o+e)*(1-u)+2*u*(g-1)+l*(f+2*s-j)+d*(g-b-l-u)+j*(s-c) := by
    unfold g;grind
  unfold g at id;omega

namespace Chart
variable (z : Chart m)

theorem incoming (p : Col m) (r : Fin m) :
    z.R (p,r)+z.L (rt p,r)+z.U (rt p,lt r)+z.A (rt (rt p),lt r)≤1 := by
  have h := z.enter p r
  have i := (z.vBit (p,r)).1
  have j := (z.bBit (p,rt r)).1;omega

theorem outgoing (p : Col m) (r : Fin m) :
    z.R (rt p,r)+z.L (p,r)+z.U (p,r)+z.A (p,r)≤1 := by
  have h := z.cap p r
  have i := (z.vBit (rt p,lt r)).1
  have j := (z.bBit (p,r)).1;omega

theorem nonL (x : Site m) : 0≤z.saveL x := by
  apply Int.mul_nonneg (by decide : (0:Int)≤2)
  apply Int.mul_nonneg (z.lBit _).1
  have := (z.rBit (tau x)).2;omega

theorem nonB (x : Site m) : 0≤z.saveB x := by
  apply Int.mul_nonneg (by decide : (0:Int)≤2)
  apply Int.mul_nonneg (z.bBit _).1
  rcases x with ⟨p,r⟩
  simp only [tau,hl]
  have h := z.cap (lt p.rev) (hop r p.val)
  rw [rl] at h
  have a := (z.lBit (lt p.rev,hop r p.val)).1
  have b := (z.uBit (lt p.rev,hop r p.val)).1
  have c := (z.aBit (lt p.rev,hop r p.val)).1
  have d := (z.bBit (lt p.rev,hop r p.val)).1
  omega

theorem non1 (x : Site m) : 0≤z.save1 x := by
  apply Int.mul_nonneg (z.aBit _).1
  rcases x with ⟨p,r⟩
  by_cases h : p=0
  · subst p
    simp only [lzero,tau_top,tau_zero,(z.noUp _).1]
    have := (z.rBit (top m,r)).2;omega
  · rw [tau_ltCol p r h]
    have i := z.incoming p.rev (hop r p.val)
    have l := (z.lBit (rt p.rev,hop r p.val)).1
    have u := (z.aBit (rt (rt p.rev),lt (hop r p.val))).1
    simp only [tau];omega

theorem non2 (x : Site m) : 0≤z.save2 x := by
  apply Int.mul_nonneg (z.aBit _).1
  rcases x with ⟨p,r⟩
  by_cases h : p=0
  · subst p
    simp only [lzero,tau_top,tau_zero,(z.noUp _).2]
    have := (z.rBit (0,rt r)).2;omega
  · rw [tau_ltCol p (rt r) h]
    have i := z.outgoing p.rev (hop r p.val)
    have l := (z.lBit (p.rev,hop r p.val)).1
    have u := (z.aBit (p.rev,hop r p.val)).1
    simp only [tau,hr,lr];omega

end Chart
end
end Nearby

namespace Nearby
noncomputable section
open Classical
variable {m : Nat}

theorem neq0 (pos : 0<m) : top m≠0 := by
  intro e;have := congrArg Fin.val e
  rw [topv,Fin.val_zero] at this;omega

theorem rowOne (pos : 0<m) (r : Fin m) :
    tau (rt 0,lt r)=(lt (top m),r) := by
  have q := tau_step 0 (lt r) (Ne.symm (neq0 pos))
  simpa only [zero_rev,Fin.val_zero,h0,rl] using q

theorem beforeEnd (pos : 0<m) (r : Fin m) :
    tau (lt (top m),r)=(rt 0,lt r) := by
  simpa only [top_rev,topv,hcycle] using tau_ltCol (top m) r (neq0 pos)

namespace Chart
variable (z : Chart m)
def s (r : Fin m) := z.R (0,r)+z.V (0,lt r)
def u (r : Fin m) := z.A (rt 0,lt r)
def f (r : Fin m) := z.A (top m,r)
def l (r : Fin m) := z.L (0,r)
def d (r : Fin m) := z.A (0,r)
def o (r : Fin m) := z.L (top m,r)
def e (r : Fin m) := z.B (top m,r)
def b (r : Fin m) := z.R (top m,r)

theorem law (r : Fin m) :
    z.b r+z.l r+z.u r+z.V (top m,r)+z.B (top m,rt r) =
        z.s r+z.o r+z.e r+z.f r := by
  have a := z.flow (top m) r
  simp only [rtop,(z.noUp _).1,(z.noUp _).2] at a
  unfold b l u s o e f;omega

theorem flowLe (r : Fin m) : z.b r+z.l r+z.u r≤z.s r+z.o r+z.e r+z.f r := by
  have a := z.law r
  have c := (z.vBit (top m,r)).1
  have x := (z.bBit (top m,rt r)).1
  omega

theorem topCap (r : Fin m) : z.s r+z.o r+z.e r+z.f r≤1 := by
  have a := z.cap (top m) r
  simp only [rtop,(z.noUp _).2] at a
  unfold s o e f;omega

theorem smCap (r : Fin m) : z.b r+z.l r+z.u r≤1 :=
  Int.le_trans (z.flowLe r) (z.topCap r)

theorem alpha (r : Fin m) :
    flux z.H z.W (top m) r=z.s r-z.l r-z.u r-z.d r := by
  have a := z.law r
  simp only [flux,H,W,rise,next,rtop,(z.noUp _).2]
  unfold d;unfold b o e f at a;omega
theorem beta (r : Fin m) :
    flux z.H' z.W' (top m) r=z.s r-z.l r-z.u r-z.d (lt r) := by
  have a := z.law r
  simp only [flux,H',W',rise,under,rtop,(z.noUp _).2]
  unfold d;unfold b o e f at a;omega

theorem lzero_rebate (r : Fin m) : z.saveL (0,r)=2*z.l r := by
  have hb := z.smCap r
  have q : 0≤z.u r := (z.aBit _).1
  simp only [saveL,tau_zero]
  rw [spare _ _ (z.lBit _) (z.rBit _) (by unfold b l at hb;omega)];rfl

theorem left_rebate (r : Fin m) :
    z.saveL (top m,r)+z.saveB (top m,r)=2*(z.o r+z.e r) := by
  have h := z.topCap r
  have a : 0≤z.f r := (z.aBit _).1
  have g : 0≤z.o r := (z.lBit _).1
  have k : 0≤z.e r := (z.bBit _).1
  have i := (z.vBit (0,lt r)).1
  have j := (z.rBit (0,r)).1
  unfold s at h
  unfold saveL saveB
  simp only [tau_top]
  rw [show 1-z.R (0,r)-z.V (0,lt r)=1-z.s r by unfold s;omega]
  rw [spare _ _ (z.lBit _) (z.rBit _) (by unfold o at h;omega),
      spare _ _ (z.bBit _) (show Bit (z.s r) by unfold s Bit;omega)
        (by unfold e at h;unfold s;omega)]
  unfold o e;omega

theorem tip1 (pos : 0<m) (r : Fin m) : z.f r*z.u r≤z.save1 (top m,r) := by
  have h := z.topCap r
  have g : 0≤z.o r := (z.lBit _).1
  have k : 0≤z.e r := (z.bBit _).1
  have i := (z.vBit (0,lt r)).1
  have j := (z.rBit (0,r)).1
  have y := z.outgoing (rt 0) (lt r)
  have x := (z.rBit (rt (rt 0),lt r)).1
  have x' := (z.lBit (rt 0,lt r)).1
  unfold s at h
  simp only [save1,tau_top,beforeEnd pos]
  by_cases w : z.f r=0
  · unfold f at w;rw [w,show z.f r=0 from w];simp
  have := (z.aBit (top m,r)).1
  unfold f at w h ⊢;unfold u
  apply Int.mul_le_mul_of_nonneg_left _ this;omega

theorem tip2 (pos : 0<m) (r : Fin m) : z.f r*(z.l r+z.d r)≤z.save2 (top m,r) := by
  have h := z.outgoing 0 r
  have i := (z.uBit (0,r)).1
  simp only [save2,tau_top,beforeEnd pos,lr,(z.noUp _).1]
  apply Int.mul_le_mul_of_nonneg_left _ (z.aBit _).1
  unfold l d;omega

theorem prev1 (pos : 0<m) (r : Fin m) :
    z.u r*z.d (lt r)≤z.save1 (rt 0,lt r) := by
  have h := z.incoming (lt (top m)) r
  rw [rl,rtop] at h
  have o := (z.lBit (top m,r)).1
  have v := (z.uBit (top m,lt r)).1
  unfold save1
  simp only [rowOne pos,lr,tau_zero,(z.noUp _).2]
  apply Int.mul_le_mul_of_nonneg_left _ (z.aBit _).1
  unfold d;omega

theorem prev2 (pos : 0<m) (r : Fin m) : z.u r*z.f r≤z.save2 (rt 0,lt r) := by
  have h := z.incoming (lt (lt (top m))) (rt r)
  rw [rl,rl,lr] at h
  have a := (z.rBit (lt (lt (top m)),rt r)).1
  have i := (z.lBit (lt (top m),rt r)).1
  have y := z.smCap r
  have l0 : 0≤z.l r := (z.lBit _).1
  have b0 : 0≤z.b r := (z.rBit _).1
  have u0 : 0≤z.u r := (z.aBit _).1
  simp only [save2,rowOne pos,lr,rl,tau_zero]
  by_cases w : z.u r=0
  · unfold u at w;rw [w,show z.u r=0 from w];simp
  apply Int.mul_le_mul_of_nonneg_left _ u0
  unfold b at y b0;unfold f;omega

theorem mid1 (r : Fin m) : z.save1 (0,r)=z.d r*(1-z.b r) := by
  simp only [save1,tau_zero,lzero,tau_top,(z.noUp _).1,Int.sub_zero];rfl

theorem mid2 (r : Fin m) : z.save2 (0,r)=z.d r*(1-z.R (0,rt r)) := by
  simp only [save2,tau_zero,lzero,tau_top,(z.noUp _).2,Int.sub_zero];rfl
end Chart
end
end Nearby

namespace Nearby
noncomputable section
open Classical
variable {m : Nat}

theorem three_cols (f : Weight m) (hm : 2≤m) (nf : ∀ x,0≤f x) :
    tot (fun r => f (0,r)) + tot (fun r => f (top m,r)) +
      tot (fun r => f (rt 0,lt r)) ≤ tot f := by
  let g := fun p => tot (fun r => f (p,r))
  have hp : (rt (0:Col m)).val=1 := by rw [rtv,Fin.val_zero];split <;> omega
  have a := neq0 (by omega : 0<m)
  have b : rt (0:Col m) ≠ 0 := by
    intro h;rw [h,Fin.val_zero] at hp;omega
  have c : rt (0:Col m) ≠ top m := by
    intro h;rw [h,topv] at hp;omega
  rw [lsum (fun r => f (rt 0,r)),grid]
  change g 0+g (top m)+g (rt 0)≤tot g
  rw [←single (0:Col m) (g 0),←single (top m) (g (top m)),←single (rt (0:Col m)) (g (rt 0)),
      ←tadd,←tadd]
  apply tle;intro i
  have nn : 0≤g i := by
    rw [←tzero (X:=Fin m)];exact tle (fun r => nf (i,r))
  split <;> split <;> split <;> grind

theorem cols_two (f : Weight m) (hm : 2≤m) (nf : ∀ x,0≤f x) :
    tot (fun r => f (0,r)) + tot (fun r => f (top m,r)) ≤ tot f := by
  have a : 0≤tot (fun r => f (rt 0,lt r)) := by
    rw [←tzero (X:=Fin m)];exact tle (fun r => nf _)
  have := three_cols f hm nf;omega

namespace Chart
variable (z : Chart m)
def cost (r : Fin m) :=
  flux z.H z.W (top m) r*flux z.H' z.W' (top m) r+
  z.d r*(1-z.d (lt r))-flux z.H z.W (top m) r

def income (r : Fin m) :=
  z.saveL (0,r)+(z.saveL (top m,r)+z.saveB (top m,r))+
  z.save1 (top m,r)+z.save2 (top m,r)+z.save1 (rt 0,lt r)+z.save2 (rt 0,lt r)+
  z.d r*(z.o r+z.e r)+z.save1 (0,r)+z.save2 (0,lt r)

theorem paid (hm : 0<m) (r : Fin m) :
    z.cost r ≤ z.income r + (z.d r-z.d (lt r)) := by
  have k : z.R (0,r)≤z.s r := by
    have := (z.vBit (0,lt r)).1;unfold s;omega
  have h := local_bound (z.b r) (z.l r) (z.u r) (z.d r) (z.d (lt r))
    (z.R (0,r)) (z.s r) (z.o r) (z.e r) (z.f r)
    (z.rBit _).1 (z.lBit _).1 (z.aBit _).1 (z.aBit _).1 (z.aBit _)
    (z.rBit _).1 k (z.lBit _).1 (z.bBit _).1 (z.aBit _).1
    (z.flowLe r) (z.topCap r)
  unfold cost income
  rw [alpha,beta,lzero_rebate,left_rebate,mid1,mid2,rl]
  have a := z.tip1 hm r
  have b := z.tip2 hm r
  have c := z.prev1 hm r
  have d := z.prev2 hm r
  simp only [Int.mul_add,Int.mul_sub,Int.mul_one] at h a b c d ⊢
  omega

theorem income_le (hm : 2≤m) : tot z.income ≤ z.saved := by
  have l := cols_two _ hm z.nonL
  have b := cols_two _ hm z.nonB
  have u := three_cols _ hm z.non1
  have v := three_cols _ hm z.non2
  have extra : 0≤tot (fun r => z.saveB (0,r)) := by
    rw [←tzero (X:=Fin m)];apply tle;intro r;exact z.nonB _
  have end2 := lsum (fun r => z.save2 (0,r))
  unfold income saved
  simp only [tadd]
  have reb : tot (fun r => z.d r*(z.o r+z.e r))=z.rebate := rfl
  rw [reb];omega

theorem cost_le (hm : 2≤m) :
    tot (fun r => flux z.H z.W (top m) r*flux z.H' z.W' (top m) r)+
      z.correction-tot (flux z.H z.W (top m)) ≤ z.saved := by
  have q := tle (z.paid (by omega))
  rw [tadd,tsub z.d (fun r => z.d (lt r)),lsum z.d] at q
  have eq : tot z.cost=tot (fun r => flux z.H z.W (top m) r*flux z.H' z.W' (top m) r)+
      z.correction-tot (flux z.H z.W (top m)) := by
    unfold cost;rw [tsub,tadd];rfl
  have i := z.income_le hm;omega

theorem intersection_bound (hm : 2≤m) {n w : Int}
    (nh : tot z.R-z.back-z.north=(m+1:Int)*n)
    (wh : z.north=m*w) :
    bracket z.R z.R-2*z.back ≤ n*n+2*n*w+n := by
  have x : tot z.H-tot z.W=(m+1:Int)*n := by rw [z.hSum,z.wSum,nh]
  have x' : tot z.H'-tot z.W'=(m+1:Int)*n := by rw [z.hSum',z.wSum',nh]
  have i := identity z.closed z.closed' (by omega) x x' (z.wSum.trans wh) (z.wSum'.trans wh)
  have l := z.cost_le hm
  rw [horizontal z.closed x] at l
  have e := z.expand;omega

theorem charge_bound (hm : 2≤m) {n w : Int}
    (nh : tot z.R-z.back-z.north=(m+1:Int)*n)
    (wh : z.north=m*w) (eq : n+w=1) :
    2*(m:Int)+w*(w-1) ≤ 2*tot z.R-bracket z.R z.R := by
  have i := z.intersection_bound hm nh wh
  have h : n*n+2*n*w+n=2-w-w*w := by rw [show n=1-w by omega];grind
  have e : tot z.R-z.back=m+1-w := by
    rw [show n=1-w by omega,wh] at nh
    simp only [Int.mul_sub,Int.add_mul,Int.mul_one,Int.one_mul] at nh;omega
  rw [Int.mul_sub,Int.mul_one];omega

theorem area_bound (hm : 2≤m) {n w : Int}
    (nh : tot z.R-z.back-z.north=(m+1:Int)*n)
    (wh : z.north=m*w) (eq : n+w=1) :
    2*(m:Int) ≤ 2*tot z.R-bracket z.R z.R := by
  have a := z.charge_bound hm nh wh eq
  have k : 0≤w*(w-1) := by
    by_cases e : 0<w
    · exact Int.mul_nonneg (by omega) (by omega)
    · have q := Int.mul_nonneg (show 0≤-w by omega) (show 0≤-(w-1) by omega)
      rwa [Int.neg_mul,Int.mul_neg,Int.neg_neg] at q
  omega

end Chart
end
end Nearby

namespace Nearby
noncomputable section
open Classical
variable {m : Nat}

inductive Kind where
  | R | L | U | V | A | B
  deriving DecidableEq
open Kind
abbrev Leg (m : Nat) := Kind × Site m
def src : Leg m → Site m
| (.R,p,r) => (lt p,r)
| (.V,p,r) => (lt p,rt r)
| (_,p,r) => (p,r)
def dst : Leg m → Site m
| (.L,p,r) => (lt p,r)
| (.U,p,r) => (lt p,rt r)
| (.A,p,r) => (lt (lt p),rt r)
| (.B,p,r) => (p,lt r)
| (_,p,r) => (p,r)
def dx : Kind → Int
| R => 1
| L | A | B => -1
| U | V => 0
def dy : Kind → Int
| U | A => 1
| V | B => -1
| R | L => 0
def move (e : Leg m) : Int := (m:Int)*dx e.1+dy e.1

structure Gates (m : Nat) where
  hole : Site m → Prop
  up : Site m → Prop
  dn : Site m → Prop
  mirror : ∀ x, hole x → hole (tau x)
  exU : ∀ x, up x → ¬ up (tau x)
  exV : ∀ x, dn x → ¬ dn (tau x)
  up0 : ∀ r, ¬ up (0,r)
  upM : ∀ r, ¬ up (top m,r)

variable (g : Gates m)
def Allowed : Leg m → Prop
| (.R,x) => g.hole x
| (.U,x) => g.up x
| (.V,x) => g.dn x
| _ => True

inductive Trail (E : Leg m → Prop) : Site m → Site m → List (Leg m) → Prop
| nil (x) : Trail E x x []
| step (e : Leg m) {t L} (good : E e) (rest : Trail E (dst e) t L) :
    Trail E (src e) t (e::L)

variable {E F : Leg m → Prop} {x y z : Site m} {l k : List (Leg m)}

theorem Trail.append (a : Trail E x y l) (b : Trail E y z k) :
    Trail E x z (l++k) := by
  induction a with
  | nil => exact b
  | step e _ _ ih => exact .step e ‹_› (ih b)

theorem Trail.change (a : Trail E x y l) (i : ∀ e, E e → F e) : Trail F x y l := by
  induction a with
  | nil => exact .nil _
  | step e good _ ih => exact .step e (i e good) ih

theorem Trail.all (a : Trail E x y l) : ∀ e ∈ l, E e := by
  induction a with
  | nil => simp
  | step e good _ ih =>
    intro b hb;rcases List.mem_cons.mp hb with h|h
    · exact h.symm ▸ good
    · exact ih b h

def Fresh (l : List (Leg m)) (x : Site m) := (l.map src ++ [x]).Nodup

theorem Trail.suffix (a : Trail E x y l) (nd : Fresh l y)
    (h : z ∈ l.map src ++ [y]) : ∃ k, Trail E z y k ∧ Fresh k y := by
  induction a with
  | nil =>
    simp at h;subst z;exact ⟨[],.nil _,by simp [Fresh]⟩
  | step e he tl ih =>
    simp only [List.map_cons,List.cons_append,List.mem_cons] at h
    rcases h with rfl|h
    · exact ⟨_,.step _ he tl,nd⟩
    · unfold Fresh at nd
      simp only [List.map_cons,List.cons_append,List.nodup_cons] at nd
      exact ih nd.2 h

theorem Trail.shorten (a : Trail E x y l) : ∃ k, Trail E x y k ∧ Fresh k y := by
  induction a with
  | nil => exact ⟨[],.nil _,by simp [Fresh]⟩
  | @step e y _ he _ ih =>
    obtain ⟨k,t,nd⟩ := ih
    by_cases q : src e ∈ k.map src ++ [y]
    · exact t.suffix nd q
    · refine ⟨_,.step _ he t,?_⟩
      simp only [Fresh,List.map_cons,List.cons_append,List.nodup_cons]
      exact ⟨q,nd⟩

def Wire (g : Gates m) (pot : Weight m) (e : Leg m) :=
  Allowed g e ∧ move e = pot (dst e)-pot (src e)
def Reach (g : Gates m) (pot : Weight m) (x y : Site m) :=
  ∃ l, Trail (Wire g pot) x y l

variable {g : Gates m} {pot : Weight m}

theorem Reach.step (a : Reach g pot x y) (e : Leg m) (eq : y=src e)
    (to : z=dst e) (ok : Wire g pot e) : Reach g pot x z := by
  subst y z
  obtain ⟨l,h⟩ := a
  exact ⟨_,h.append (.step e ok (.nil _))⟩

theorem Reach.chain (a : Reach g pot x y) (b : Reach g pot y z) : Reach g pot x z := by
  obtain ⟨l,h⟩ := a
  obtain ⟨k,p⟩ := b
  exact ⟨_,h.append p⟩

theorem Trail.telescope (a : Trail (Wire g pot) x y l) :
    acc l move = pot y-pot x := by
  induction a with
  | nil => simp [acc]
  | step e he _ ih =>
    rw [acc,he.2,ih];omega

structure Circuit (g : Gates m) where
  legs : List (Leg m)
  root : Site m
  trail : Trail (Allowed g) root root legs
  distinct : (legs.map src).Nodup
  score : acc legs move=(m:Int)*(m+1)

theorem loop (e : Leg m) (good : Allowed g e)
    (bonus : move e=pot (dst e)-pot (src e)+(m:Int)*(m+1))
    (h : Reach g pot (dst e) (src e)) : Nonempty (Circuit g) := by
  obtain ⟨_,t⟩ := h
  obtain ⟨k,b,nd⟩ := t.shorten
  have w := b.change (F:=Allowed g) (fun _ x => x.1)
  refine ⟨⟨k++[e],dst e,w.append (.step _ good (.nil _)),?_,?_⟩⟩
  · simpa [Fresh] using nd
  · rw [acc_more,b.telescope,acc,bonus,acc];omega

end
end Nearby

namespace Nearby
noncomputable section
open Classical Kind
variable {m : Nat} {g : Gates m} {X : Type} [DecidableEq X]

def hits (l : List X) (x : X) : Int := acc l (fun y => if y=x then 1 else 0)
theorem misses (l : List X) (x : X) (n : x ∉ l) : hits l x=0 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    have h : y≠x := fun e => n (by simp [e])
    change (if y=x then (1:Int) else 0)+hits ys x=0
    rw [if_neg h,ih (fun u => n (by simp [u])),Int.zero_add]

theorem bit_hits {l : List X} (nd : l.Nodup) (x : X) : Bit (hits l x) := by
  induction l with
  | nil => change Bit 0;exact ⟨by decide,by decide⟩
  | cons y ys ih =>
    obtain ⟨hy,ny⟩ := List.nodup_cons.mp nd
    change Bit ((if y=x then (1:Int) else 0)+hits ys x)
    by_cases a : y=x
    · subst x;rw [if_pos rfl,misses ys y hy];exact ⟨by decide,by decide⟩
    · rw [if_neg a,Int.zero_add];exact ih ny

omit [DecidableEq X] in
theorem ndmap {Y : Type} {f : X → Y} {l : List X} (nd : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    exact List.nodup_cons.mpr ⟨fun u => nd.1 (List.mem_map.mpr ⟨x,u,rfl⟩),ih nd.2⟩

omit [DecidableEq X] in
theorem aeq {f h : X → Int} (l : List X) (eq : ∀ x, f x=h x) : acc l f=acc l h :=
  congrArg (acc l) (funext eq)

def amount (l : List (Leg m)) (k : Kind) : Weight m := fun x => hits l (k,x)

theorem launch (l : List (Leg m)) (p : Col m) (r : Fin m) :
    amount l R (rt p,r)+amount l L (p,r)+amount l U (p,r)+
    amount l V (rt p,lt r)+amount l A (p,r)+amount l B (p,r)=
    hits (l.map src) (p,r) := by
  unfold amount hits
  rw [acc_map,←acc_sum,←acc_sum,←acc_sum,←acc_sum,←acc_sum]
  apply aeq
  rintro ⟨k,i,j⟩
  have h : i=rt p ↔ lt i=p := ⟨fun e => by simp [e],fun e => by simp [←e]⟩
  have u : j=lt r ↔ rt j=r := ⟨fun e => by simp [e],fun e => by simp [←e]⟩
  cases k <;> simp [src,h,u]

theorem arrive (l : List (Leg m)) (p : Col m) (r : Fin m) :
    amount l R (p,r)+amount l L (rt p,r)+amount l U (rt p,lt r)+
    amount l V (p,r)+amount l A (rt (rt p),lt r)+amount l B (p,rt r)=
    hits (l.map dst) (p,r) := by
  unfold amount hits
  rw [acc_map,←acc_sum,←acc_sum,←acc_sum,←acc_sum,←acc_sum]
  apply aeq
  rintro ⟨k,i,j⟩
  have h (x : Col m) : i=rt x ↔ lt i=x := ⟨fun e => by simp [e],fun e => by simp [←e]⟩
  have h' : lt i=rt p ↔ lt (lt i)=p :=
    ⟨fun e => by rw [e,lr],fun e => by rw [←e,rl]⟩
  have u : j=lt r ↔ rt j=r := ⟨fun e => by simp [e],fun e => by simp [←e]⟩
  have t : j=rt r ↔ lt j=r := ⟨fun e => by simp [e],fun e => by simp [←e]⟩
  cases k <;> simp [dst,h,h',u,t]

theorem balance {l : List (Leg m)} {x y : Site m} {E : Leg m → Prop}
    (t : Trail E x y l) (s : Site m) :
    hits (l.map dst) s-hits (l.map src) s =
    (if y=s then 1 else 0)-(if x=s then 1 else 0) := by
  induction t with
  | nil => simp [hits,acc]
  | step e _ _ ih =>
    unfold hits at *
    simp only [List.map_cons,acc];omega

theorem sum_amount (l : List (Leg m)) (k : Kind) :
    tot (amount l k) = acc l (fun e => if e.1=k then 1 else 0) := by
  unfold amount hits tot
  rw [acc_comm]
  apply aeq
  rintro ⟨q,x⟩
  by_cases h : q=k
  · subst q;rw [if_pos rfl]
    apply Eq.trans _ (single x 1)
    apply aeq;intro y;simp [eq_comm]
  · rw [if_neg h];apply Eq.trans _ (tzero (X:=Site m))
    apply aeq;intro y;simp [h]

theorem score_eq (l : List (Leg m)) :
    (m:Int)*(tot (amount l R)-(tot (amount l L)+tot (amount l A)+tot (amount l B)))+
    (tot (amount l U)-tot (amount l V)-tot (amount l B)+tot (amount l A))=acc l move := by
  simp only [sum_amount]
  induction l with
  | nil => simp [acc]
  | cons x l ih =>
    rcases x with ⟨k,u⟩
    cases k <;> simp only [acc,move,dx,dy] <;> grind

namespace Circuit
variable (c : Circuit g)

theorem bit (k : Kind) (s : Site m) : Bit (amount c.legs k s) :=
  bit_hits (ndmap c.distinct) _
theorem lawful (k : Kind) (s : Site m) (nz : amount c.legs k s≠0) :
    Allowed g (k,s) :=
  c.trail.all _ (Classical.byContradiction fun n => nz (misses c.legs _ n))

def chart : Chart m where
  R := amount c.legs R
  L := amount c.legs L
  U := amount c.legs U
  V := amount c.legs V
  A := amount c.legs A
  B := amount c.legs B
  rBit := c.bit _
  lBit := c.bit _
  uBit := c.bit _
  vBit := c.bit _
  aBit := c.bit _
  bBit := c.bit _
  vertU := by
    intro x
    by_cases a : amount c.legs U x=0
    · rw [a,Int.zero_mul]
    have h : amount c.legs U (tau x)=0 :=
      Classical.byContradiction fun n => g.exU x (c.lawful _ _ a) (c.lawful _ _ n)
    rw [h,Int.mul_zero]
  vertV := by
    intro x
    by_cases a : amount c.legs V x=0
    · rw [a,Int.zero_mul]
    have h : amount c.legs V (tau x)=0 :=
      Classical.byContradiction fun n => g.exV x (c.lawful _ _ a) (c.lawful _ _ n)
    rw [h,Int.mul_zero]
  noUp := by
    intro r
    exact ⟨Classical.byContradiction fun h => g.up0 _ (c.lawful _ _ h),
      Classical.byContradiction fun h => g.upM _ (c.lawful _ _ h)⟩
  flow := by
    intro p r
    rw [arrive,launch]
    have h := balance c.trail (p,r);omega
  cap := by
    intro p r;rw [launch];exact (bit_hits c.distinct _).2

end Circuit
end
end Nearby

namespace Nearby
noncomputable section
open Classical
variable {m : Nat} {g : Gates m}

def shut (g : Gates m) : Weight m := fun x => if g.hole x then 1 else 0

theorem int_vertical {h v : Weight m} (c : Closed h v) (pos : 0<m) :
    ∃ w : Int, tot v=m*w := by
  let f := fun r => tot (fun p => v (p,r))
  have step : ∀ t, f (rt t)=f t := by
    intro t
    have e := teq (fun p => c p (rt t))
    simp only [flux,lr,tsub] at e
    rw [rsum (fun p => h (p,rt t)),rsum (fun p => v (p,t))] at e
    exact (show ∀ a b c : Int, a-b=a-c → b=c by intros;omega) _ _ _ e
  let r : Fin m := ⟨0,pos⟩
  refine ⟨f r,?_⟩
  rw [grid v,tswap (fun p r => v (p,r)),←const_sum m (f r)]
  apply teq;intro i
  exact rconst step i r

namespace Circuit
variable (c : Circuit g)
theorem unit : (m:Int)*(tot c.chart.R-c.chart.back)+c.chart.north=(m:Int)*(m+1) :=
  (score_eq c.legs).trans c.score

theorem route_area (hm : 2≤m) :
    2*(m:Int) ≤ 2*tot c.chart.R-bracket c.chart.R c.chart.R := by
  obtain ⟨w,hw⟩ := int_vertical c.chart.closed (by omega)
  rw [c.chart.wSum] at hw
  have a := c.unit
  rw [hw,←Int.mul_add] at a
  have j := Int.eq_of_mul_eq_mul_left (show (m:Int)≠0 by omega) a
  apply c.chart.area_bound hm (n:=1-w) _ hw (by omega)
  rw [hw,Int.mul_sub,Int.add_mul (m:Int) 1 w,Int.one_mul,Int.mul_one];omega

theorem support (x : Site m) (nz : c.chart.R x≠0) : g.hole x := c.lawful _ _ nz
theorem shut_le (x : Site m) :
    c.chart.R x+c.chart.R (tau x)-c.chart.R x*c.chart.R (tau x) ≤ shut g x := by
  have h := c.chart.rBit x
  have k := c.chart.rBit (tau x)
  unfold Bit at h k
  unfold shut;split
  next =>
    by_cases hh : c.chart.R x=0
    · rw [hh,Int.zero_mul];omega
    · rw [show c.chart.R x=1 by omega,Int.one_mul];omega
  next n =>
    have a : c.chart.R x=0 := Classical.byContradiction fun e => n (c.support x e)
    have b : c.chart.R (tau x)=0 := by
      apply Classical.byContradiction;intro e
      have := g.mirror (tau x) (c.support _ e)
      rw [tt] at this;contradiction
    simp [a,b]

include c in
theorem shut_bound (hm : 2≤m) : 2*(m:Int) ≤ tot (shut g) := by
  have s := tle (c.shut_le)
  rw [tsub,tadd,shift tt tt c.chart.R] at s
  have q := c.route_area hm
  unfold bracket at q;omega

end Circuit

theorem clear (hm : 2≤m) (hh : tot (shut g)<2*(m:Int)) {pot : Weight m}
    (e : Leg m) (ok : Allowed g e)
    (bonus : move e=pot (dst e)-pot (src e)+(m:Int)*(m+1))
    (h : Reach g pot (dst e) (src e)) : False := by
  obtain ⟨c⟩ := loop e ok bonus h
  have := c.shut_bound hm;omega
end
end Nearby

namespace Nearby
noncomputable section
open Classical
variable {m : Nat}
def place (q : Col m) (r : Fin m) : Site m := (hop q (m-1-r.val),r)
def head (x : Site m) := hop x.1 (x.2.val+2)
def slot (x : Site m) := lt (head x)
def cell (j : Col m) (r : Fin m) := place (rt j) r
def pot (x : Site m) := (m:Int)*(head x).val+x.2.val
@[simp] theorem place_row (q : Col m) (r : Fin m) : (place q r).2=r := rfl

@[simp] theorem head_place (q : Col m) (r : Fin m) : head (place q r)=q := by
  have x : m-1-r.val+(r.val+2)=m+1 := by omega
  simp only [head,place,hadd,x,hcycle]

@[simp] theorem place_head (x : Site m) : place (head x) x.2=x := by
  have h : x.2.val+2+(m-1-x.2.val)=m+1 := by omega
  simp only [place,head,hadd,h,hcycle]

@[simp] theorem cell_slot (x : Site m) : cell (slot x) x.2=x := by
  simp only [cell,slot,rl,place_head]

@[simp] theorem slot_cell (j : Col m) (r : Fin m) : slot (cell j r)=j := by
  simp only [cell,slot,head_place,lr]

@[simp] theorem pot_place (q : Col m) (r : Fin m) :
    pot (place q r)=(m:Int)*q.val+r.val := by simp [pot]

theorem pl_L (q : Col m) (r : Fin m) :
    (place (lt q) r).1 = lt (place q r).1 := hl q _

theorem pl_R (q : Col m) (r : Fin m) :
    (place (rt q) r).1 = rt (place q r).1 := hr q _

theorem pl_U (q : Col m) (r : Fin m) (h : r.val+1<m) :
    (place q (rt r)).1=lt (place q r).1 := by
  have e : m-1-r.val=m-1-(rt r).val+1 := by rw [rtv];split <;> omega
  simp only [place];rw [e,hop,lr]

theorem pl_A (q : Col m) (r : Fin m) (h : r.val+1=m) :
    (place q (rt r)).1=lt (lt (place q r).1) := by
  simp only [place]
  rw [show m-1-r.val=0 by omega,h0]
  have a : m-1-(rt r).val+1+1=m+1 := by rw [rtv];split <;> omega
  have e := congrArg (hop q) a
  rw [hop,hop,hcycle] at e
  exact (show ∀ x y : Col m, rt (rt x)=y → x=lt (lt y) by intros x y e;rw [←e,lr,lr]) _ _ e

theorem pl_V (q : Col m) (r : Fin m) (h : r.val+1=m) :
    (place (rt q) (rt r)).1=lt (place q r).1 := by
  rw [pl_R,pl_A q r h,rl]

theorem site_cover (f : Weight m) :
    tot (fun u : Site m => f (cell u.1 u.2))=tot f :=
  shift (g:=fun u : Site m => cell u.1 u.2) (h:=fun u : Site m => (slot u,u.2))
    (fun ⟨j,r⟩ => Prod.ext (slot_cell j r) rfl) cell_slot f

theorem slot_val (j : Col m) (r : Fin m) :
    (cell j r).1.val=if j.val≤r.val then m+j.val-r.val else j.val-r.val-1 := by
  unfold cell place
  rw [hval _ (by omega),rtv]
  split <;> split <;> split <;> omega

theorem tau_le (j : Col m) (r : Fin m) (h : j.val≤r.val) :
    tau (cell j r)=cell r.succ ⟨j.val,by omega⟩ := by
  have x := slot_val j r;rw [if_pos h] at x
  apply Prod.ext
  · apply Fin.ext
    change (cell j r).1.rev.val = _
    rw [rev_v,x,slot_val];simp only [Fin.val_succ];split <;> omega
  · apply Fin.ext
    change (hop r (cell j r).1.val).val=j.val
    rw [hval _ (by omega),x];split <;> omega

theorem tau_gt (j : Col m) (r : Fin m) (h : r.val<j.val) :
    tau (cell j r)=cell r.castSucc ⟨j.val-1,by omega⟩ := by
  have x := slot_val j r;rw [if_neg (by omega)] at x
  apply Prod.ext
  · apply Fin.ext
    change (cell j r).1.rev.val = _
    rw [rev_v,x,slot_val];rw [show r.castSucc.val = r.val from rfl];dsimp only;split <;> omega
  · apply Fin.ext
    change (hop r (cell j r).1.val).val=j.val-1
    rw [hval _ (by omega),x];split <;> omega

end
end Nearby

namespace Nearby
noncomputable section
open Classical Kind
variable {m : Nat} {g : Gates m}

def Link (g : Gates m) (q : Col m) (r : Fin m) :=
  ∀ y, Reach g pot (place 0 y) (place q r)

theorem arc {p q : Col m} {r s : Fin m} (e : Leg m)
    (h : Allowed g e) (a : src e=place p r) (b : dst e=place q s)
    (c : move e=(m:Int)*q.val+s.val-((m:Int)*p.val+r.val)) :
    Reach g pot (place p r) (place q s) := by
  have ok : Wire g pot e := ⟨h,by rw [a,b,pot_place,pot_place,c]⟩
  rw [←a,←b]
  exact ⟨_,.step _ ok (.nil _)⟩

theorem Link.push {p q : Col m} {r s : Fin m}
    (k : Link g p r) (w : Reach g pot (place p r) (place q s)) :
    Link g q s := fun y => (k y).chain w

theorem pcol (p : Col m) (h : p.val<m) : (rt p).val=p.val+1 := by
  rw [rtv];split <;> omega
theorem prow (r : Fin m) (h : r.val+1<m) : (rt r).val=r.val+1 := by
  rw [rtv];split <;> omega

theorem left_arc (g : Gates m) (q : Col m) (r : Fin m) (h : q.val<m) :
    Reach g pot (place (rt q) r) (place q r) := by
  apply arc (.L,place (rt q) r) (by trivial) rfl
  · refine Prod.ext ?_ rfl
    change lt (place (rt q) r).1=(place q r).1
    rw [pl_R,lr]
  · rw [pcol q h]
    simp only [move,dx,dy,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one,
      Int.mul_neg];omega

theorem right_arc (q : Col m) (r : Fin m) (h : q.val<m) (off : g.hole (cell q r)) :
    Reach g pot (place q r) (place (rt q) r) := by
  refine arc (.R,place (rt q) r) off ?_ rfl ?_
  · refine Prod.ext ?_ rfl
    change lt (place (rt q) r).1=(place q r).1
    rw [pl_R,lr]
  · rw [pcol q h]
    simp only [move,dx,dy,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one];omega

theorem up_arc (q : Col m) (r : Fin m) (h : r.val+1<m) (off : g.up (place q r)) :
    Reach g pot (place q r) (place q (rt r)) := by
  apply arc (.U,place q r) off rfl
  · exact Prod.ext (pl_U q r h).symm rfl
  · rw [prow r h];simp [move,dx,dy];omega

theorem dn_arc (q : Col m) (r : Fin m) (h : r.val+1<m) (off : g.dn (place q r)) :
    Reach g pot (place q (rt r)) (place q r) := by
  refine arc (.V,place q r) off ?_ rfl ?_
  · exact Prod.ext (pl_U q r h).symm rfl
  · rw [prow r h];simp [move,dx,dy];omega

theorem first_arc (g : Gates m) (q : Col m) (r : Fin m) (h : r.val+1<m) (u : q.val<m) :
    Reach g pot (place (rt q) r) (place q (rt r)) := by
  apply arc (.A,place (rt q) r) (by trivial) rfl
  · refine Prod.ext ?_ rfl
    change lt (lt (place (rt q) r).1)=(place q (rt r)).1
    rw [pl_R,lr,pl_U q r h]
  · rw [pcol q u,prow r h];simp [move,dx,dy,Int.mul_add];omega

theorem back_arc (g : Gates m) (q : Col m) (r : Fin m) (h : r.val+1<m) (u : q.val<m) :
    Reach g pot (place (rt q) (rt r)) (place q r) := by
  apply arc (.B,place (rt q) (rt r)) (by trivial) rfl
  · apply Prod.ext
    · change (place (rt q) (rt r)).1=(place q r).1
      rw [pl_R,pl_U q r h,rl]
    · exact lr r
  · rw [pcol q u,prow r h];simp [move,dx,dy,Int.mul_add];omega

theorem wrap_arc (g : Gates m) (q : Col m) (r : Fin m) (h : r.val+1=m) :
    Reach g pot (place q r) (place q (rt r)) := by
  apply arc (.A,place q r) (by trivial) rfl
  · exact Prod.ext (pl_A q r h).symm rfl
  · rw [rtv,if_pos h];simp [move,dx,dy];omega

theorem seam_arc (q : Col m) (r : Fin m) (h : r.val+1=m) (u : q.val<m)
    (d : g.dn (place q r)) :
    Reach g pot (place (rt q) (rt r)) (place q r) := by
  refine arc (.V,place q r) d ?_ rfl ?_
  · exact Prod.ext (pl_V q r h).symm rfl
  · rw [pcol q u,rtv,if_pos h];simp [move,dx,dy,Int.mul_add];omega

theorem no_final (hm : 2≤m) (few : tot (shut g)<2*(m:Int)) (r : Fin m)
    (re : Link g (top m) r) : ¬g.hole (cell (top m) r) := by
  intro h
  let e : Leg m := (.R,cell (top m) r)
  have a : src e=place (top m) r := by
    refine Prod.ext ?_ rfl
    change lt (place (rt (top m)) r).1=(place (top m) r).1
    rw [pl_R,lr]
  have b : dst e=place 0 r := by
    change cell (top m) r=_
    rw [cell,rtop]
  apply clear (pot:=pot) hm few e h
  · rw [a,b,pot_place,pot_place,topv,Fin.val_zero]
    simp only [move,e,dx,dy,Int.natCast_zero,Int.mul_one,Int.mul_zero,Int.mul_add]
    omega
  · rw [a,b];exact re r

end
end Nearby

namespace Nearby
noncomputable section
open Classical
variable {m : Nat} {g : Gates m}

def Side (g : Gates m) :=
  (∀ r : Fin m, r.val+1<m → g.up (place 0 r)) ∧
  (∀ (q : Col m) (r : Fin m), 0<q.val → q.val<m → r.val+1=m → g.dn (place q r))

theorem root_link (s : Side g) (r : Fin m) : Link g 0 r := by
  intro y
  let a := if y.val ≤ r.val then r.val-y.val else m-y.val+r.val
  have z : hop y a=r := by
    apply Fin.ext
    have an : a ≤ m := by unfold a;split <;> omega
    rw [hval _ an];unfold a;split <;> split <;> omega
  rw [←z]
  induction a with
  | zero => exact ⟨[],.nil _⟩
  | succ a ih =>
    rw [hop]
    have h := (hop y a).isLt
    by_cases e : (hop y a).val+1=m
    · exact ih.chain (wrap_arc g _ _ e)
    · exact ih.chain (up_arc _ _ (by omega) (s.1 _ (by omega)))

theorem max_pred (P : Col m → Prop) (p : P 0) :
    ∃ q, P q ∧ ∀ k, P k → k.val≤q.val := by
  have h : ∀ a : Nat, ∃ q, P q ∧ ∀ k, P k → k.val≤a → k.val≤q.val := by
    intro a;induction a with
    | zero => exact ⟨0,p,fun _ _ h => h⟩
    | succ a ih =>
      by_cases t : ∃ q, P q ∧ q.val=a+1
      · obtain ⟨q,b,e⟩ := t;exact ⟨q,b,fun _ _ d => by omega⟩
      obtain ⟨q,b,u⟩ := ih
      refine ⟨q,b,fun k x y => u k x ?_⟩
      have : k.val≠a+1 := fun r => t ⟨k,x,r⟩
      omega
  obtain ⟨q,b,u⟩ := h m
  exact ⟨q,b,fun _ x => u _ x (by omega)⟩

def route (s : Side g) (r : Fin m) := Classical.choose
  (max_pred (fun p => Link g p r) (root_link s r))

theorem reached (s : Side g) (r : Fin m) : Link g (route s r) r :=
  (Classical.choose_spec (max_pred (fun p => Link g p r) (root_link s r))).1

theorem hi (s : Side g) {p : Col m} {r : Fin m} (h : Link g p r) :
    p.val≤(route s r).val :=
  (Classical.choose_spec (max_pred (fun p => Link g p r) (root_link s r))).2 p h

theorem open_cell (hm : 2≤m) (few : tot (shut g)<2*(m:Int)) (s : Side g)
    (r : Fin m) : ¬g.hole (cell (route s r) r) := by
  intro off
  have a := reached s r
  by_cases b : (route s r).val<m
  · have j := hi s (a.push (right_arc _ _ b off))
    rw [pcol _ b] at j;omega
  have e : route s r=top m := by apply Fin.ext;rw [topv];omega
  rw [e] at off a
  exact no_final hm few r a off

def Move (g : Gates m) (r : Fin m) (i j : Col m) :=
  i.val≤j.val+1 ∧ j.val≤i.val+1 ∧
  (j.val+1=i.val → ¬g.up (cell j r)) ∧
  (i.val+1=j.val → ¬g.dn (cell i r))

theorem chain_step (s : Side g) (r : Fin m) (h : r.val+1<m) :
    Move g r (route s r) (route s (rt r)) := by
  let i := route s r
  let j := route s (rt r)
  have a : Link g i r := reached s _
  have b : Link g j (rt r) := reached s _
  change Move g r i j
  refine ⟨?_,?_,?_,?_⟩
  · by_cases w : i.val=0
    · omega
    have h' := first_arc g (lt i) r h (by rw [ltv];split <;> omega)
    rw [rl] at h'
    have c : (lt i).val≤j.val := hi s (a.push h')
    rw [ltv] at c;split at c <;> omega
  · by_cases w : j.val=0
    · omega
    have h' := back_arc g (lt j) r h (by rw [ltv];split <;> omega)
    rw [rl] at h'
    have c : (lt j).val≤i.val := hi s (b.push h')
    rw [ltv] at c;split at c <;> omega
  · intro e off
    have eq : rt j=i := by apply Fin.ext;rw [rtv];split <;> omega
    rw [cell,eq] at off
    have c : i.val≤j.val := hi s (a.push (up_arc _ _ h off));omega
  · intro e off
    have eq : rt i=j := by apply Fin.ext;rw [rtv];split <;> omega
    rw [cell,eq] at off
    have c : j.val≤i.val := hi s (b.push (dn_arc _ _ h off));omega

theorem chain_ends (s : Side g) (r : Fin m) (h : r.val+1=m) :
    (route s r).val ≤ (route s (rt r)).val ∧
    (route s (rt r)).val ≤ (route s r).val+1 := by
  refine ⟨hi s ((reached s r).push (wrap_arc g _ r h)),?_⟩
  by_cases b : (route s (rt r)).val ≤ (route s r).val+1
  · exact b
  let q := lt (route s (rt r))
  have l : 0<q.val ∧ q.val<m := by unfold q;rw [ltv];split <;> omega
  have i := seam_arc q r h l.2 (s.2 q r l.1 l.2 h)
  have e : rt q=route s (rt r) := rl _
  rw [e] at i
  have t := hi s ((reached s (rt r)).push i)
  unfold q at t;rw [ltv] at t;split at t <;> omega

theorem chain (hm : 2≤m) (few : tot (shut g)<2*(m:Int)) (s : Side g) :
    ∃ p : Fin m → Col m, (∀ r, ¬g.hole (cell (p r) r)) ∧
     (∀ r, r.val+1<m → Move g r (p r) (p (rt r))) ∧
     (∀ r, r.val+1=m → (p r).val≤(p (rt r)).val ∧ (p (rt r)).val≤(p r).val+1) :=
  ⟨route s,open_cell hm few s,chain_step s,chain_ends s⟩

end
end Nearby

namespace Nearby
noncomputable section
open Classical
variable {m : Nat}

abbrev Tag := Nat × Nat
def pos (j r : Nat) : Tag := if j≤r then (j,r) else (r,j-1)
def readCell (x : Site m) := pos (slot x).val x.2.val

@[simp] theorem read_at (j : Col m) (r : Fin m) :
    readCell (cell j r) = pos j.val r.val := by
  unfold readCell;rw [slot_cell];rfl

theorem view (x : Site m) : ∃ j r, x=cell j r :=
  ⟨slot x,x.2,(cell_slot _).symm⟩

theorem read_pair (x : Site m) : readCell (tau x)=readCell x := by
  obtain ⟨j,r,rfl⟩ := view x
  by_cases h : j.val≤r.val
  · rw [tau_le j r h,read_at,read_at]
    simp only [pos,Fin.val_succ];rw [if_neg (by omega),if_pos h,Nat.add_sub_cancel]
  · rw [tau_gt j r (by omega),read_at,read_at,show r.castSucc.val=r.val from rfl]
    unfold pos;dsimp only;rw [if_neg h,if_pos (by omega)]

theorem from_low (P : Site m → Prop)
    (ex : ∀ (j : Col m) (r : Fin m), j.val ≤ r.val → P (cell j r) → ¬ P (tau (cell j r))) :
    ∀ x, P x → ¬ P (tau x) := by
  intro x u v
  obtain ⟨j,r,rfl⟩ := view x
  by_cases h : j.val≤r.val
  · exact ex _ _ h u v
  · have w : ∀ y : Site m, (slot y).val≤y.2.val → P y → ¬P (tau y) := by
      intro y a
      have k := ex (slot y) y.2 a
      rw [cell_slot] at k;exact k
    have z := w (tau (cell j r)) (by
      rw [tau_gt j r (by omega),slot_cell,show r.castSucc.val=r.val from rfl]
      change r.val≤j.val-1;omega) v
    rw [tt] at z;contradiction

structure Panel where
  live : Tag → Prop
  edge : Tag → Tag → Bool → Prop
  rule : ∀ a b, live a → live b → a≠b →
    (a.1<b.1 ∧ edge a b false) ∨ (a.2<b.2 ∧ edge a b true) ∨
    (b.1<a.1 ∧ edge b a false) ∨ (b.2<a.2 ∧ edge b a true)

namespace Panel
variable (b : Panel)

theorem blue {i j l : Nat} (p : b.live (i,j)) (q : b.live (i,l)) (e : j<l) :
    b.edge (i,j) (i,l) true := by
  have := b.rule _ _ p q (by intro h;have := congrArg Prod.snd h;exact (Nat.ne_of_lt e) this)
  dsimp only at *;rcases this with h|h|h|h <;> first |exact h.2 |omega

theorem red {i j l : Nat} (p : b.live (i,l)) (q : b.live (j,l)) (e : i<j) :
    b.edge (i,l) (j,l) false := by
  have := b.rule _ _ p q (by intro h;have := congrArg Prod.fst h;exact (Nat.ne_of_lt e) this)
  dsimp only at *;rcases this with h|h|h|h <;> first |exact h.2 |omega

def noEdge (x y : Tag) (k : Bool) := b.live x ∧ b.live y ∧ ¬b.edge x y k
def fall (j r : Nat) :=
  b.noEdge (pos (j+1) r) (pos j (r+1)) (decide (j≤r))
def climb (j r : Nat) :=
  b.noEdge (pos j r) (pos (j+1) (r+1)) (decide (j≤r))

theorem nofall (j r : Nat) (e : j=r ∨ j=r+1) : ¬b.fall j r := by
  rcases e with e|e <;> subst j
  · simp [fall,noEdge,pos,show ¬r+1≤r by omega]
    exact fun x y => b.blue x y (by omega)
  · simp [fall,noEdge,pos,show ¬r+1+1≤r by omega,show ¬r+1≤r by omega]
    exact fun x y => b.red x y (by omega)

theorem pair_fall (j r : Nat) (h : j≤r) : b.fall j r → ¬ b.fall (r+1) j := by
  intro a c
  by_cases e : j=r
  · exact b.nofall _ _ (Or.inl e) a
  simp only [fall,noEdge,pos,if_pos (show j+1≤r by omega),
    if_pos (show j≤r+1 by omega),if_neg (show ¬r+1+1≤j by omega),
    if_neg (show ¬r+1≤j+1 by omega),Nat.add_sub_cancel,
    decide_eq_true h,decide_eq_false (show ¬r+1≤j by omega)] at a c
  have k := b.rule (j+1,r) (j,r+1) a.1 a.2.1 (by simp)
  dsimp only at k
  rcases k with i|i|i|i
  · omega
  · exact a.2.2 i.2
  · exact c.2.2 i.2
  · omega

theorem pair_climb (j r : Nat) (h : j≤r) : b.climb j r → ¬ b.climb (r+1) j := by
  intro a c
  simp only [climb,noEdge,pos,if_pos h,if_pos (show j+1≤r+1 by omega),
    if_neg (show ¬r+1≤j by omega),if_neg (show ¬r+1+1≤j+1 by omega),Nat.add_sub_cancel,
    decide_eq_true h,decide_eq_false (show ¬r+1≤j by omega)] at a c
  have k := b.rule (j,r) (j+1,r+1) a.1 a.2.1 (by simp)
  dsimp only at k
  rcases k with i|i|i|i
  · exact c.2.2 i.2
  · exact a.2.2 i.2
  · omega
  · omega

end Panel
end
end Nearby

namespace Nearby
noncomputable section
open Classical
variable {m : Nat}
namespace Panel
variable (b : Panel)
def up (x : Site m) :=
  x.2.val+1<m ∧ ((slot x).val=m ∨ b.fall (slot x).val x.2.val)
def dn (x : Site m) :=
  (slot x).val<m ∧
    ((x.2.val+1=m ∧ (slot x).val+1<m) ∨
     (x.2.val+1<m ∧ b.climb (slot x).val x.2.val))

theorem excl_u : ∀ x : Site m, b.up x → ¬b.up (tau x) := by
  apply from_low
  intro j r h a e
  rw [tau_le j r h] at e
  unfold up at a e
  rw [slot_cell] at a e
  change r.val+1<m ∧ (j.val=m ∨ b.fall j.val r.val) at a
  change j.val+1<m ∧ (r.val+1=m ∨ b.fall (r.val+1) j.val) at e
  exact b.pair_fall _ _ h (a.2.resolve_left (by omega)) (e.2.resolve_left (by omega))

theorem excl_v : ∀ x : Site m, b.dn x → ¬b.dn (tau x) := by
  apply from_low
  intro j r h a e
  rw [tau_le j r h] at e
  unfold dn at a e
  rw [slot_cell] at a e
  simp only [cell,place_row,Fin.val_succ] at a e
  have p := a.2.resolve_left (by intro q;omega)
  have q := e.2.resolve_left (by intro q;omega)
  exact b.pair_climb _ _ h p.2 q.2

theorem no_up (x : Site m) (k : x.1.val=0 ∨ x.1.val=m) : ¬b.up x := by
  obtain ⟨j,r,rfl⟩ := view x
  intro h
  unfold up at h
  rw [slot_cell] at h
  change r.val+1<m ∧ (j.val=m ∨ b.fall j.val r.val) at h
  rw [slot_val] at k
  have e : j.val=r.val ∨ j.val=r.val+1 := by split at k <;> omega
  exact b.nofall _ _ e (h.2.resolve_left (by omega))

def gates (m : Nat) : Gates m where
  hole := fun x => ¬b.live (readCell x)
  up := b.up
  dn := b.dn
  mirror := by intro x h;rw [read_pair];exact h
  exU := b.excl_u
  exV := b.excl_v
  up0 := fun _ => b.no_up _ (Or.inl rfl)
  upM := fun _ => b.no_up _ (Or.inr rfl)

theorem side (m : Nat) : Side (b.gates m) := by
  constructor
  · intro r h
    change b.up _
    unfold up slot
    rw [head_place,lzero,topv]
    exact ⟨h,Or.inl rfl⟩
  · intro q r pos sm h
    change b.dn _
    unfold dn slot
    rw [head_place,ltv,if_neg (by omega)]
    exact ⟨by omega,Or.inl ⟨h,by omega⟩⟩

def below (x : Site m) := (slot x).val≤x.2.val
def oneCopy (b : Panel) : Weight m :=
  fun x => if below x ∧ b.live (readCell x) then 1 else 0

theorem exactly_one (x : Site m) : below (tau x) ↔ ¬below x := by
  obtain ⟨j,r,rfl⟩ := view x
  unfold below
  by_cases h : j.val≤r.val
  · rw [tau_le j r h,slot_cell,slot_cell]
    change (r.val+1≤j.val ↔ ¬j.val≤r.val);omega
  · rw [tau_gt j r (by omega),slot_cell,slot_cell]
    change (r.val≤j.val-1 ↔ ¬j.val≤r.val);omega

theorem volume (m : Nat) :
    tot (shut (b.gates m))+2*tot (b.oneCopy (m:=m)) = ((m:Int)+1)*m := by
  have u : ∀ x : Site m, shut (b.gates m) x + b.oneCopy x+b.oneCopy (tau x)=1 := by
    intro x
    unfold oneCopy shut
    rw [read_pair]
    simp only [gates]
    have e := exactly_one x
    split <;> split <;> split <;> grind
  have a := teq u
  rw [tadd,tadd,shift tt tt b.oneCopy,grid (fun _ : Site m => 1)] at a
  simp only [const_sum,Int.natCast_add,Int.natCast_one,Int.mul_one] at a
  omega

end Panel
end
end Nearby

namespace Nearby
noncomputable section
open Classical
variable {m : Nat}

def UnitStep (r : Nat) (x y : Tag) (k : Bool) : Prop :=
  x.1≤y.1+1 ∧ y.1≤x.1+1 ∧ x.2≤y.2+1 ∧ y.2≤x.2+1 ∧
  (if k then (x.2=r ∧ y.2=r+1) else (x.1=r ∧ y.1=r+1))

def Fit (i j r : Nat) (k : Bool) :=
  (k=true → j≤r+1) ∧ (k=false → r<i)

namespace Panel
variable (b : Panel)
def Choice (i j r : Nat) (k : Bool) :=
  b.edge (pos i r) (pos j (r+1)) k ∧
  UnitStep r (pos i r) (pos j (r+1)) k ∧ Fit i j r k

theorem same (i r : Nat) (x : b.live (pos i r)) (y : b.live (pos i (r+1))) :
    ∃ k, b.Choice i i r k := by
  unfold Choice UnitStep Fit pos at *
  by_cases e : i≤r
  · rw [if_pos e] at x ⊢
    rw [if_pos (by omega : i≤r+1)] at y ⊢
    refine ⟨true,b.blue x y (by omega),?_⟩
    simp;omega
  rw [if_neg e] at x ⊢
  by_cases w : i=r+1
  · subst i
    rw [if_pos (Nat.le_refl _)] at y ⊢
    simp only [Nat.add_sub_cancel] at x ⊢
    have h := b.rule _ _ x y (by simp)
    dsimp only at h
    rcases h with h|h|h|h
    · exact ⟨false,h.2,by simp;omega⟩
    · exact ⟨true,h.2,by simp;omega⟩
    · omega
    · omega
  rw [if_neg (by omega : ¬i≤r+1)] at y ⊢
  refine ⟨false,b.red x y (by omega),?_⟩
  simp;omega

theorem moving_up (i r : Nat) (x : b.live (pos i r)) (y : b.live (pos (i+1) (r+1)))
    (off : ¬b.climb i r) : ∃ k, b.Choice i (i+1) r k := by
  have a : b.edge (pos i r) (pos (i+1) (r+1)) (decide (i≤r)) :=
    Classical.byContradiction fun n => off ⟨x,y,n⟩
  refine ⟨_,a,?_⟩
  by_cases e : i≤r
  · simp [UnitStep,Fit,pos,e,show i+1≤r+1 by omega];omega
  · simp [UnitStep,Fit,pos,e,show ¬i+1≤r+1 by omega];omega

theorem moving_down (j r : Nat) (x : b.live (pos (j+1) r)) (y : b.live (pos j (r+1)))
    (off : ¬b.fall j r) : ∃ k, b.Choice (j+1) j r k := by
  have a : b.edge (pos (j+1) r) (pos j (r+1)) (decide (j≤r)) :=
    Classical.byContradiction fun n => off ⟨x,y,n⟩
  refine ⟨_,a,?_⟩
  by_cases e : j≤r
  · simp only [UnitStep,Fit,pos,decide_eq_true e,if_pos (show j≤r+1 by omega)]
    split <;> simp <;> omega
  · simp only [UnitStep,Fit,pos,decide_eq_false e,if_neg (show ¬j+1≤r by omega)]
    split <;> simp <;> omega

theorem chosen {i j : Col m} {r : Fin m} (h : r.val+1<m)
    (x : b.live (pos i.val r.val)) (y : b.live (pos j.val (r.val+1)))
    (w : Move (b.gates m) r i j) : ∃ k, b.Choice i.val j.val r.val k := by
  by_cases e : i.val=j.val
  · rw [e] at x ⊢;exact b.same _ _ x y
  obtain ⟨p,q,f,u⟩ := w
  by_cases eq : i.val+1=j.val
  · have a : ¬b.climb i.val r.val := by
      intro c;apply u eq
      change b.dn _
      unfold dn
      rw [slot_cell];exact ⟨by omega,Or.inr ⟨h,c⟩⟩
    rw [←eq] at y ⊢;exact b.moving_up _ _ x y a
  · have eq' : j.val+1=i.val := by omega
    have a : ¬b.fall j.val r.val := by
      intro c;apply f eq'
      change b.up _
      unfold up
      rw [slot_cell];exact ⟨h,Or.inr c⟩
    rw [←eq'] at x ⊢;exact b.moving_down _ _ x y a

end Panel
end
end Nearby

namespace Nearby
noncomputable section
open Classical
variable {m : Nat}

def Ordered (p : Nat → Nat) (m : Nat) :=
  ∀ i, i+1<m → p i≤p (i+1)+1

theorem pos_norepeat {p : Nat → Nat} (q : Ordered p m)
    {i j : Nat} (e : i<j) (h : j<m) : pos (p i) i ≠ pos (p j) j := by
  have x : ∀ r, i ≤ r → r<m → p i+r≤p r+(r-i)+r := by
    intro r;induction r with
    | zero => intro b _;have : i=0 := by omega
              subst i;omega
    | succ r ih =>
      intro b c
      by_cases y : i≤r
      · have k := ih y (by omega)
        have z := q r c;omega
      · have : i=r+1 := by omega
        rw [this];omega
  have := x j (by omega) h
  unfold pos;split <;> split <;> intro d <;> simp only [Prod.mk.injEq] at d <;> omega

def truncate {X : Type} (p : Fin m → X) (pos : 0<m) (i : Nat) : X :=
  if h : i<m then p ⟨i,h⟩ else p ⟨0,pos⟩
@[simp] theorem at_index {X : Type} (p : Fin m → X) (pos : 0<m) {i : Nat} (h : i<m) :
    truncate p pos i=p ⟨i,h⟩ := dif_pos h

namespace Panel
variable {b : Panel}

structure Path (b : Panel) (m : Nat) (v : Nat → Tag) (c : Nat → Bool) : Prop where
  live : ∀ r, r<m → b.live (v r)
  different : ∀ i j, i<j → j<m → v i≠v j
  step : ∀ r, r+1<m → b.edge (v r) (v (r+1)) (c r) ∧
        UnitStep r (v r) (v (r+1)) (c r)
  mono : ∀ r, r+2<m → c r=true → c (r+1)=true
  ends : (v 0).1=0 ∧ (v (m-1)).2=m-1 ∧
    ((v (m-1)).1=(v 0).2 ∨ (v (m-1)).1=(v 0).2+1)

theorem PanelPath (hm : 2≤m) (few : tot (shut (b.gates m))<2*(m:Int)) :
    ∃ v c, b.Path m v c := by
  obtain ⟨p,valid,mv,last⟩ := chain hm few (b.side m)
  have pm : 0<m := by omega
  let q := fun i => (truncate p pm i).val
  let v := fun i => pos (q i) i
  have ok : ∀ r, r<m → b.live (v r) := by
    intro r h
    have n := valid ⟨r,h⟩
    change ¬¬b.live (readCell (cell (p ⟨r,h⟩) ⟨r,h⟩)) at n
    rw [read_at] at n
    unfold v q;rw [at_index p pm h];exact Classical.byContradiction n
  have mov : ∀ i (u : i+1<m),
      Move (b.gates m) (⟨i,by omega⟩ : Fin m) (truncate p pm i) (truncate p pm (i+1)) := by
    intro i u
    let r : Fin m := ⟨i,by omega⟩
    have x := mv r u
    rw [show rt r=⟨i+1,u⟩ by exact Fin.ext (prow r u)] at x
    rw [at_index p pm (by omega : i<m),at_index p pm u];exact x
  have C : ∀ i, ∃ k, i+1<m → b.Choice (q i) (q (i+1)) i k := by
    intro i;by_cases h : i+1<m
    · obtain ⟨k,e⟩ := b.chosen (r:=⟨i,by omega⟩) h (ok i (by omega)) (ok _ h) (mov i h)
      exact ⟨k,fun _ => e⟩
    · exact ⟨false,fun p => False.elim (h p)⟩
  let c := fun i => Classical.choose (C i)
  have qual : ∀ i, i+1<m → b.Choice (q i) (q (i+1)) i (c i) :=
    fun i => Classical.choose_spec (C i)
  have ord : Ordered q m := fun i h => (mov i h).1
  refine ⟨v,c,ok,fun _ _ ih jh => pos_norepeat ord ih jh,?_,?_,?_⟩
  · intro i h
    exact ⟨(qual i h).1,(qual i h).2.1⟩
  · intro i h e
    have x := (qual i (by omega)).2.2.1 e
    have y := (qual (i+1) h).2.2.2
    cases w : c (i+1) with
    | false => have := y w;omega
    | true => rfl
  · let r : Fin m := ⟨m-1,by omega⟩
    have y : r.val+1=m := Nat.sub_add_cancel pm
    have fin := last r y
    have e : rt r=⟨0,pm⟩ := Fin.ext (by rw [rtv,if_pos y])
    rw [e] at fin
    have pair : q (m-1) ≤ q 0 ∧ q 0≤q (m-1)+1 := by
      unfold q
      rw [at_index p pm (by omega : m-1<m),at_index p pm pm];exact fin
    have hi : q (m-1)≤m := Nat.le_of_lt_succ (Fin.isLt _)
    have hq : q 0≤m := Nat.le_of_lt_succ (Fin.isLt _)
    unfold v pos
    split <;> split <;> dsimp only <;> omega

end Panel
end
end Nearby

namespace Nearby
noncomputable section
open Classical
variable {m : Nat}

def Valid (m : Nat) (x : Tag) := x.1≤x.2 ∧ x.2<m
def witness (m : Nat) (a : Tag) : Weight m :=
  fun x => if Panel.below x ∧ readCell x=a then 1 else 0

theorem mass (a : Tag) (h : Valid m a) : 1 ≤ tot (witness m a) := by
  let j : Col m := ⟨a.1,by unfold Valid at h;omega⟩
  let r : Fin m := ⟨a.2,h.2⟩
  apply Int.le_trans (Int.le_of_eq (single (cell j r) 1).symm)
  apply tle;intro x
  split
  next e =>
    subst x
    have l : Panel.below (cell j r) := by
      unfold Panel.below;rw [slot_cell];exact h.1
    have u : readCell (cell j r)=a := by
      rw [read_at,pos,if_pos (show j.val≤r.val from h.1)]
    simp [witness,l,u]
  next => unfold witness;split <;> omega

theorem acc_tot {X Y : Type} [DecidableEq Y] [Enum Y] (l : List X) (f : X → Y → Int) :
    acc l (fun a => tot (f a))=tot (fun x => acc l (fun a => f a x)) := acc_comm ..

namespace Panel
variable {b v : Panel} {L : List Tag}

theorem enough (nd : L.Nodup) (valid : ∀ x ∈ L, Valid m x)
    (present : ∀ x ∈ L, b.live x) : (L.length:Int)≤tot (b.oneCopy (m:=m)) := by
  have a : (L.length:Int) ≤ acc L (fun x => tot (witness m x)) := by
    induction L with
    | nil => simp [acc]
    | cons x xs ih =>
      have h := mass x (valid _ (by simp))
      have z := ih (List.nodup_cons.mp nd).2
        (fun v hv => valid v (by simp [hv])) (fun v hv => present v (by simp [hv]))
      simp only [List.length_cons,Int.natCast_add,Int.natCast_one,acc]
      omega
  rw [acc_tot] at a
  apply Int.le_trans a
  apply tle;intro x
  by_cases w : below x
  · have q : acc L (fun i => witness m i x)=hits L (readCell x) := by
      apply aeq;intro i;simp [witness,w,eq_comm]
    rw [q]
    by_cases k : readCell x ∈ L
    · rw [oneCopy,if_pos ⟨w,present _ k⟩]
      exact (bit_hits nd _).2
    · rw [misses L _ k];unfold oneCopy;split <;> omega
  · simp [witness,oneCopy,w,acc_c]

theorem nearby (hm : 2≤m) (nd : L.Nodup) (valid : ∀ x ∈ L, Valid m x)
    (present : ∀ x ∈ L, b.live x) (many : m*(m-1)/2<L.length) :
    ∃ p c, b.Path m p c := by
  apply PanelPath hm
  have a := enough nd valid present
  have z := b.volume m
  have h : ((m*(m-1):Nat):Int)<2*(L.length:Int) := by omega
  rw [Int.natCast_mul,Int.natCast_sub (by omega),Int.natCast_one,Int.mul_sub,Int.mul_one] at h
  rw [Int.add_mul,Int.one_mul] at z
  omega

def restrict (b : Panel) (K : List Tag) (inB : ∀ x ∈ K,b.live x) : Panel where
  live := fun x => x ∈ K
  edge := b.edge
  rule := fun _ _ x y => b.rule _ _ (inB _ x) (inB _ y)

def Participates (b : Panel) (m i : Nat) (x : Tag) :=
  ∃ p c, b.Path m p c ∧ p i=x

def pool (b : Panel) (m i : Nat) (L : List Tag) :=
  L.filter (fun x => decide (b.Participates m i x))

theorem pool_mem {i : Nat} {x : Tag} :
    x ∈ b.pool m i L ↔ x∈L ∧ b.Participates m i x := by
  simp [pool]

theorem partition_len (P : Tag → Prop) (L : List Tag) :
    (L.filter fun x => decide (P x)).length+
    (L.filter fun x => decide (¬P x)).length=L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : P x <;> simp only [List.filter_cons,decide_eq_true_iff,not_false_eq_true,h,not_true_eq_false,↓reduceIte,List.length_cons] <;> omega

theorem count_at (hm : 2≤m) (nd : L.Nodup) (valid : ∀ x ∈ L, Valid m x)
    (present : ∀ x ∈ L, b.live x) (i : Nat) (hi : i<m) :
    L.length ≤ m*(m-1)/2+(b.pool m i L).length := by
  let K := L.filter (fun x => decide (¬b.Participates m i x))
  have sub : ∀ x ∈ K,b.live x := fun x y => present x (List.mem_filter.mp y).1
  have len : (b.pool m i L).length + K.length=L.length := partition_len _ _
  suffices h : K.length≤m*(m-1)/2 by omega
  apply Nat.le_of_not_lt;intro big
  let w := b.restrict K sub
  have q : ∀ x ∈ K, w.live x := fun _ h => h
  obtain ⟨p,c,a⟩ := nearby hm (L:=K) (nd.filter _)
    (fun x y => valid x (List.mem_filter.mp y).1) q big
  have k : p i ∈ K := a.live i hi
  have h : b.Path m p c :=
    ⟨fun j t => sub _ (a.live j t),a.different,a.step,a.mono,a.ends⟩
  exact of_decide_eq_true (List.mem_filter.mp k).2 ⟨p,c,h,rfl⟩
end Panel
end
end Nearby

#print axioms Nearby.Panel.nearby
#print axioms Nearby.Panel.count_at

