import Std
/-!
# A finite upper bound in the three-layer Erdős–Tuza–Valtr problem

Standalone Lean 4.24.0, Std only. See 固定元素降维.md, sections 1 through 5.
Ordered points are numbered from zero. A triple tagged true is a cup.
Short and Separate count edges. They only constrain consecutive turns.
In PrefixETV.Terminal.Slice the main estimate is three_layer.
Theorem refined has the actual number of terminals in place of the binomial term.
Theorem simple gives an elementary bound with any s satisfying m <= s*s.
The proof includes the two-color panel theorem and the box-counting inequalities.
The file has no external data, tactics based on native computation or solver certificates.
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


namespace PrefixETV

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

def box : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 0
  | d+1, h+1 => box d (h+1) + box (d+1) h

theorem choose_small (n k : Nat) (lt : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose, ih k (by omega), ih (k+1) (by omega)]

theorem box_val (d h : Nat) (pos : 1 ≤ d+h) :
    box d h = choose (d+h-1) d := by
  induction d generalizing h with
  | zero => rw [box, choose]
  | succ d ih =>
    induction h with
    | zero => rw [box, choose_small (lt := by omega)]
    | succ h inner =>
      rw [box, ih (h+1) (by omega), inner (by omega),
        show d+1+(h+1)-1 = d+h+1 by omega,
        show d+(h+1)-1 = d+h by omega,
        show d+1+h-1 = d+h by omega]
      rfl

abbrev Row := Nat → Nat

def Good (d h : Nat) (f : Row) :=
  (∀ i, 1 ≤ i → i ≤ d → 1 ≤ f i ∧ f i ≤ h) ∧
  ∀ i j, 1 ≤ i → i ≤ j → j ≤ d → f i ≤ f j

def Diff (d : Nat) (f g : Row) :=
  ∃ i, 1 ≤ i ∧ i ≤ d ∧ f i ≠ g i

theorem cut_len {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun a => !(p a)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases q : p x <;> simp only [List.filter_cons, q, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

theorem count_grid (d h : Nat) (L : List Row)
    (ok : ∀ v ∈ L, Good d h v) (nd : L.Pairwise (Diff d)) :
    L.length ≤ box d h := by
  induction d generalizing h L with
  | zero =>
    rw [box]
    cases L with
    | nil => decide
    | cons f L =>
      cases L with
      | nil => simp
      | cons g L =>
        obtain ⟨i,h₁,h₂,_⟩ := (List.pairwise_cons.mp nd).1 g (by simp)
        omega
  | succ d ih =>
    induction h generalizing L with
    | zero =>
      cases L with
      | nil => exact Nat.zero_le _
      | cons f L =>
        have u := (ok f (by simp)).1 1 (by decide) (by omega)
        omega
    | succ h inner =>
      let P := fun f : Row => decide (f 1 = 1)
      let A := L.filter P
      let B := L.filter fun a => !(P a)
      have ah : ∀ f ∈ A, f 1 = 1 := by
        intro f hf
        exact of_decide_eq_true (List.mem_filter.mp hf).2
      have bh : ∀ f ∈ B, 2 ≤ f 1 := by
        intro f hf
        obtain ⟨mem,test⟩ := List.mem_filter.mp hf
        have gt := (ok f mem).1 1 (by decide) (by omega)
        simp [P] at test
        omega
      let shift := fun (f : Row) (i : Nat) => f (i+1)
      let down := fun (f : Row) (i : Nat) => f i - 1
      have aa : (A.map shift).length ≤ box d (h+1) := by
        apply ih
        · intro u hu
          obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
          have ov := ok v (List.mem_filter.mp hv).1
          exact ⟨fun i _ hi => ov.1 (i+1) (by omega) (by omega),
            fun i j _ ij jd => ov.2 (i+1) (j+1) (by omega) (by omega) (by omega)⟩
        · apply List.pairwise_map.mpr
          apply List.Pairwise.imp_of_mem _ (nd.filter P)
          intro f g hf hg pair
          obtain ⟨i,hi,id',diff⟩ := pair
          have ne : i ≠ 1 := by
            intro eq
            subst i
            exact diff ((ah f hf).trans (ah g hg).symm)
          exact ⟨i-1, by omega, by omega, by simpa [shift, Nat.sub_add_cancel hi] using diff⟩
      have bb : (B.map down).length ≤ box (d+1) h := by
        apply inner
        · intro u hu
          obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
          have ov := ok v (List.mem_filter.mp hv).1
          constructor
          · intro i hi id'
            have h1 := bh v hv
            have h2 := ov.1 i hi id'
            have h3 := ov.2 1 i (by decide) hi id'
            unfold down
            omega
          · intro i j hi ij jd
            exact Nat.sub_le_sub_right (ov.2 i j hi ij jd) 1
        · apply List.pairwise_map.mpr
          apply List.Pairwise.imp_of_mem _ (nd.filter fun a => !(P a))
          intro f g hf hg pair
          obtain ⟨i,hi,id',diff⟩ := pair
          have h1 := (ok f (List.mem_filter.mp hf).1).1 i hi id'
          have h2 := (ok g (List.mem_filter.mp hg).1).1 i hi id'
          exact ⟨i,hi,id',by unfold down; omega⟩
      rw [List.length_map] at aa bb
      rw [box, ← cut_len P L]
      exact Nat.add_le_add aa bb

theorem cover (d h : Nat) (L : List Row)
    (ok : ∀ v ∈ L, Good d h v) (nd : L.Pairwise (Diff d))
    (full : L.length = box d h) (f : Row) (hf : Good d h f) :
    ∃ v ∈ L, ∀ i, 1 ≤ i → i ≤ d → v i = f i := by
  apply Classical.byContradiction
  intro hbad
  have diff : ∀ v ∈ L, Diff d f v := by
    intro v hv
    apply Classical.byContradiction
    intro no
    exact hbad ⟨v,hv,fun i hi hd => Classical.byContradiction fun ne =>
      no ⟨i,hi,hd,Ne.symm ne⟩⟩
  have le := count_grid d h (f::L) (by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hf
    · exact ok _ hv) (List.pairwise_cons.mpr ⟨diff,nd⟩)
  simp [full] at le
  omega

end PrefixETV

namespace PrefixETV

abbrev Sign := Nat → Nat → Nat → Bool
def flip (z : Sign) (a b c : Nat) : Bool := !(z a b c)

inductive Walk (z : Sign) : Nat → Nat → Nat → Nat → Nat → Prop where
  | one {a b} (lt : a < b) : Walk z a b a b 1
  | more {a b c e r f} (w : Walk z a b c e r) (lt : e < f)
    (turn : z c e f = true) : Walk z a b e f (r+1)

variable {z : Sign} {a b c e r f g N L d h lo i : Nat}

theorem Walk.order (w : Walk z a b c e r) :
    a < b ∧ b ≤ e ∧ c < e ∧ 1 ≤ r ∧ a ≤ c := by
  induction w with
  | one => omega
  | more _ _ _ ih => omega

theorem Walk.front (w : Walk z a b c e r) (lt : f < a)
    (p : z f a b = true) : Walk z f a c e (r+1) := by
  induction w with
  | one u => exact .more (.one lt) u p
  | more _ u t ih =>
    exact .more ih u t

def Short (z : Sign) (lower upper bound : Nat) :=
  ∀ ⦃a b c e r⦄, Walk z a b c e r → lower ≤ a → e < upper → r ≤ bound

def Separate (z : Sign) (N h d : Nat) :=
  ∀ ⦃a b c e f g⦄, Walk z a b c e h → Walk (flip z) a f g e d → e < N → False

theorem bounded (P : Nat → Prop) (B : Nat) :
    ∃ n, n ≤ B ∧ (n=0 ∨ P n) ∧ ∀ t, t ≤ B → P t → t ≤ n := by
  induction B with
  | zero => exact ⟨0,Nat.le_refl _,Or.inl rfl,fun _ h _ => h⟩
  | succ m ih =>
    by_cases hm : P (m+1)
    · exact ⟨m+1,Nat.le_refl _,Or.inr hm,fun _ h _ => h⟩
    obtain ⟨n,b,u,v⟩ := ih
    refine ⟨n,by omega,u,?_⟩
    intro t le pt
    have ne : t ≠ m+1 := fun eq => hm (eq ▸ pt)
    exact v t (by omega) pt

noncomputable def mx (P : Nat → Prop) (B : Nat) := Classical.choose (bounded P B)
theorem mx_le (P : Nat → Prop) (B : Nat) : mx P B ≤ B :=
  (Classical.choose_spec (bounded P B)).1
theorem mx_get {P : Nat → Prop} {B : Nat} (p : 0 < mx P B) : P (mx P B) :=
  (Classical.choose_spec (bounded P B)).2.1.resolve_left (Nat.ne_of_gt p)
theorem le_mx {P : Nat → Prop} {B : Nat} (le : r ≤ B) (pr : P r) :
    r ≤ mx P B := (Classical.choose_spec (bounded P B)).2.2 r le pr

def Tail (z : Sign) (N a b r : Nat) :=
  ∃ c e, Walk (flip z) a b c e r ∧ e < N
noncomputable def col (z : Sign) (N d a b : Nat) :=
  mx (Tail z N a b) d

theorem col_bounds (ab : a < b) (bn : b < N) (pd : 1 ≤ d) :
    1 ≤ col z N d a b ∧ col z N d a b ≤ d :=
  ⟨le_mx pd ⟨a,b,.one ab,bn⟩, mx_le _ _⟩

theorem mono_turn {t : Nat} (sc : Short (flip z) t N d) (ta : t ≤ a)
    (ab : a < b) (bc : b < c) (cn : c < N)
    (le : col z N d a b ≤ col z N d b c) : z a b c = true := by
  have pd := sc (.one bc) (by omega) cn
  have top := (col_bounds (z:=z) bc cn pd).1
  obtain ⟨x,y,cap,yn⟩ := mx_get top
  cases tt : z a b c with
  | true => rfl
  | false =>
    have newcap := cap.front ab (by simp [flip,tt])
    have ok := sc newcap ta yn
    have hh : col z N d b c + 1 ≤ col z N d a b :=
      le_mx ok ⟨x,y,newcap,yn⟩
    omega

def Last (z : Sign) (N d lo v i r : Nat) :=
  ∃ a b c, Walk z a b c v r ∧ lo ≤ a ∧ col z N d c v ≤ i

noncomputable def tag (z : Sign) (N d h lo v : Nat) : Row :=
  fun i => mx (Last z N d lo v i) (h-1) + 1

theorem valid_tag (ph : 1 ≤ h) : Good d h (tag z N d h lo f) := by
  constructor
  · intro j _ _
    have u := mx_le (Last z N d lo f j) (h-1)
    unfold tag
    omega
  · intro j k _ jk _
    unfold tag
    apply Nat.succ_le_succ
    by_cases p : 0 < mx (Last z N d lo f j) (h-1)
    · obtain ⟨a,b,c,w,al,lj⟩ := mx_get p
      exact le_mx (mx_le _ _) ⟨a,b,c,w,al,Nat.le_trans lj jk⟩
    · omega

theorem get_last (eq : tag z N d h lo f i = r+1) (pos : 1 ≤ r) :
    Last z N d lo f i r := by
  unfold tag at eq
  have rr := Nat.succ.inj eq
  rw [← rr] at pos ⊢
  exact mx_get pos

theorem extend_last {t : Nat} (sc : Short (flip z) t N d) (tl : t ≤ lo)
    (la : lo ≤ a) (ab : a < b) (bn : b < N)
    (eq : tag z N d h lo a i = r) (le : i ≤ col z N d a b) :
    ∃ x y, Walk z x y a b r ∧ lo ≤ x := by
  subst r
  unfold tag
  by_cases pos : 0 < mx (Last z N d lo a i) (h-1)
  · obtain ⟨x,y,c,w,xl,ci⟩ := mx_get pos
    have ca := w.order.2.2.1
    exact ⟨x,y,.more w ab (mono_turn sc (by have := w.order; omega) ca ab bn (Nat.le_trans ci le)),xl⟩
  · rw [show mx (Last z N d lo a i) (h-1) = 0 by omega]
    exact ⟨a,b,.one ab,la⟩

theorem strict_tag {t : Nat} (sc : Short (flip z) t N d)
    (su : Short z lo L (h-1)) (tl : t ≤ lo) (ln : L ≤ N) (la : lo ≤ a)
    (ab : a < b) (bl : b < L) :
    tag z N d h lo a (col z N d a b) < tag z N d h lo b (col z N d a b) := by
  obtain ⟨x,y,w,lx⟩ := extend_last (h:=h) sc tl la ab (by omega) rfl (Nat.le_refl _)
  have u := su w lx bl
  exact Nat.lt_succ_of_le (le_mx u ⟨x,y,a,w,lx,Nat.le_refl _⟩)

def Ranged (lower upper v : Nat) := lower ≤ v ∧ v < upper

theorem in_range {v : Nat} (mem : v ∈ List.range' lo (L-lo)) :
    Ranged lo L v := by
  obtain ⟨i,u,e⟩ := List.mem_range'.mp mem
  simp only [Nat.one_mul] at e
  unfold Ranged
  omega

-- The left endpoint for cap rank may be earlier than the one for cup rank.
theorem colored {t : Nat} (sc : Short (flip z) t N d)
    (su : Short z lo L (h-1)) (tl : t ≤ lo) (ln : L ≤ N) :
    ((List.range' lo (L-lo)).map (tag z N d h lo)).Pairwise (Diff d) := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (List.pairwise_lt_range' 1)
  intro a b ha hb ab
  obtain ⟨la,_⟩ := in_range ha
  obtain ⟨_,bl⟩ := in_range hb
  have pd := sc (.one ab) (Nat.le_trans tl la) (Nat.lt_of_lt_of_le bl ln)
  have hcol := col_bounds (z:=z) ab (Nat.lt_of_lt_of_le bl ln) pd
  exact ⟨col z N d a b,hcol.1,hcol.2,Nat.ne_of_lt
    (strict_tag sc su tl ln la ab bl)⟩

theorem grid_bound (sc : Short (flip z) lo N d)
    (su : Short z lo N (h-1)) (ph : 1 ≤ h) :
    N-lo ≤ box d h := by
  have diff := colored sc su (Nat.le_refl _) (Nat.le_refl _)
  have bygrid := count_grid d h _ (by
    intro v hv
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    exact valid_tag ph) diff
  simpa using bygrid

def Realized (z : Sign) (N d h L : Nat) (loc : Row → Nat) (x : Row) :=
  loc x < L ∧ ∀ j, 1 ≤ j → j ≤ d → tag z N d h 0 (loc x) j = x j

theorem full_grid (sc : Short (flip z) 0 N d)
    (su : Short z 0 L (h-1)) (ln : L ≤ N) (ph : 1 ≤ h)
    (full : L = box d h) :
    ∃ loc, ∀ x, Good d h x → Realized z N d h L loc x := by
  have diff := colored sc su (Nat.le_refl _) ln
  have existsloc : ∀ x, ∃ v, Good d h x →
      v < L ∧ ∀ j, 1 ≤ j → j ≤ d → tag z N d h 0 v j = x j := by
    intro x
    by_cases hx : Good d h x
    · obtain ⟨f,hf,eq⟩ := cover d h _ (by
        intro v hv
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
        exact valid_tag ph) diff (by simpa using full) x hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hf
      exact ⟨v,fun _ => ⟨(in_range hv).2,eq⟩⟩
    · exact ⟨0,fun hg => False.elim (hx hg)⟩
  exact ⟨fun f => Classical.choose (existsloc f),fun f => Classical.choose_spec (existsloc f)⟩

end PrefixETV

namespace PrefixETV.Terminal
variable {k m i j a b : Nat} {f g l r : Row}

def Same (k : Nat) (f g : Row) := ∀ i, 1 ≤ i → i ≤ k → f i = g i

def Frame (k m : Nat) (l r : Row) :=
  (∀ i, 1 ≤ i → i ≤ k → 1 ≤ l i ∧ l i < r i ∧ r i ≤ m) ∧
  ∀ i, 1 ≤ i → i < k → r i ≤ l (i+1)+1

def Select (k : Nat) (l r f : Row) :=
  ∀ i, 1 ≤ i → i ≤ k → f i = l i ∨ f i = r i

def Represents (L : List Row) (k : Nat) (f : Row) :=
  ∃ x ∈ L, Same k x f

def Avoid (k m : Nat) (L : List Row) :=
  ∀ ⦃l r⦄, Frame k m l r →
  (∀ f, Good k m f → Select k l r f → Represents L k f) → False

theorem congr_good (hf : Good k m f) (eq : Same k f g) : Good k m g := by
  constructor
  · intro i hi ik
    rw [← eq i hi ik]
    exact hf.1 i hi ik
  · intro i j hi ij jk
    rw [← eq i hi (by omega), ← eq j (by omega) jk]
    exact hf.2 i j hi ij jk

theorem good_adj (bnd : ∀ i, 1 ≤ i → i ≤ k → 1 ≤ f i ∧ f i ≤ m)
    (adj : ∀ i, 1 ≤ i → i < k → f i ≤ f (i+1)) : Good k m f := by
  refine ⟨bnd,?_⟩
  intro i j hi ij jk
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega) (by omega)) (adj j (by omega) (by omega))

theorem Frame.left (fr : Frame k m l r) : Good k m l := by
  apply good_adj
  · intro i pi ik; have := fr.1 i pi ik; omega
  · intro i pi ik; have := fr.1 i pi (by omega); have := fr.2 i pi ik; omega

theorem Frame.right (fr : Frame k m l r) : Good k m r := by
  apply good_adj
  · intro i pi ik; have := fr.1 i pi ik; omega
  · intro i pi ik
    have := fr.1 (i+1) (by omega) ik
    have := fr.2 i pi ik
    omega

def put (k : Nat) (f : Row) (x : Nat) : Row := fun i => if i ≤ k then f i else x

theorem frame_ext (fr : Frame k (a+1) l r) (ab : a < b) (bm : b ≤ m)
    (pa : 1 ≤ a) : Frame (k+1) m (put k l a) (put k r b) := by
  constructor
  · intro i pi ik
    unfold put
    split
    · have := fr.1 i pi (by omega); omega
    · omega
  · intro i pi ik
    rw [put,if_pos (by omega : i ≤ k)]
    by_cases it : i < k
    · rw [put,if_pos (by omega : i+1 ≤ k)]; exact fr.2 i pi it
    · rw [put,if_neg (by omega : ¬ i+1 ≤ k)]
      exact (fr.1 i pi (by omega)).2.2

-- With a zero low choice, the last coordinate must equal b.
-- For such an extension we instead need k actual positions in [1,1].
theorem no_frame_one (fr : Frame k 1 l r) (pk : 1 ≤ k) : False := by
  have := fr.1 1 (by decide) pk
  omega

theorem unique_rep {L : List Row} (nd : L.Pairwise (Diff k))
    (hf : f ∈ L) (hg : g ∈ L) (eq : Same k f g) : f = g := by
  induction L with
  | nil => simp at hf
  | cons x L ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp nd
    rcases List.mem_cons.mp hf with rfl|a
    · rcases List.mem_cons.mp hg with rfl|b
      · rfl
      obtain ⟨i,pi,ik,d⟩ := head _ b
      exact (d (eq i pi ik)).elim
    rcases List.mem_cons.mp hg with rfl|b
    · obtain ⟨i,pi,ik,d⟩ := head _ a
      exact (d (eq i pi ik).symm).elim
    · exact ih tail a b
end PrefixETV.Terminal

namespace PrefixETV.Terminal

structure Space where
  z : Sign
  N : Nat
  m : Nat
  k : Nat
  size : 3 ≤ m
  pk : 1 ≤ k
  cap : Short (flip z) 0 N (k+1)
  cup : Short z 0 N (m-1)
  apart : Separate z N (m-1) (k+1)

namespace Space
noncomputable section
open Classical
variable (P : Space) {i j a b x y t r s : Nat} {f g : Row}

def hue (x y : Nat) := col P.z P.N (P.k+1) x y
def UpCup (x y r : Nat) := ∃ a b, Walk P.z a b x y r
def up (x y : Nat) := mx (P.UpCup x y) (P.m-1)
def mark (x : Nat) : Row := tag P.z P.N (P.k+1) P.m 0 x
def Has (x : Nat) (f : Row) := x < P.N ∧ Same (P.k+1) (P.mark x) f
def hit (f : Row) := ∃ x, P.Has x f
def loc (f : Row) := if h : P.hit f then Classical.choose h else 0
theorem at_loc (u : P.hit f) : P.Has (P.loc f) f := by
  rw [loc,dif_pos u]
  exact Classical.choose_spec u

theorem good (x : Nat) : Good (P.k+1) P.m (P.mark x) :=
  valid_tag (by have := P.size; omega)

theorem bounds (xy : x < y) (yn : y < P.N) :
    1 ≤ P.hue x y ∧ P.hue x y ≤ P.k+1 :=
  col_bounds xy yn (by omega)

theorem step (xy : x < y) (yn : y < P.N) :
    P.mark x (P.hue x y) ≤ P.up x y ∧ P.up x y < P.mark y (P.hue x y) := by
  obtain ⟨a,b,w,_⟩ := extend_last (h:=P.m) P.cap (Nat.le_refl _)
    (Nat.zero_le _) xy yn rfl (Nat.le_refl _)
  have hi := P.cup w (Nat.zero_le _) yn
  have low : P.mark x (P.hue x y) ≤ P.up x y := le_mx hi ⟨a,b,w⟩
  have bds := P.bounds xy yn
  have ok := (P.good x).1 _ bds.1 bds.2
  have maxw : P.UpCup x y (P.up x y) := mx_get (Nat.le_trans ok.1 low)
  obtain ⟨p,q,u⟩ := maxw
  exact ⟨low,Nat.lt_succ_of_le (le_mx (mx_le _ _) ⟨p,q,x,u,Nat.zero_le _,Nat.le_refl _⟩)⟩

theorem tagged (hx : P.Has x f) (hy : P.Has y g)
    (le : ∀ i, 1 ≤ i → i ≤ P.k+1 → f i ≤ g i) (ne : Diff (P.k+1) f g) :
    x < y ∧ 1 ≤ P.hue x y ∧ P.hue x y ≤ P.k+1 ∧
    f (P.hue x y) ≤ P.up x y ∧ P.up x y < g (P.hue x y) := by
  rcases Nat.lt_trichotomy x y with u|rfl|u
  · have ⟨l,r'⟩ := P.bounds u hy.1
    have s' := P.step u hy.1
    rw [hx.2 _ l r',hy.2 _ l r'] at s'
    exact ⟨u,l,r',s'⟩
  · obtain ⟨i,pi,id',d⟩ := ne
    exact (d ((hx.2 i pi id').symm.trans (hy.2 i pi id'))).elim
  · have ⟨l,r'⟩ := P.bounds u hx.1
    have s' := P.step u hx.1
    rw [hy.2 _ l r',hx.2 _ l r'] at s'
    have := le _ l r'
    omega

theorem just (hx : P.Has x f) (hy : P.Has y g)
    (pi : 1 ≤ i) (id' : i ≤ P.k+1) (lt : f i < g i)
    (same : ∀ j, 1 ≤ j → j ≤ P.k+1 → j ≠ i → f j = g j) :
    x < y ∧ f i ≤ P.up x y ∧ P.up x y < g i := by
  have le : ∀ j, 1 ≤ j → j ≤ P.k+1 → f j ≤ g j := by
    intro j pj jd
    by_cases eq : j=i
    · rw [eq];omega
    exact Nat.le_of_eq (same j pj jd eq)
  obtain ⟨xy,l,u,h⟩ := P.tagged hx hy le ⟨i,pi,id',Nat.ne_of_lt lt⟩
  by_cases eq : P.hue x y = i
  · rw [eq] at h;exact ⟨xy,h⟩
  have := same _ l u eq
  omega

theorem cap_step (xy : x < y) (yt : y < t) (tn : t < P.N)
    (le : P.up y t ≤ P.up x y) : flip P.z x y t = true := by
  unfold flip
  cases tt : P.z x y t with
  | false => rfl
  | true =>
    have mm := P.size
    have lo : 1 ≤ P.up x y := le_mx (by omega) ⟨x,y,.one xy⟩
    obtain ⟨a,b,w⟩ := mx_get lo
    have u := w.more yt tt
    have ok := P.cup u (Nat.zero_le _) tn
    have bad : P.up x y + 1 ≤ P.up y t := le_mx ok ⟨a,b,u⟩
    omega

theorem walk_seq {w : Sign} {d : Nat} (v : Nat → Nat) (pd : 1 ≤ d)
    (lt : ∀ i, i < d → v i < v (i+1))
    (turn : ∀ i, i+1 < d → w (v i) (v (i+1)) (v (i+2)) = true) :
    ∃ b, Walk w (v 0) b (v (d-1)) (v d) d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases z : d=0
    · subst d;exact ⟨v 1,.one (lt 0 (by decide))⟩
    obtain ⟨b,tr⟩ := ih (by omega) (fun _ l => lt _ (by omega)) (fun _ l => turn _ (by omega))
    have aux := turn (d-1) (by omega)
    rw [show d-1+1=d by omega,show d-1+2=d+1 by omega] at aux
    exact ⟨b,tr.more (lt d (by omega)) aux⟩

end
end Space
end PrefixETV.Terminal

namespace PrefixETV.Terminal.Space
noncomputable section
open Classical
variable (P : Space) {i j a b h x y t r s : Nat} {f g l u : Row}

def terminal (f : Row) := put P.k f P.m
def prev (f : Row) (i : Nat) := if i=1 then 1 else f (i-1)-1
def pin (f : Row) (r : Nat) : Row :=
  fun i => min (P.terminal f i) (max r (prev f i))

theorem top : P.terminal f (P.k+1) = P.m := by simp [terminal,put,show ¬ P.k+1 ≤ P.k by omega]

theorem term_eq (ik : i ≤ P.k) : P.terminal f i = f i := by simp [terminal,put,ik]

theorem valid_term (hf : Good P.k P.m f) : Good (P.k+1) P.m (P.terminal f) := by
  constructor
  · intro i pi ik
    by_cases h : i ≤ P.k
    · rw [P.term_eq h];exact hf.1 i pi h
    · rw [show i=P.k+1 by omega,P.top];have := P.size;omega
  · intro i j pi ij jk
    unfold terminal put
    split <;> split
    · exact hf.2 i j pi ij (by omega)
    · exact (hf.1 i pi (by omega)).2
    · omega
    · exact Nat.le_refl _

theorem prev_bounds (hf : Good P.k P.m f) (pi : 1 ≤ i) (id' : i ≤ P.k+1) :
    prev f i ≤ P.terminal f i ∧ prev f i < P.m := by
  have G := P.valid_term hf
  have a := G.1 i pi id'
  have mm := P.size
  unfold prev
  split
  · omega
  · have b := G.2 (i-1) i (by omega) (by omega) id'
    rw [P.term_eq (by omega : i-1 ≤ P.k)] at b
    omega

theorem pin_first (hf : Good P.k P.m f) (p : 2 ≤ f 1)
    (pi : 1 ≤ i) (id' : i ≤ P.k+1) : P.pin f 1 i = prev f i := by
  have h := P.prev_bounds hf pi id'
  have l : 1 ≤ prev f i := by
    unfold prev
    split
    · omega
    · have := hf.2 1 (i-1) (by decide) (by omega) (by omega)
      omega
  unfold pin;omega

theorem pin_top (hf : Good P.k P.m f) (pi : 1 ≤ i) (id' : i ≤ P.k+1) :
    P.pin f P.m i = P.terminal f i := by
  have := (P.valid_term hf).1 i pi id'
  unfold pin;omega

theorem pin_good (hf : Good P.k P.m f) (pr : 1 ≤ r) (rm : r < P.m) :
    Good (P.k+1) (P.m-1) (P.pin f r) := by
  have g := P.valid_term hf
  constructor
  · intro i pi id'
    have := g.1 i pi id'
    have := P.prev_bounds hf pi id'
    unfold pin;omega
  · intro i j pi ij jk
    have := g.2 i j pi ij jk
    unfold pin
    by_cases st : i=1
    · simp only [st] at *
      rw [show prev f 1=1 by simp [prev]]
      omega
    · have y := hf.2 (i-1) (j-1) (by omega) (by omega) (by omega)
      rw [prev,prev,if_neg st, if_neg (by omega : j ≠ 1)]
      omega

def Pivot (f : Row) (r i : Nat) :=
  1 ≤ i ∧ i ≤ P.k+1 ∧ r < P.terminal f i ∧
  ∀ j, 1 ≤ j → j < i → P.terminal f j ≤ r

theorem pivot (rm : r < P.m) : ∃ i, P.Pivot f r i := by
  have aux : ∀ n, 1 ≤ n → n ≤ P.k+1 → r < P.terminal f n → ∃ i, P.Pivot f r i := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro pn nn rn
      by_cases ex : ∃ j, 1 ≤ j ∧ j < n ∧ r < P.terminal f j
      · obtain ⟨j,pj,jn,rj⟩ := ex
        exact ih j jn pj (by omega) rj
      refine ⟨n,pn,nn,rn,?_⟩
      intro j pj jn
      exact Nat.le_of_not_gt (fun h => ex ⟨j,pj,jn,h⟩)
  exact aux (P.k+1) (by omega) (by omega) (by rwa [P.top])

theorem pin_invert (hf : Good P.k P.m f) (pv : P.Pivot f r i)
    (pj : 1 ≤ j) (jk : j ≤ P.k) :
    f j = if j < i then P.pin f r j else P.pin f r (j+1) + 1 := by
  obtain ⟨pi,ik,a,b'⟩ := pv
  split
  · have u' := b' j pj (by omega)
    unfold pin
    rw [P.term_eq jk] at u' ⊢
    omega
  · have l := (P.valid_term hf).2 i j pi (by omega) (by omega)
    rw [P.term_eq jk] at l
    have u' := P.prev_bounds hf (by omega : 1 ≤ j+1) (by omega)
    have eq : prev f (j+1) = f j-1 := by simp [prev,show j ≠ 0 by omega]
    rw [eq] at u'
    have mon := (P.valid_term hf).2 j (j+1) pj (by omega) (by omega)
    rw [P.term_eq jk] at mon
    unfold pin
    rw [eq]
    have v := hf.1 j pj jk
    omega

theorem jump (pr : 1 ≤ r) (rm : r < P.m) :
    Diff (P.k+1) (P.pin f r) (P.pin f (r+1)) := by
  obtain ⟨i,pi,id',top',less⟩ := P.pivot (f:=f) (r:=r) rm
  have lo : prev f i ≤ r := by
    unfold prev
    split
    · omega
    · have := less (i-1) (by omega) (by omega)
      rw [P.term_eq (by omega : i-1 ≤ P.k)] at this
      omega
  exact ⟨i,pi,id',by unfold pin;omega⟩

end
end PrefixETV.Terminal.Space

namespace PrefixETV.Terminal.Space
noncomputable section
open Classical
variable (P : Space) {i j a b h x y t r s : Nat} {f g l u : Row}

def Complete (f : Row) :=
  P.hit (P.terminal f) ∧
  (2 ≤ f 1 → ∀ r, 1 ≤ r → r < P.m → P.hit (P.pin f r))

theorem relabel (xg : P.Has x g) (eq : Same (P.k+1) g f) : P.Has x f :=
  ⟨xg.1,fun i pi ik => (xg.2 i pi ik).trans (eq i pi ik)⟩

theorem unique (xf : P.Has x f) (yf : P.Has y f) : x = y := by
  have uniq : ∀ a b, P.Has a f → P.Has b f → ¬a<b := by
    intro a b af bf ab
    have h' := P.step ab bf.1
    have c := P.bounds ab bf.1
    rw [af.2 _ c.1 c.2,bf.2 _ c.1 c.2] at h'
    omega
  have := uniq _ _ xf yf
  have := uniq _ _ yf xf
  omega

theorem same_hit (ex : P.hit g) (eq : Same (P.k+1) g f) : P.hit f := by
  obtain ⟨x,p⟩ := ex
  exact ⟨x,P.relabel p eq⟩

theorem same_complete (c : P.Complete g) (eq : Same P.k g f) :
    P.Complete f := by
  have mm := P.pk
  have te : Same (P.k+1) (P.terminal g) (P.terminal f) := by
    intro i pi ik
    unfold terminal put
    split
    · exact eq i pi (by omega)
    · rfl
  refine ⟨P.same_hit c.1 te,?_⟩
  intro p r pr rm
  have q := c.2 (by rw [eq 1 (by decide) mm];exact p) r pr rm
  apply P.same_hit q
  intro i pi ik
  unfold pin prev
  rw [te i pi ik]
  split
  · rfl
  · rw [eq (i-1) (by omega) (by omega)]

theorem pins (hf : Good P.k P.m f) (c : P.Complete f) (p : 2 ≤ f 1)
    (pr : 1 ≤ r) (rm : r ≤ P.m) : P.hit (P.pin f r) := by
  by_cases eq : r=P.m
  · subst r
    exact P.same_hit c.1 (fun i pi ik => (P.pin_top hf pi ik).symm)
  exact c.2 p r pr (by omega)

theorem along (hf : Good P.k P.m f) (c : P.Complete f) (p : 2 ≤ f 1)
    (pr : 1 ≤ r) (rm : r < P.m) :
    let x := P.loc (P.pin f r)
    let y := P.loc (P.pin f (r+1))
    x < y ∧ 1 ≤ P.hue x y ∧ P.hue x y ≤ P.k+1 ∧
      r < P.terminal f (P.hue x y) ∧ prev f (P.hue x y) ≤ r := by
  have a := P.at_loc (P.pins hf c p pr (by omega))
  have b := P.at_loc (P.pins hf c p (r:=r+1) (by omega) rm)
  have ⟨xy,l',r',s'⟩ := P.tagged a b (fun i _ _ => by unfold pin;omega) (P.jump pr rm)
  have helper : ∀ i, P.pin f r i < P.pin f (r+1) i →
      r < P.terminal f i ∧ prev f i ≤ r := by
    intro i v
    unfold pin at v
    omega
  exact ⟨xy,l',r',helper _ (Nat.lt_of_le_of_lt s'.1 s'.2)⟩

theorem principal (hf : Good P.k P.m f) (c : P.Complete f) (p : 2 ≤ f 1)
    (xs : P.Has x (prev f)) (yt : P.Has y (P.terminal f)) :
    ∃ b a, Walk P.z x b a y (P.m-1) := by
  have mm := P.size
  let V := fun i => P.loc (P.pin f (i+1))
  have real : ∀ i, i ≤ P.m-1 → P.Has (V i) (P.pin f (i+1)) :=
    fun i _ => P.at_loc (P.pins hf c p (by omega) (by omega))
  have L : ∀ i, i < P.m-1 → V i < V (i+1) :=
    fun i hi => (P.along hf c p (r:=i+1) (by omega) (by omega)).1
  have turns : ∀ i, i+1 < P.m-1 → P.z (V i) (V (i+1)) (V (i+2)) = true := by
    intro i hi
    apply mono_turn P.cap (Nat.zero_le _) (L i (by omega)) (L (i+1) hi)
      (real (i+2) hi).1
    let a := P.hue (V i) (V (i+1))
    let b := P.hue (V (i+1)) (V (i+2))
    have h1 := (P.along hf c p (r:=i+1) (by omega) (by omega)).2
    have h2 := (P.along hf c p (r:=i+2) (by omega) (by omega)).2
    change 1 ≤ a ∧ a ≤ P.k+1 ∧ i+1 < P.terminal f a ∧ prev f a ≤ i+1 at h1
    change 1 ≤ b ∧ b ≤ P.k+1 ∧ i+2 < P.terminal f b ∧ prev f b ≤ i+2 at h2
    change a ≤ b
    apply Nat.le_of_not_gt
    intro ba
    have mon := (P.valid_term hf).2 b (a-1) (by omega) (by omega) (by omega)
    rw [P.term_eq (by omega : a-1 ≤ P.k)] at mon
    rw [prev,if_neg (by omega : a ≠ 1)] at h1
    omega
  obtain ⟨b,tr⟩ := walk_seq V (by omega : 1 ≤ P.m-1) L turns
  have a := real 0 (by omega)
  have z := real (P.m-1) (Nat.le_refl _)
  rw [show P.m-1+1=P.m by omega] at z
  have p0 := P.unique (P.relabel a (fun i pi ik => P.pin_first hf p pi ik)) xs
  have pn := P.unique (P.relabel z (fun i pi ik => P.pin_top hf pi ik)) yt
  rw [p0,pn] at tr
  exact ⟨_,_,tr⟩

end
end PrefixETV.Terminal.Space

namespace PrefixETV.Terminal.Space
noncomputable section
open Classical
variable (P : Space) {i j a b h x y t r s : Nat} {f g l u : Row}

def Block (l u : Row) :=
  ∀ f, Good P.k P.m f → Select P.k l u f → P.Complete f

def Gate (l u : Row) (h : Nat) :=
  1 ≤ h ∧ h ≤ P.k+1 ∧ prev u h < P.terminal l h

theorem gate_first (z : P.Gate l u h)
    (e : h=1) : 2 ≤ l 1 := by
  subst h
  have := z.2.2
  rw [P.term_eq P.pk,prev,if_pos rfl] at this
  omega

theorem gate_adj (z : P.Gate l u h) (ph : 2 ≤ h) (hk : h ≤ P.k) :
    u (h-1) ≤ l h := by
  have := z.2.2
  rw [P.term_eq hk,prev,if_neg (by omega : h ≠ 1)] at this
  omega

def mix (l u : Row) (h a b : Nat) : Row :=
  fun i => if (a ≤ i ∧ i < h) ∨ b ≤ i then u i else l i

theorem mix_ok (fr : Frame P.k P.m l u) (z : P.Gate l u h)
    (_ah : a ≤ h) (_hb : h ≤ b) :
    Good P.k P.m (mix l u h a b) ∧ Select P.k l u (mix l u h a b) := by
  refine ⟨good_adj ?_ ?_,?_⟩
  · intro i pi ik
    have := fr.1 i pi ik
    unfold mix;split <;> omega
  · intro i pi ik
    have := fr.1 i pi (by omega)
    have := fr.1 (i+1) (by omega) ik
    have := fr.2 i pi ik
    have m : i+1=h → u i ≤ l (i+1) := by
      intro eq
      subst h
      exact P.gate_adj z (by omega) ik
    unfold mix
    split <;> split <;> omega
  · intro i pi ik; unfold mix;split <;> simp

theorem mixed_start (fr : Frame P.k P.m l u) (z : P.Gate l u h)
    (_hb : h ≤ b) : 2 ≤ mix l u h 1 b 1 := by
  have := fr.1 1 (by decide) P.pk
  have := P.gate_first z
  have := z.1
  unfold mix
  split <;> omega

def plus (l u : Row) (h j : Nat) : Row := prev (mix l u h 1 (j-1))
def minus (l u : Row) (h j : Nat) : Row :=
  P.terminal (mix l u h j (P.k+1))

def label (l u : Row) (h j : Nat) : Row :=
  if j ≤ h then P.minus l u h j else plus l u h j

def point (l u : Row) (h j : Nat) := P.loc (P.label l u h j)

theorem meet (fr : Frame P.k P.m l u) (blk : P.Block l u)
    (z : P.Gate l u h) (_pj : 1 ≤ j) :
    P.Has (P.point l u h j) (P.label l u h j) := by
  apply P.at_loc
  unfold label
  split
  · obtain ⟨v,s'⟩ := P.mix_ok fr z (by omega : j ≤ h) z.2.1
    exact (blk _ v s').1
  · have hb : h ≤ j-1 := by omega
    obtain ⟨v,s'⟩ := P.mix_ok fr z z.1 hb
    have st := P.mixed_start fr z hb
    exact P.same_hit ((blk _ v s').2 st 1 (by decide) (by have := P.size;omega))
      (fun _ pi ik => P.pin_first v st pi ik)

theorem at_low (l u : Row) (h : Nat) :
    Same (P.k+1) (P.label l u h h) (P.terminal l) := by
  intro i pi ik
  rw [label,if_pos (Nat.le_refl _)]
  unfold minus terminal put
  split
  · unfold mix;split <;> first | rfl | omega
  · rfl

theorem at_high (l u : Row) (h : Nat) :
    Same (P.k+1) (P.label l u h (h+1)) (prev u) := by
  intro i pi ik
  rw [label,if_neg (by omega : ¬h+1 ≤ h)]
  unfold plus prev
  split
  · rfl
  · rw [mix,if_pos (by omega)]

theorem at_begin (l u : Row) (h : Nat) :
    P.label l u h (P.k+2) = prev (mix l u h 1 (P.k+1)) ∨ P.k+2 ≤ h := by
  by_cases v : P.k+2 ≤ h
  · exact Or.inr v
  left
  rw [label,if_neg v];rfl

theorem bridge (fr : Frame P.k P.m l u) (blk : P.Block l u) :
    ∃ h, P.Gate l u h ∧ P.point l u h (h+1) < P.point l u h h ∧
      prev u h ≤ P.up (P.point l u h (h+1)) (P.point l u h h) ∧
      P.up (P.point l u h (h+1)) (P.point l u h h) < P.terminal l h := by
  have pk := P.pk
  have hu := blk u fr.right (fun _ _ _ => Or.inr rfl)
  have hl := blk l fr.left (fun _ _ _ => Or.inl rfl)
  have p : 2 ≤ u 1 := by have := fr.1 1 (by decide) pk;omega
  have mm := P.size
  have hq := P.at_loc (P.same_hit (hu.2 p 1 (by decide) (by omega))
    (f:=prev u) (fun i pi ik => P.pin_first fr.right p pi ik))
  have hx := P.at_loc hl.1
  have le : ∀ i, 1 ≤ i → i ≤ P.k+1 → prev u i ≤ P.terminal l i := by
    intro i pi ik
    by_cases f1 : i=1
    · subst i; rw [P.term_eq pk,prev,if_pos rfl]
      exact (fr.1 1 (by decide) pk).1
    rw [prev,if_neg f1]
    by_cases em : i=P.k+1
    · subst i;rw [P.top,Nat.add_sub_cancel]
      have := fr.1 P.k pk (Nat.le_refl _);omega
    have h' := fr.2 (i-1) (by omega) (by omega)
    rw [show i-1+1=i by omega] at h'
    rw [P.term_eq (by omega : i ≤ P.k)]
    omega
  have ne : Diff (P.k+1) (prev u) (P.terminal l) := by
    refine ⟨P.k+1,by omega,by omega,?_⟩
    rw [P.top,prev,if_neg (by omega : P.k+1 ≠ 1),Nat.add_sub_cancel]
    have := fr.1 P.k pk (Nat.le_refl _)
    omega
  obtain ⟨lt,a',b',lo,hi⟩ := P.tagged hq hx le ne
  let h := P.hue (P.loc (prev u)) (P.loc (P.terminal l))
  have z : P.Gate l u h := ⟨a',b',Nat.lt_of_le_of_lt lo hi⟩
  have eq1 := P.unique (P.relabel (P.meet fr blk z (by omega : 1 ≤ h+1)) (P.at_high l u h)) hq
  have eq2 := P.unique (P.relabel (P.meet fr blk z z.1) (P.at_low l u h)) hx
  refine ⟨h,z,?_⟩
  rw [eq1,eq2]
  exact ⟨lt,lo,hi⟩

end
end PrefixETV.Terminal.Space

namespace PrefixETV.Terminal.Space
noncomputable section
open Classical
variable (P : Space) {i j a b h x y t r s : Nat} {f g l u : Row}

def low (l u : Row) (h j : Nat) :=
  if j < h then l j else if j=h then prev u j else prev l j
def high (l u : Row) (h j : Nat) :=
  if j < h then u j else if j=h then P.terminal l j else prev u j
def Center (l u : Row) (h : Nat) :=
  P.point l u h (h+1) < P.point l u h h ∧
  prev u h ≤ P.up (P.point l u h (h+1)) (P.point l u h h) ∧
  P.up (P.point l u h (h+1)) (P.point l u h h) < P.terminal l h

theorem placed (fr : Frame P.k P.m l u) (blk : P.Block l u)
    (z : P.Gate l u h) (ht : P.Center l u h) (pj : 1 ≤ j) (jk : j ≤ P.k+1) :
    P.point l u h (j+1) < P.point l u h j ∧
    low l u h j ≤ P.up (P.point l u h (j+1)) (P.point l u h j) ∧
    P.up (P.point l u h (j+1)) (P.point l u h j) < P.high l u h j := by
  have src := P.meet fr blk z (by omega : 1 ≤ j+1)
  have dst := P.meet fr blk z pj
  have hh := z.1
  have hk := z.2.1
  unfold low high
  rcases Nat.lt_trichotomy j h with lt|eq|gt
  · rw [if_pos lt,if_pos lt]
    rw [label,if_pos (by omega : j+1 ≤ h)] at src
    rw [label,if_pos (by omega : j ≤ h)] at dst
    have jk' : j ≤ P.k := by omega
    have p : P.minus l u h (j+1) j = l j := by
      rw [minus,P.term_eq jk',mix,if_neg (by omega)]
    have q : P.minus l u h j j = u j := by
      rw [minus,P.term_eq jk',mix,if_pos (by omega)]
    have step := P.just src dst pj jk (by rw [p,q];exact (fr.1 j pj jk').2.1) (by
      intro i pi ik ne
      unfold minus terminal put
      split
      · unfold mix
        split <;> split <;> first | rfl | omega
      · rfl)
    rwa [p,q] at step
  · subst j;simpa [Center] using ht
  · rw [if_neg (by omega : ¬j<h),if_neg (by omega : ¬j<h),
        if_neg (by omega : j ≠ h),if_neg (by omega : j ≠ h)]
    rw [label,if_neg (by omega : ¬ j+1 ≤ h)] at src
    rw [label,if_neg (by omega : ¬ j ≤ h)] at dst
    have p : plus l u h (j+1) j = prev l j := by
      unfold plus prev
      split
      · rfl
      · rw [mix,if_neg (by omega)]
    have q : plus l u h j j = prev u j := by
      unfold plus prev
      split
      · rfl
      · rw [mix,if_pos (by omega)]
    have step := P.just src dst pj jk (by
      rw [p,q,prev,prev,if_neg (by omega : j≠1),if_neg (by omega : j≠1)]
      have := fr.1 (j-1) (by omega) (by omega)
      omega) (by
        intro i pi ik ne
        unfold plus prev
        split
        · rfl
        · unfold mix
          split <;> split <;> first | rfl | omega)
    rwa [p,q] at step

theorem between (fr : Frame P.k P.m l u) (z : P.Gate l u h)
    (pj : 1 ≤ j) (jk : j ≤ P.k) : P.high l u h j ≤ low l u h (j+1)+1 := by
  have hp := z.1
  unfold high low
  by_cases le : j+1 < h
  · rw [if_pos (by omega : j < h),if_pos le]
    exact fr.2 j pj (by have := z.2.1;omega)
  by_cases eq : j+1=h
  · rw [if_pos (by omega : j<h),if_neg le,if_pos eq,prev,if_neg (by omega : j+1 ≠ 1),Nat.add_sub_cancel]
    omega
  have eqp : prev l (j+1) = l j-1 := by simp [prev,show j≠0 by omega]
  rw [if_neg (by omega : ¬j<h),if_neg le,if_neg eq,eqp]
  by_cases eq' : j=h
  · rw [if_pos eq',P.term_eq jk];omega
  rw [if_neg eq',prev,if_neg (by omega : j ≠ 1)]
  have b' := fr.2 (j-1) (by omega) (by omega)
  rw [show j-1+1=j by omega] at b'
  omega

theorem no_block (fr : Frame P.k P.m l u) (blk : P.Block l u) : False := by
  obtain ⟨h,z,hc⟩ := P.bridge fr blk
  have hh := z.1
  have hk := z.2.1
  let V := fun i => P.point l u h (P.k+2-i)
  have lt : ∀ i, i < P.k+1 → V i < V (i+1) := by
    intro i ik
    have lt := (P.placed fr blk z hc (j:=P.k+1-i) (by omega) (by omega)).1
    unfold V
    rwa [show P.k+2-i=P.k+1-i+1 by omega,show P.k+2-(i+1)=P.k+1-i by omega]
  have turn : ∀ i, i+1 < P.k+1 → flip P.z (V i) (V (i+1)) (V (i+2)) = true := by
    intro i ik
    have a := P.placed fr blk z hc (j:=P.k-i) (by omega) (by omega)
    have b' := P.placed fr blk z hc (j:=P.k-i+1) (by omega) (by omega)
    have c := P.between fr z (j:=P.k-i) (by omega) (by omega)
    have n := (P.meet fr blk z (by omega : 1 ≤ P.k-i)).1
    unfold V
    rw [show P.k+2-(i+2)=P.k-i by omega,show P.k+2-(i+1)=P.k-i+1 by omega,
      show P.k+2-i=P.k-i+1+1 by omega]
    exact P.cap_step b'.1 a.1 n (by omega)
  obtain ⟨b,cap'⟩ := walk_seq V (by omega : 1 ≤ P.k+1) lt turn
  unfold V at cap'
  rw [Nat.sub_zero,show P.k+2-(P.k+1)=1 by omega] at cap'
  have p := P.meet fr blk z (by omega : 1 ≤ P.k+2)
  have q := P.meet fr blk z (by decide : 1 ≤ 1)
  rw [(P.at_begin l u h).resolve_right (by omega)] at p
  rw [label,if_pos hh,minus] at q
  have ⟨v,w⟩ := P.mix_ok fr z hh hk
  obtain ⟨x,y,cup'⟩ := P.principal v (blk _ v w) (P.mixed_start fr z hk) p q
  exact P.apart cup' cap' q.1

theorem avoid_box {L : List Row}
    (complete : ∀ f ∈ L, P.Complete f) : Avoid P.k P.m L := by
  intro l r fr ex
  apply P.no_block fr
  intro f hf sel
  obtain ⟨g,hg,eq⟩ := ex f hf sel
  exact P.same_complete (complete g hg) eq

end
end PrefixETV.Terminal.Space

namespace PrefixETV.Terminal
noncomputable section
open Classical
variable {L : List Row} {k m p c e i j b n : Nat} {x y l r : Row}

def sumN : Nat → (Nat → Nat) → Nat
 | 0,_ => 0
 | n+1,f => sumN n f + f n

theorem sumLe {f g : Nat → Nat} (le : ∀ i, i<n → f i ≤ g i) :
    sumN n f ≤ sumN n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [sumN,sumN]
    exact Nat.add_le_add (ih (fun _ b => le _ (by omega))) (le n (by omega))

theorem sumAdd (n : Nat) (f g : Nat → Nat) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN,ih]; omega

theorem sumConst (n c : Nat) : sumN n (fun _ => c) = n*c := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,ih,Nat.succ_mul]

def bit (B : Prop) := if B then 1 else 0

theorem bitLe {A B : Prop} (e : A → B) : bit A ≤ bit B := by
  unfold bit;split <;> split <;> grind

theorem strictSum {f g : Nat → Nat} (le : ∀ i, i<n → f i ≤ g i)
    (w : ∃ j, j<n ∧ f j < g j) : sumN n f < sumN n g := by
  induction n with
  | zero => obtain ⟨j,h,_⟩ := w;omega
  | succ n ih =>
    have a : ∀ i, i<n → f i ≤ g i := fun i l => le i (by omega)
    rw [sumN,sumN]
    obtain ⟨i,l,lt⟩ := w
    by_cases q : i=n
    · subst i;have := sumLe a;omega
    have := le n (by omega)
    have := ih a ⟨i,by omega,lt⟩
    omega

theorem oneSum (n k a : Nat) (h : k < n) :
    sumN n (fun j => if j=k then a else 0) = a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumN]
    split
    next eq =>
      have eq0 : sumN n (fun j => if j=k then a else 0) ≤ sumN n (fun _ => 0) := by
        apply sumLe;intro i u;rw [if_neg (by omega : i≠k)];omega
      rw [sumConst] at eq0;omega
    next ne => rw [ih (by omega),Nat.add_zero]

def takeIf (L : List Row) (p : Row → Prop) := L.filter (fun x => decide (p x))

theorem member {p : Row → Prop} : x ∈ takeIf L p ↔ x ∈ L ∧ p x := by
  simp [takeIf]
theorem pair {p : Row → Prop} (nd : L.Pairwise (Diff k)) :
    (takeIf L p).Pairwise (Diff k) := nd.filter _
theorem splitLen (L : List Row) (p : Row → Prop) :
    (takeIf L p).length + (takeIf L (fun x => ¬p x)).length = L.length := by
  simpa [takeIf] using cut_len (fun x => decide (p x)) L

def total : List Row → (Row → Nat) → Nat
  | [],_ => 0
  | x::xs,w => w x + total xs w

theorem totalLe {u w : Row → Nat} (le : ∀ x ∈ L, u x ≤ w x) : total L u ≤ total L w := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [total,total]
    exact Nat.add_le_add (le x List.mem_cons_self) (ih (fun a h => le a (List.mem_cons_of_mem _ h)))
theorem totalAdd (L : List Row) (u w : Row → Nat) :
    total L (fun x => u x+w x) = total L u + total L w := by
  induction L with
  | nil => rfl
  | cons x xs ih => rw [total,ih,total,total];omega

theorem totalConst (L : List Row) (a : Nat) : total L (fun _ => a) = L.length*a := by
  induction L with
  | nil => simp [total]
  | cons x xs ih => rw [total,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem interchange (L : List Row) (m : Nat) (f : Row → Nat → Nat) :
    total L (fun x => sumN m (f x)) = sumN m (fun i => total L (fun x => f x i)) := by
  induction L with
  | nil => simp [total,sumConst]
  | cons x xs ih => rw [total,ih]; exact (sumAdd _ (f x) _).symm

theorem charge (L : List Row) (p : Row → Prop) (a : Nat) :
    total L (fun x => if p x then a else 0) = (takeIf L p).length * a := by
  induction L with
  | nil => simp [total,takeIf]
  | cons x xs ih =>
    rw [total,ih]
    by_cases q : p x
    · simp [takeIf,q,Nat.add_mul,Nat.add_comm]
    · simp [takeIf,q]

theorem total_count (L : List Row) (p : Row → Prop) :
    total L (fun x => bit (p x)) = (takeIf L p).length := by
  simpa [bit] using charge L p 1

theorem count_parts (L : List Row) (m : Nat) (f : Row → Nat)
    (ok : ∀ x ∈ L, f x < m) :
    L.length = sumN m (fun i => (takeIf L (fun x => f x = i)).length) := by
  have eq : ∀ i, (takeIf L (fun x => f x = i)).length =
      total L (fun x => if i=f x then 1 else 0) := by
    intro i;simpa [eq_comm] using (charge L (fun x => f x=i) 1).symm
  conv => rhs;arg 2;ext i;rw [eq i]
  rw [← interchange L m (fun x i => if i=f x then 1 else 0)]
  have hh : ∀ x ∈ L, sumN m (fun i => if i=f x then 1 else 0) = 1 :=
    fun x h => oneSum m _ 1 (ok x h)
  have a := totalLe (u:=fun x => sumN m (fun i => if i=f x then 1 else 0))
      (w:=fun _ => 1) (L:=L) (fun x h => Nat.le_of_eq (hh x h))
  have b := totalLe (u:=fun _ => 1) (w:=fun x => sumN m (fun i => if i=f x then 1 else 0))
      (L:=L) (fun x h => Nat.le_of_eq (hh x h).symm)
  rw [totalConst,Nat.mul_one] at a b
  exact Nat.le_antisymm b a

end
end PrefixETV.Terminal

namespace PrefixETV.Terminal
noncomputable section
open Classical
variable {L : List Row} {k m p c e i j b n : Nat} {x y l r : Row}

structure Family (k m : Nat) (L : List Row) : Prop where
  good : ∀ x ∈ L, Good k m x
  diff : L.Pairwise (Diff k)
  avoid : Avoid k m L

def Bill (k : Nat) (L : List Row) (x : Row) (c : Nat) :=
  c < x (k+1) ∧
  (x k = c+1 ∨ ∃ y ∈ L, Same k x y ∧ y (k+1)=c)

def batch (k : Nat) (L : List Row) (c e : Nat) :=
  takeIf L (fun x => Bill k L x c ∧ x (k+1)=e)

theorem bill_low (pk : 1 ≤ k) (s : Family (k+1) m L) (xd : Bill k L x c) :
    x k ≤ c+1 := by
  rcases xd.2 with h|⟨y,ym,eq,ey⟩
  · omega
  have tet := (s.good y ym).2 k (k+1) pk (by omega) (by omega)
  rw [eq k pk (by omega)]
  omega

theorem batch_good (pk : 1 ≤ k) (s : Family (k+1) m L) (mem : x ∈ batch k L c e) :
    Good k (c+1) x := by
  obtain ⟨xm,d,_⟩ := member.mp mem
  have lx := bill_low pk s d
  have g := s.good x xm
  constructor
  · intro i pi ik
    exact ⟨(g.1 i pi (by omega)).1,Nat.le_trans (g.2 i k pi ik (by omega)) lx⟩
  · intro i j pi ij jk;exact g.2 i j pi ij (by omega)

theorem chop (eq : Same k x y) (last : x (k+1) = y (k+1)) :
    Same (k+1) x y := by
  intro i pi ik
  by_cases s : i ≤ k
  · exact eq i pi s
  rw [show i=k+1 by omega,last]

theorem truncated {A : List Row} (u : A.Pairwise (Diff (k+1)))
    (same : ∀ x ∈ A, ∀ y ∈ A, Same k x y → x (k+1)=y (k+1)) :
    A.Pairwise (Diff k) := by
  apply List.Pairwise.imp_of_mem _ u
  intro x y hx hy d
  apply Classical.byContradiction
  intro bad
  have eq : Same k x y := fun i pi ik => Classical.byContradiction fun ne => bad ⟨i,pi,ik,ne⟩
  obtain ⟨i,pi,ik,ne⟩ := d
  exact ne (chop eq (same _ hx _ hy eq) _ pi ik)

theorem batch_family (pk : 1 ≤ k) (s : Family (k+1) m L)
    (ce : c < e) (em : e ≤ m) : Family k (c+1) (batch k L c e) := by
  refine ⟨fun _ => batch_good pk s, truncated (pair s.diff) ?_, ?_⟩
  · intro x hx y hy _
    exact (member.mp hx).2.2.trans (member.mp hy).2.2.symm
  intro l r fr ex
  have pc : 1 ≤ c := by
    by_cases z : c=0
    · subst c;exact (no_frame_one fr pk).elim
    · omega
  apply s.avoid (frame_ext fr ce em pc)
  intro f hf sel
  have s' : Select k l r f := by
    intro i pi ik
    have := sel i pi (by omega)
    rwa [put,put,if_pos ik,if_pos ik] at this
  have hf' : Good k (c+1) f := by
    constructor
    · intro i pi ik
      have q := fr.1 i pi ik
      have := s' i pi ik
      omega
    · intro i j pi ij jk;exact hf.2 i j pi ij (by omega)
  obtain ⟨x,hx,eq⟩ := ex _ hf' s'
  obtain ⟨xm,hd,xe⟩ := member.mp hx
  have last := sel (k+1) (by omega) (by omega)
  simp only [put,if_neg (by omega : ¬ k+1≤k)] at last
  rcases last with fc|fe
  · have le := hf.2 k (k+1) pk (by omega) (by omega)
    have a := eq k pk (by omega)
    rcases hd.2 with h|⟨y,ym,sy,cy⟩
    · omega
    exact ⟨y,ym,chop (fun i pi ik => (sy i pi ik).symm.trans (eq i pi ik))
      (cy.trans fc.symm)⟩
  exact ⟨x,xm,chop eq (xe.trans fe.symm)⟩

def price (k m : Nat) (L : List Row) (x : Row) :=
  sumN m (fun i => bit (Bill k L x i))

theorem price_strict (pk : 1 ≤ k) (s : Family (k+1) m L)
    (xm : x ∈ L) (ym : y ∈ L) (eq : Same k x y) (lt : x (k+1) < y (k+1)) :
    price k m L x < price k m L y := by
  have same := eq k pk (Nat.le_refl _)
  unfold price
  apply strictSum
  · intro i _
    apply bitLe
    intro bp
    refine ⟨Nat.lt_trans bp.1 lt,?_⟩
    rcases bp.2 with b'|⟨v,hv,sv,nv⟩
    · left;omega
    exact Or.inr ⟨v,hv,fun j pj jk => (eq j pj jk).symm.trans (sv j pj jk),nv⟩
  refine ⟨x (k+1),?_⟩
  have bd : y (k+1) ≤ m := ((s.good _ ym).1 (k+1) (by omega) (by omega)).2
  have pos : Bill k L y (x (k+1)) :=
    ⟨lt,Or.inr ⟨x,xm,(fun i pi ik => (eq i pi ik).symm),rfl⟩⟩
  have neg : ¬Bill k L x (x (k+1)) := fun h => Nat.lt_irrefl _ h.1
  exact ⟨by omega,by simp [bit,pos,neg]⟩

end
end PrefixETV.Terminal

namespace PrefixETV.Terminal
noncomputable section
open Classical
variable {L : List Row} {k m p c e i j b n : Nat} {x y l r : Row}

theorem fromSum (m a : Nat) :
    sumN m (fun i => bit (a ≤ i+1)) = m+1-max 1 a := by
  induction m with
  | zero => rw [sumN];omega
  | succ n ih =>
    rw [sumN,ih]
    by_cases h : a ≤ n+1
    · rw [show bit (a ≤ n+1)=1 by simp [bit,h]];omega
    · rw [show bit (a ≤ n+1)=0 by simp [bit,h]];omega

theorem price_range (pk : 1 ≤ k) (s : Family (k+1) m L)
    (xm : x ∈ L) : 1 ≤ price k m L x ∧ price k m L x + x k ≤ m+1 := by
  have a := (s.good _ xm).1 k pk (by omega)
  have b := (s.good _ xm).2 k (k+1) pk (by omega) (by omega)
  unfold price
  constructor
  · have p : Bill k L x (x k-1) := ⟨by omega,Or.inl (by omega)⟩
    have h : sumN m (fun _ => 0) < sumN m (fun i => bit (Bill k L x i)) :=
      strictSum (fun _ _ => Nat.zero_le _) ⟨x k-1,by omega,by simp [bit,p]⟩
    rw [sumConst] at h;omega
  · have h : sumN m (fun i => bit (Bill k L x i)) ≤
        sumN m (fun i => bit (x k ≤ i+1)) := sumLe (fun _ _ => bitLe (bill_low pk s))
    rw [fromSum] at h;omega

theorem same_price (pk : 1 ≤ k) (s : Family (k+1) m L) (i : Nat) :
    (takeIf L (fun x => i+1=price k m L x)).length ≤ box k (m-i) := by
  apply count_grid
  · intro x hx
    obtain ⟨xm,px⟩ := member.mp hx
    have a := price_range pk s xm
    have g := s.good _ xm
    constructor
    · intro j pj jk
      have := g.2 j k pj jk (by omega)
      exact ⟨(g.1 j pj (by omega)).1,by omega⟩
    · intro j l' pj jl lk;exact g.2 j l' pj jl (by omega)
  apply truncated (pair s.diff)
  intro x hx y hy eq
  obtain ⟨xm,px⟩ := member.mp hx
  obtain ⟨ym,py⟩ := member.mp hy
  rcases Nat.lt_trichotomy (x (k+1)) (y (k+1)) with lt | lt | lt
  · have := price_strict pk s xm ym eq lt;omega
  · exact lt
  · have := price_strict pk s ym xm (fun i pi ik => (eq i pi ik).symm) lt;omega

def slack (k m p : Nat) := sumN m (fun i => box k (m-i) * (p-(i+1)))

theorem price_total (pk : 1 ≤ k) (s : Family (k+1) m L) (p : Nat) :
    L.length*p ≤ total L (price k m L) + slack k m p := by
  let w := fun (x : Row) (i : Nat) => if i+1=price k m L x then p-(i+1) else 0
  have a : total L (fun _ => p) ≤ total L
      (fun x => price k m L x + sumN m (w x)) := by
    apply totalLe
    intro x xm
    have u := price_range pk s xm
    have := (s.good x xm).1 k pk (by omega)
    let j := price k m L x-1
    have eq : w x = fun i => if i=j then p-(j+1) else 0 := by
      funext i
      unfold w j
      split <;> split <;> omega
    rw [eq,oneSum m j _ (by unfold j;omega)]
    unfold j;omega
  rw [totalConst,totalAdd,interchange] at a
  apply Nat.le_trans a
  apply Nat.add_le_add_left
  unfold slack
  apply sumLe
  intro i _
  unfold w
  have q := charge L (fun x => i+1=price k m L x) (p-(i+1))
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (same_price pk s i))
  rw [← q]
  apply totalLe
  intro x _
  split <;> omega

def budget (f : Nat → Nat) (m : Nat) := sumN m (fun c => (m-c)*f (c+1))

theorem bound_bills (pk : 1 ≤ k) (s : Family (k+1) m L)
    {f : Nat → Nat} (bd : ∀ {n A}, Family k n A → A.length ≤ f n) :
    total L (price k m L) ≤ budget f m := by
  unfold price budget
  rw [interchange L m (fun x i => bit (Bill k L x i))]
  apply sumLe
  intro c cm
  rw [total_count L (fun x => Bill k L x c)]
  let S := takeIf L (fun x => Bill k L x c)
  let v := fun x : Row => x (k+1)-(c+1)
  have good : ∀ x ∈ S, v x < m-c := by
    intro x hx
    obtain ⟨xm,b⟩ := member.mp hx
    have := (s.good x xm).1 (k+1) (by omega) (by omega)
    have := b.1
    unfold v;omega
  change S.length ≤ _
  rw [count_parts S _ v good, ← sumConst]
  apply sumLe
  intro i hi
  have eq : takeIf S (fun x => v x=i) = batch k L c (i+c+1) := by
    unfold S batch takeIf v
    rw [List.filter_filter]
    apply congrArg (fun g => L.filter g)
    funext x
    by_cases b : Bill k L x c
    · have := b.1
      have h : x (k+1)-(c+1)=i ↔ x (k+1)=i+c+1 := by omega
      simp [b,h]
    · simp [b]
  rw [eq]
  exact bd (batch_family pk s (by omega) (by omega))

end
end PrefixETV.Terminal

namespace PrefixETV.Terminal
noncomputable section
open Classical
variable {L : List Row} {k m p c e i j b n : Nat} {x y l r : Row}

theorem single (s : Family 1 m L) : L.length ≤ min 1 m := by
  have lim := count_grid 1 m L s.good s.diff
  have box1 : box 1 m = m := by
    clear s lim
    induction m with
    | zero => rw [box]
    | succ t ih => rw [box,box,ih,Nat.add_comm]
  rw [box1] at lim
  suffices L.length ≤ 1 by omega
  have no : ∀ x ∈ L, ∀ y ∈ L, x 1 < y 1 → False := by
    intro x hx y hy lt
    have fr : Frame 1 m x y := by
      constructor
      · intro i pi ik
        rw [show i=1 by omega]
        exact ⟨((s.good x hx).1 1 (by decide) (by decide)).1,lt,
           ((s.good y hy).1 1 (by decide) (by decide)).2⟩
      · intro i pi ik;omega
    apply s.avoid fr
    intro f _ hf
    rcases hf 1 (by decide) (by decide) with u|u
    · exact ⟨x,hx,fun i pi ik => by rwa [show i=1 by omega,eq_comm]⟩
    · exact ⟨y,hy,fun i pi ik => by rwa [show i=1 by omega,eq_comm]⟩
  cases L with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys =>
      obtain ⟨i,pi,ik,ne⟩ := (List.pairwise_cons.mp s.diff).1 y List.mem_cons_self
      rw [show i=1 by omega] at ne
      rcases Nat.lt_or_gt_of_ne ne with lt|lt
      · exact (no x (by simp) y (by simp) lt).elim
      · exact (no y (by simp) x (by simp) lt).elim

def takeMin (b : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => b
  | n+1 => min (takeMin b f n) (f (n+1))

theorem le_minimum {f : Nat → Nat} (lb : p ≤ b) (h : ∀ i, 1 ≤ i → i ≤ n → p ≤ f i) :
    p ≤ takeMin b f n := by
  induction n with
  | zero => exact lb
  | succ n ih =>
    rw [takeMin]
    have := ih (fun i pi u => h i pi (by omega))
    have := h (n+1) (by omega) (by omega)
    omega

-- F(k,m) uses weak coordinates in [1,m], corresponding to k-subsets of [1,m+k-1].
def F : Nat → Nat → Nat
  | 0, _ => 0
  | 1, m => min 1 m
  | k+2, m => takeMin (box (k+2) m) (fun p =>
      (budget (F (k+1)) m + slack (k+1) m p) / p) m

theorem family_bound (pk : 1 ≤ k) (s : Family k m L) : L.length ≤ F k m := by
  induction k generalizing L m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact single s
    | succ j =>
      have h : 1 ≤ j+1 := by omega
      have totalb := bound_bills h s (f:=F (j+1)) (fun t => ih h t)
      rw [F]
      apply le_minimum (count_grid _ _ _ s.good s.diff)
      intro p pp _
      apply (Nat.le_div_iff_mul_le pp).mpr
      exact Nat.le_trans (price_total h s p) (Nat.add_le_add_right totalb _)

end
end PrefixETV.Terminal

namespace PrefixETV.Terminal.Space
noncomputable section
open Classical
variable (P : Space) {i j a b h x y t r s : Nat} {f g l u : Row}

def listed := (List.range' 0 P.N).map P.mark
def ends := takeIf P.listed (fun f => f (P.k+1) = P.m)
def intern := takeIf P.listed (fun f => f (P.k+1) ≠ P.m)
def kept := takeIf P.ends P.Complete
def lost := takeIf P.ends (fun f => ¬ P.Complete f)

theorem listed_diff : P.listed.Pairwise (Diff (P.k+1)) := by
  have := colored P.cap P.cup (Nat.le_refl _) (Nat.le_refl _)
  simpa only [Nat.sub_zero] using this

theorem pieces : P.N = P.intern.length + P.ends.length ∧
    P.ends.length = P.kept.length + P.lost.length := by
  have a := splitLen P.listed (fun f => f (P.k+1)=P.m)
  have b := splitLen P.ends P.Complete
  have c : P.listed.length=P.N := by simp [listed]
  change P.ends.length + P.intern.length = P.listed.length at a
  change P.kept.length + P.lost.length = P.ends.length at b
  omega

theorem listed_at (mem : f ∈ P.listed) : Good (P.k+1) P.m f ∧ P.hit f := by
  obtain ⟨x,u',e⟩ := List.mem_map.mp mem
  have lt : x < P.N := by simpa using u'
  subst f
  exact ⟨P.good x,x,lt,fun _ _ _ => rfl⟩

theorem intern_good (mem : f ∈ P.intern) : Good (P.k+1) (P.m-1) f := by
  obtain ⟨v,ne⟩ := member.mp mem
  have a := (P.listed_at v).1
  refine ⟨?_,a.2⟩
  intro i pi ik
  have := a.1 i pi ik
  have := a.2 i (P.k+1) pi ik (Nat.le_refl _)
  have := a.1 (P.k+1) (by omega) (Nat.le_refl _)
  omega

theorem end_info (mem : f ∈ P.ends) : Good P.k P.m f ∧ P.hit (P.terminal f) := by
  obtain ⟨v,e⟩ := member.mp mem
  obtain ⟨a,t'⟩ := P.listed_at v
  refine ⟨⟨fun _ pi ik => a.1 _ pi (by omega),
    fun _ _ pi ij jk => a.2 _ _ pi ij (by omega)⟩,P.same_hit t' ?_⟩
  intro j _ jk
  by_cases ok : j ≤ P.k
  · exact (P.term_eq ok).symm
  rw [show j=P.k+1 by omega,P.top,e]

theorem end_diff : P.ends.Pairwise (Diff P.k) := by
  apply truncated (pair P.listed_diff)
  intro f hf g hg _
  exact (member.mp hf).2.trans (member.mp hg).2.symm

theorem kept_bound : P.kept.length ≤ F P.k P.m := by
  apply family_bound P.pk
  exact ⟨fun _ mem => (P.end_info (member.mp mem).1).1,pair P.end_diff,
    P.avoid_box (fun _ mem => (member.mp mem).2)⟩

def Missing (f : Row) (r i : Nat) :=
  1 ≤ r ∧ r < P.m ∧ ¬ P.hit (P.pin f r) ∧ P.Pivot f r i

theorem find_gap (mem : f ∈ P.lost) : ∃ r i, P.Missing f r i := by
  obtain ⟨v,nc⟩ := member.mp mem
  apply Classical.byContradiction
  intro bad
  apply nc
  refine ⟨(P.end_info v).2,?_⟩
  intro _ r pr rm
  obtain ⟨i,pv⟩ := P.pivot (f:=f) rm
  exact Classical.byContradiction (fun no => bad ⟨r,i,pr,rm,no,pv⟩)

def first (f : Row) :=
  if h : f ∈ P.lost then Classical.choose (P.find_gap h) else 0
def slot (f : Row) :=
  if h : f ∈ P.lost then Classical.choose (Classical.choose_spec (P.find_gap h)) else 0
def empty (f : Row) := P.pin f (P.first f)

theorem missing (mem : f ∈ P.lost) : P.Missing f (P.first f) (P.slot f) := by
  rw [first,dif_pos mem,slot,dif_pos mem]
  exact Classical.choose_spec (Classical.choose_spec (P.find_gap mem))

theorem debit (v : f ∈ P.lost) (w : g ∈ P.lost) (eq : P.slot f = P.slot g)
    (df : Diff P.k f g) : Diff (P.k+1) (P.empty f) (P.empty g) := by
  obtain ⟨j,pj,jk,ne⟩ := df
  have a := P.pin_invert (P.end_info (member.mp v).1).1 (P.missing v).2.2.2 pj jk
  have b := P.pin_invert (P.end_info (member.mp w).1).1 (P.missing w).2.2.2 pj jk
  rw [eq] at a
  by_cases q : j < P.slot g
  · rw [if_pos q] at a b
    exact ⟨j,pj,by omega,fun e => ne (a.trans (e.trans b.symm))⟩
  · rw [if_neg q] at a b
    exact ⟨j+1,by omega,by omega,fun e => ne
       (a.trans ((congrArg (fun n : Nat => n+1) e).trans b.symm))⟩

theorem alone (v : f ∈ P.intern) (w : g ∈ P.lost) : Diff (P.k+1) f (P.empty g) := by
  apply Classical.byContradiction
  intro no
  exact (P.missing w).2.2.1 (P.same_hit (P.listed_at (member.mp v).1).2
    (fun i pi ik => Classical.byContradiction (fun ne => no ⟨i,pi,ik,ne⟩)))

end
end PrefixETV.Terminal.Space

namespace PrefixETV.Terminal
namespace Slice
open Nearby
noncomputable section
open Classical
variable {P : Space} {p q : Tag} {v w r i a b m : Nat} {f g : Row}

def Contain (r : Nat) (f : Row) := f 1 = r ∨ f 2 + 1 = r ∨ f 3 + 2 = r
def viewAt (r : Nat) (f : Row) : Tag :=
  if f 1 = r then (f 2-1, f 3-1)
  else if f 2+1 = r then (f 1-1, f 3-1) else (f 1-1, f 2-1)

def liftAt (r : Nat) (p : Tag) : Row := fun i =>
  if i = 1 then min (p.1+1) r
  else if i = 2 then (if p.1+1 ≥ r then p.1+1 else min (p.2+1) (r-1))
  else max (p.2+1) (r-2)

theorem lift_info (hf : Good 3 m f) (u : Contain r f) :
    Valid m (viewAt r f) ∧ Same 3 f (liftAt r (viewAt r f)) := by
  have := hf.1 1 (by decide) (by decide)
  have := hf.2 1 2 (by decide) (by decide) (by decide)
  have := hf.2 2 3 (by decide) (by decide) (by decide)
  have := hf.1 3 (by decide) (by decide)
  unfold viewAt
  split
  · constructor
    · unfold Valid; dsimp only; omega
    · intro i pi ik
      have h : i=1 ∨ i=2 ∨ i=3 := by omega
      rcases h with rfl|rfl|rfl <;> simp [liftAt] <;> (try split) <;> omega
  split
  · constructor
    · unfold Valid;dsimp only; omega
    · intro i pi ik
      have h : i=1 ∨ i=2 ∨ i=3 := by omega
      rcases h with rfl|rfl|rfl <;> simp [liftAt] <;> (try split) <;> omega
  · unfold Contain at u
    constructor
    · unfold Valid;dsimp only; omega
    · intro i pi ik
      have h : i=1 ∨ i=2 ∨ i=3 := by omega
      rcases h with rfl|rfl|rfl <;> simp [liftAt] <;> (try split) <;> omega

def index (r : Nat) (p : Tag) : Bool → Nat
 | false => if p.1+1 < r then 1 else 2
 | true => if p.2+2 < r then 2 else 3

theorem rising (pi : 1≤i) (ik : i≤3)
    (l : liftAt r p i < liftAt r q i) :
    (p.1<q.1 ∧ index r p false≤i ∧ i≤index r q false) ∨
    (p.2<q.2 ∧ index r p true≤i ∧ i≤index r q true) := by
  have h : i=1 ∨ i=2 ∨ i=3 := by omega
  rcases h with rfl|rfl|rfl
  · left; simp [liftAt] at l;simp only [index];split <;> split <;> omega
  · simp [liftAt] at l
    split at l <;> split at l
    · left; simp only [index];split <;> split <;> omega
    · omega
    · left; simp only [index];split <;> split <;> omega
    · right; simp only [index];split <;> split <;> omega
  · right; simp [liftAt] at l; simp only [index];split <;> split <;> omega

end
end Slice
end PrefixETV.Terminal

namespace PrefixETV.Terminal.Slice
open Nearby
noncomputable section
open Classical
variable {P : Space} {p q : Tag} {v w r i a b m : Nat} {f g : Row}

def members (P : Space) (r : Nat) := takeIf P.listed (Contain r)
def cells (P : Space) (r : Nat) := (members P r).map (viewAt r)
def pt (P : Space) (r : Nat) (x : Tag) := P.loc (liftAt r x)
def color (P : Space) (r : Nat) (x y : Tag) := P.hue (pt P r x) (pt P r y)

theorem at_pt (h : P.k = 2) (hp : p ∈ cells P r) :
    Valid P.m p ∧ P.Has (pt P r p) (liftAt r p) := by
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp
  obtain ⟨u,b⟩ := member.mp hf
  obtain ⟨ok,H⟩ := P.listed_at u
  rw [h] at ok
  have info := lift_info ok b
  exact ⟨info.1,P.at_loc (P.same_hit H (by rw [h];exact info.2))⟩

theorem unique_cell (h : P.k=2) : (cells P r).Nodup := by
  have d := P.listed_diff
  rw [h] at d
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (pair (p:=Contain r) d)
  intro x y hx hy neq eq
  obtain ⟨i,pi,ik,n⟩ := neq
  have a := (P.listed_at (member.mp hx).1).1
  have b := (P.listed_at (member.mp hy).1).1
  rw [h] at a b
  have u := (lift_info a (member.mp hx).2).2 i pi ik
  have v := (lift_info b (member.mp hy).2).2 i pi ik
  rw [eq] at u
  exact n (u.trans v.symm)

theorem lift_to (pr : 1≤r) (_hr : r≤m+1) (x : Valid m p) :
    Contain r (liftAt r p) ∧ viewAt r (liftAt r p)=p := by
  have t := x.1
  have j := x.2
  simp [Contain,viewAt,liftAt,Prod.ext_iff]
  split <;> (repeat' first | split | apply And.intro | omega)

theorem disjoint (h : P.k = 2) (pr : 1≤r) (hr : r≤P.m+1)
    (hp : p ∈ cells P r) (hq : q ∈ cells P r) (ne : p≠q) : pt P r p ≠ pt P r q := by
  intro eq
  have a := at_pt h hp
  have b := at_pt h hq
  have same : Same (P.k+1) (liftAt r p) (liftAt r q) := by
    intro i pi ik
    rw [← a.2.2 i pi ik,← b.2.2 i pi ik,eq]
  rw [h] at same
  apply ne
  rw [← (lift_to pr hr a.1).2, ← (lift_to pr hr b.1).2]
  unfold viewAt
  rw [same 1 (by decide) (by decide),same 2 (by decide) (by decide),same 3 (by decide) (by decide)]

def edge (P : Space) (r : Nat) (p q : Tag) (c : Bool) :=
  pt P r p < pt P r q ∧ index r p c ≤ color P r p q ∧ color P r p q ≤ index r q c

theorem rise_to (h : P.k=2) (hp : p ∈ cells P r) (hq : q ∈ cells P r)
    (lt : pt P r p < pt P r q) :
    (p.1<q.1 ∧ edge P r p q false) ∨ (p.2<q.2 ∧ edge P r p q true) := by
  have a := at_pt h hp
  have b := at_pt h hq
  have ⟨pi,ik⟩ := P.bounds lt b.2.1
  have u := P.step lt b.2.1
  rw [a.2.2 _ pi ik,b.2.2 _ pi ik] at u
  rw [h] at ik
  rcases rising pi ik (Nat.lt_of_le_of_lt u.1 u.2) with ⟨l,g⟩|⟨l,g⟩
  · exact Or.inl ⟨l,lt,g⟩
  · exact Or.inr ⟨l,lt,g⟩

def array (h : P.k=2) (pr : 1≤r) (hr : r≤P.m+1) : Panel where
  live := fun p => p∈cells P r
  edge := edge P r
  rule := by
    intro p q hp hq ne
    rcases Nat.lt_or_gt_of_ne (disjoint h pr hr hp hq ne) with l|l
    · rcases rise_to h hp hq l with t|t
      · exact Or.inl t
      · exact Or.inr (Or.inl t)
    exact Or.inr (Or.inr (rise_to h hq hp l))

end
end PrefixETV.Terminal.Slice

namespace PrefixETV.Terminal.Slice
open Nearby
noncomputable section
open Classical
variable {P : Space} {p q : Tag} {v w r i a b m : Nat} {f g : Row}

def At (P : Space) (x a b c : Nat) :=
  x < P.N ∧ P.mark x 1 = a ∧ P.mark x 2 = b ∧ P.mark x 3 = c

theorem marked (h : P.k=2) (q : p ∈ cells P r) :
    At P (pt P r p) (liftAt r p 1) (liftAt r p 2) (liftAt r p 3) := by
  have z := (at_pt h q).2
  exact ⟨z.1,z.2 _ (by omega) (by omega),z.2 _ (by omega) (by omega),z.2 _ (by omega) (by omega)⟩

def Long (P : Space) (x y : Nat) := ∃ b c, Walk P.z x b c y (P.m-1)

theorem adjacent (r : Nat) (p : Tag) {a b : Bool} (h : a=true → b=true) :
    index r p a ≤ index r p b := by
  cases a <;> cases b <;> simp [index] at * <;> split <;> split <;> omega

theorem increasing {h : P.k=2} {pr : 1≤r} {hr : r≤P.m+1}
    {path : Nat → Tag} {s : Nat → Bool}
    (z : (array h pr hr).Path P.m path s) :
    Long P (pt P r (path 0)) (pt P r (path (P.m-1))) := by
  let X := fun j => pt P r (path j)
  have m := P.size
  have step : ∀ j, j+1<P.m → edge P r (path j) (path (j+1)) (s j) :=
    fun j l => (z.step j l).1
  have ord : ∀ j, j<P.m-1 → X j < X (j+1) := fun j l => (step _ (by omega : j+1<P.m)).1
  have turn : ∀ j, j+1<P.m-1 → P.z (X j) (X (j+1)) (X (j+2)) = true := by
    intro j l
    have a := step j (by omega)
    have b := step (j+1) (by omega)
    exact mono_turn P.cap (Nat.zero_le _) a.1 b.1
      (at_pt h (r:=r) (p:=path (j+2)) (z.live _ (by omega))).2.1
      (Nat.le_trans a.2.2 (Nat.le_trans (adjacent r _ (z.mono j (by omega))) b.2.1))
  obtain ⟨b,walk⟩ := Space.walk_seq X (by omega : 1≤P.m-1) ord turn
  exact ⟨b,_,walk⟩

def Link (P : Space) (a b u v : Nat) :=
  ∃ x y, At P x 1 (a-1+u) (b-1+v) ∧ At P y a b P.m ∧ Long P x y

def Base (P : Space) (f : Row) := f 1 = 1 ∨ Link P (f 1) (f 2) 0 0
def NextLow (P : Space) (f : Row) := 2 ≤ f 1 ∧ f 1 < f 2 ∧ Link P (f 1) (f 2) 1 0
def NextHigh (P : Space) (f : Row) := 2 ≤ f 1 ∧ Link P (f 1) (f 2) 0 1
def Extra (f : Row) := 2 ≤ f 1 ∧ f 1=f 2

def Win (P : Space) (r : Nat) (f : Row) :=
  f 3=P.m ∧
    ((r=f 1 ∧ (Base P f ∨ NextHigh P f)) ∨
     (r=f 2+1 ∧ (Base P f ∨ NextLow P f ∨ Extra f)))

theorem coord (u : Good 3 m f) :
    1 ≤ f 1 ∧ f 1 ≤ f 2 ∧ f 2 ≤ f 3 ∧ f 3 ≤ m :=
  ⟨(u.1 _ (by decide) (by decide)).1,u.2 _ _ (by decide) (by decide) (by decide),
    u.2 _ _ (by decide) (by decide) (by decide),(u.1 _ (by decide) (by decide)).2⟩

theorem ends_info {s : Tag} (x : P.Has v (liftAt r p)) (h : P.k = 2)
    (u : Same 3 f (liftAt r p)) (g : Good 3 P.m f)
    (hr : r≤P.m+1) (B : p.2=P.m-1) (A : s.1=0)
    (C : p.1=s.2 ∨ p.1=s.2+1) (e : Contain r f)
    (y : At P w (liftAt r s 1) (liftAt r s 2) (liftAt r s 3))
    (L : Long P w v) : Win P r f := by
  have m := P.size
  have z := coord g
  have k : Same (P.k+1) f (liftAt r p) := by rw [h];exact u
  have he : f 3=P.m := by
    rw [u 3 (by decide) (by decide)]
    simp [liftAt];omega
  have t : At P v (f 1) (f 2) P.m := by
    have funEq : Same (P.k+1) (P.mark v) f :=
      fun j pj jk => (x.2 j pj jk).trans (k j pj jk).symm
    rw [← he];exact ⟨x.1,funEq 1 (by decide) (by omega),funEq 2 (by decide) (by omega),
      funEq 3 (by decide) (by omega)⟩

  have p1 := u 1 (by decide) (by decide)
  have p2 := u 2 (by decide) (by decide)
  simp [liftAt] at p1 p2 y
  unfold Contain at e
  have link : ∀ i j, At P w 1 (f 1-1+i) (f 2-1+j) → Link P (f 1) (f 2) i j :=
    fun _ _ z => ⟨w,v,z,t,L⟩
  refine ⟨he,?_⟩
  rcases e with l|l|l
  · left; refine ⟨l.symm,?_⟩
    by_cases b : f 1=1
    · exact Or.inl (Or.inl b)
    rw [if_pos (by omega : r≤p.1+1)] at p2
    rw [if_neg (by omega : ¬r≤s.1+1)] at y
    rcases C with C|C
    · right; refine ⟨by omega,link 0 1 ?_⟩
      unfold At at y ⊢; omega
    · left; right; apply link;unfold At at y ⊢;omega
  · right; refine ⟨l.symm,?_⟩
    by_cases b : f 1=1
    · exact Or.inl (Or.inl b)
    rw [if_neg (by omega : ¬r≤s.1+1)] at y
    by_cases b' : f 1=f 2
    · exact Or.inr (Or.inr ⟨by omega,b'⟩)
    rcases C with C|C
    · right;left; refine ⟨by omega,by omega,link 1 0 ?_⟩
      unfold At at y ⊢;omega
    · left; right; apply link;unfold At at y ⊢;omega
  · omega

end
end PrefixETV.Terminal.Slice

namespace PrefixETV.Terminal.Slice
open Nearby
noncomputable section
open Classical
variable {P : Space} {p q : Tag} {v w r i a b m : Nat} {f g : Row}

theorem part_win (h : P.k=2) (pr : 1≤r) (hr : r≤P.m+1)
    (u : f ∈ members P r)
    (part : (array h pr hr).Participates P.m (P.m-1) (viewAt r f)) :
    Win P r f := by
  obtain ⟨path,c,z,e⟩ := part
  have x := (at_pt h (r:=r) (p:=path (P.m-1)) (z.live _ (by have := P.size; omega))).2
  have y := marked h (r:=r) (p:=path 0) (z.live 0 (by have := P.size;omega))
  have ⟨a,b,c'⟩ := z.ends
  have t := (P.listed_at (member.mp u).1).1
  rw [h] at t
  have vv := (lift_info t (member.mp u).2).2
  rw [← e] at vv
  exact ends_info x h vv t hr b a c' (member.mp u).2 y (increasing z)

theorem count_win (h : P.k=2) (pr : 1≤r) (hr : r≤P.m+1) :
    (members P r).length ≤ P.m*(P.m-1)/2 + (takeIf (members P r) (Win P r)).length := by
  let B := array h pr hr
  have m := P.size
  have present : ∀ x ∈ cells P r, B.live x := fun _ x => x
  have ct := Panel.count_at (b:=B) (by omega : 2 ≤ P.m) (unique_cell h (r:=r))
    (fun x u => (at_pt h u).1) present (P.m-1) (by omega)
  have bound : (B.pool P.m (P.m-1) (cells P r)).length ≤
      (takeIf (members P r) (Win P r)).length := by
    let ok := fun f => B.Participates P.m (P.m-1) (viewAt r f)
    have cm : (B.pool P.m (P.m-1) (cells P r)).length =
        (takeIf (members P r) ok).length := by
      simp [Panel.pool,cells,List.filter_map,takeIf,ok,Function.comp_def]
    rw [cm, ← total_count,← total_count]
    exact totalLe fun _ u => bitLe (part_win h pr hr u)
  have len : (cells P r).length = (members P r).length := List.length_map _
  omega

def contributes (P : Space) (f : Row) (i : Nat) :=
  bit (Contain (i+1) f ∧ Win P (i+1) f)
def massAt (P : Space) (f : Row) :=
  bit (Base P f) + bit (Base P f) + bit (NextLow P f) + bit (NextHigh P f) + bit (Extra f)
def bill (P : Space) (f : Row) := if f (P.k+1)=P.m then massAt P f else 0

theorem bit_pair {Q S : Prop} : bit (Q ∨ S) ≤ bit Q + bit S := by
  unfold bit;split <;> split <;> split <;> grind

theorem fixed_win (h : P.k=2) (u : f ∈ P.listed) :
    sumN (P.m+1) (contributes P f) ≤ bill P f := by
  have g := (P.listed_at u).1
  rw [h] at g
  have zz := coord g
  rw [bill,h]
  by_cases e : f 3=P.m
  · rw [if_pos e]
    let A := bit (Base P f) + bit (NextHigh P f)
    let B := bit (Base P f) + bit (NextLow P f) + bit (Extra f)
    have hh : sumN (P.m+1) (contributes P f) ≤
        sumN (P.m+1) (fun i => (if i=f 1-1 then A else 0) + (if i=f 2 then B else 0)) := by
      apply sumLe;intro i _
      have sc : contributes P f i ≤
          bit (i+1=f 1 ∧ (Base P f ∨ NextHigh P f)) +
          bit (i+1=f 2+1 ∧ (Base P f ∨ NextLow P f ∨ Extra f)) :=
        Nat.le_trans (bitLe (fun w => w.2.2)) bit_pair
      apply Nat.le_trans sc
      apply Nat.add_le_add
      · split
        · exact Nat.le_trans (bitLe (fun w => w.2)) bit_pair
        · unfold bit;split <;> omega
      · split
        · have b := (bit_pair (Q:=Base P f) (S:=NextLow P f ∨ Extra f))
          have c := (bit_pair (Q:=NextLow P f) (S:=Extra f))
          apply Nat.le_trans (bitLe (fun w => w.2))
          unfold B;omega
        · unfold bit;split <;> omega
    rw [sumAdd,oneSum _ _ _ (by omega),oneSum _ _ _ (by omega)] at hh
    unfold A B at hh;unfold massAt;omega
  · rw [if_neg e]
    apply Nat.le_trans (m:=sumN (P.m+1) (fun _ => 0))
    · apply sumLe
      intro i _
      change bit _ ≤ 0
      unfold bit
      split
      next w => exact (e w.2.1).elim
      next => exact Nat.le_refl _
    · simp [sumConst]

end
end PrefixETV.Terminal.Slice

namespace PrefixETV.Terminal.Slice
open Nearby
noncomputable section
open Classical
variable {P : Space} {p q : Tag} {v w r i a b m : Nat} {f g : Row}

def cost (f : Row) (i : Nat) := bit (Contain (i+1) f)

theorem occ (u : Good 3 m f) :
    3 ≤ sumN (m+1) (cost f) + bit (f 3=m) := by
  have k := coord u
  let Z := if f 3=m then 0 else 1
  have z : bit (f 3=m)+Z=1 := by unfold bit Z;split <;> omega
  let n := if f 3=m then 0 else f 3+1
  have sn : n<m+1 := by unfold n;split <;> omega
  have h : sumN (m+1) (fun j => (if j=f 1-1 then 1 else 0)+
      (if j=f 2 then 1 else 0)+(if j=n then Z else 0)) ≤
      sumN (m+1) (cost f) := by
    apply sumLe;intro j _
    unfold cost bit Contain n Z
    repeat' first | split | omega
  rw [sumAdd,sumAdd,oneSum _ _ _ (by omega),oneSum _ _ _ (by omega),oneSum _ n _ sn] at h
  omega

theorem count_sum (h : P.k=2) : P.N*3 ≤ sumN (P.m+1)
    (fun i => (members P (i+1)).length) + P.ends.length := by
  have q : total P.listed (fun _ => 3) ≤ total P.listed
      (fun f => sumN (P.m+1) (cost f)+bit (f (P.k+1)=P.m)) := by
    apply totalLe;intro f u
    have := (P.listed_at u).1
    rw [h] at this ⊢
    exact occ this
  have len : P.listed.length=P.N := by simp [Space.listed]
  rw [totalConst,len,totalAdd,interchange,total_count] at q
  unfold members Space.ends
  conv => rhs;lhs;arg 2;ext i;rw [← total_count]
  exact q

theorem detail (r : Nat) :
    total P.listed (fun f => contributes P f r) =
      (takeIf (members P (r+1)) (Win P (r+1))).length := by
  simp [contributes,total_count,members,takeIf,List.filter_filter,Bool.and_comm]

theorem select (L : List Row) (i m : Nat) (w : Row → Nat) :
    total L (fun x => if x i=m then w x else 0) = total (takeIf L (fun x => x i=m)) w := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    by_cases a : x i=m
    · rw [total,if_pos a,ih];simp [takeIf,a,total]
    · rw [total,if_neg a,ih];simp [takeIf,a]

theorem bill_sum (h : P.k=2) : P.N*3 ≤
    (P.m+1)*(P.m*(P.m-1)/2) + total P.ends (massAt P) + P.ends.length := by
  have z : sumN (P.m+1) (fun i => (members P (i+1)).length) ≤
      sumN (P.m+1) (fun i => P.m*(P.m-1)/2+total P.listed (fun f => contributes P f i)) := by
    apply sumLe
    intro i hi
    rw [detail];exact count_win h (by omega) (by omega)
  have q : total P.listed (fun f => sumN (P.m+1) (contributes P f)) ≤
      total P.listed (bill P) := totalLe (fun _ u => fixed_win h u)
  unfold bill at q
  have ss := select P.listed (P.k+1) P.m (massAt P)
  rw [interchange] at q
  rw [ss] at q
  rw [sumAdd,sumConst] at z
  have b := count_sum h
  unfold Space.ends at *
  omega

end
end PrefixETV.Terminal.Slice

namespace PrefixETV.Terminal.Slice
open Nearby
noncomputable section
open Classical
variable {P : Space} {p q : Tag} {v w r i a b m : Nat} {f g : Row}

variable {c d e x y z u : Nat}

def Marked (P : Space) (u v a b : Nat) :=
  ∃ X, At P X a b P.m ∧
    ((a=1 ∧ u=0 ∧ v=0) ∨ (2≤a ∧ ∃ Y, At P Y 1 (a-1+u) (b-1+v) ∧ Long P Y X))

theorem Marked.longest (Y : Marked P u v a b) (pa : 2≤a) : Link P a b u v := by
  obtain ⟨X,hx,q⟩ := Y
  rcases q with ⟨z,_⟩|⟨_,y,hy,l⟩
  · omega
  exact ⟨y,X,hy,hx,l⟩

theorem ordered (h : P.k=2) (B : At P x a b c) (C : At P y d e w)
    (u : a≤d) (v : b≤e) (s : c≤w) :
    x ≤ y := by
  apply Nat.le_of_not_lt;intro bad
  have ⟨pi,ik⟩ := P.bounds bad B.1
  have j := P.step bad B.1
  have yh : P.hue y x=1 ∨ P.hue y x=2 ∨ P.hue y x=3 := by omega
  unfold At at B C
  rcases yh with yy|yy|yy <;> rw [yy] at j <;> omega

theorem group (h : P.k=2) (B : At P x a b c) (C : At P y d e w)
    (xy : x<y) :
    (a ≤ P.up x y ∧ P.up x y < d) ∨
    (b ≤ P.up x y ∧ P.up x y < e) ∨
    (c ≤ P.up x y ∧ P.up x y < w) := by
  have ⟨pi,ik⟩ := P.bounds xy C.1
  have j := P.step xy C.1
  have yy : P.hue x y=1 ∨ P.hue x y=2 ∨ P.hue x y=3 := by omega
  unfold At at B C
  rcases yy with k|k|k <;> rw [k] at j <;> omega

theorem across (h : P.k=2) (B : At P x a b c) (C : At P y d e w)
    (u : a≤d) (v : b≤e) (s : c≤w) (diff : a<d ∨ b<e ∨ c<w) :
    x < y ∧ ((a ≤ P.up x y ∧ P.up x y < d) ∨
    (b ≤ P.up x y ∧ P.up x y < e) ∨
    (c ≤ P.up x y ∧ P.up x y < w)) := by
  have l := ordered h B C u v s
  have lt : x < y := by
    have ne : x ≠ y := by intro t;subst y; unfold At at B C;omega
    omega
  exact ⟨lt,group h B C lt⟩

theorem no_cap (h : P.k=2) (L : Long P x w) (a : x<y) (b : y<z) (c : z<w)
    (i : w<P.N) (ab : P.up y z ≤ P.up x y) (bc : P.up z w ≤ P.up y z) : False := by
  obtain ⟨j,k,q⟩ := L
  have r := Walk.more (Walk.one (z:=flip P.z) a) b (P.cap_step a b (by omega) ab)
  have t := r.more c (P.cap_step b c i bc)
  apply P.apart (f:=y) (g:=z) q _ i
  rw [h]; exact t

theorem no_rect (h : P.k=2) (pu : u≤1) (pv : v≤1)
    (pa : 1≤a) (ab : a<b) (pc : 1≤c) (cd : c<d) (dm : d≤P.m)
    (bc : b+u≤c+1)
    (A : Marked P u v a c) (B : Marked P u v a d)
    (C : b+u≤c → Marked P u v b c) (D : Marked P u v b d) : False := by
  obtain ⟨Q,Y,qs,ye,ly⟩ := D.longest (by omega)
  obtain ⟨X,xe,lo⟩ := A
  have nz : 1<a ∨ d-1+v<P.m := by
    rcases lo with ok|ok <;> omega
  have ⟨qx,bridge⟩ := across h qs xe (by omega) (by omega) (by omega) (by omega)
  rcases bridge with hp|hp|hp
  · obtain ⟨R,F,rs,_,_⟩ := B.longest (by omega)
    rcases lo with ok|⟨_,V,vs,lv⟩
    · omega
    have ⟨vr,k⟩ := across h vs rs (by omega) (by omega) (by omega) (by omega)
    have ⟨rq,l⟩ := across h rs qs (by omega) (by omega) (by omega) (by omega)
    exact no_cap h lv vr rq qx xe.1 (by omega) (by omega)
  · obtain ⟨S,Z,ss,ze,lz⟩ := (C (by omega)).longest (by omega)
    have ⟨sq,k⟩ := across h ss qs (by omega) (by omega) (by omega) (by omega)
    have ⟨xz,l⟩ := across h xe ze (by omega) (by omega) (by omega) (by omega)
    exact no_cap h lz sq qx xz ze.1 (by omega) (by omega)
  · obtain ⟨F,fe,_⟩ := B
    have ⟨xf,k⟩ := across h xe fe (by omega) (by omega) (by omega) (by omega)
    have ⟨fy,l⟩ := across h fe ye (by omega) (by omega) (by omega) (by omega)
    exact no_cap h ly qx xf fy ye.1 (by omega) (by omega)

end
end PrefixETV.Terminal.Slice

namespace PrefixETV.Terminal.Slice
open Nearby
noncomputable section
open Classical
variable {P : Space} {p q : Tag} {v w r i a b m : Nat} {f g : Row}

variable {c d e x y z u s : Nat} {L : List Row}

theorem avoid_marks (h : P.k=2) (pu : u≤1) (pv : v≤1)
    (lim : m+s+u ≤ P.m)
    (ok : ∀ f∈L, Marked P u v (f 1+s) (f 2+s+u)) : Avoid 2 m L := by
  intro l r' fr full
  have rg := fr.1 1 (by decide) (by decide)
  have bg := fr.1 2 (by decide) (by decide)
  have b := fr.2 1 (by decide) (by decide)
  change r' 1 ≤ l 2+1 at b
  have use : ∀ i j, (i=l 1 ∨ i=r' 1) → (j=l 2 ∨ j=r' 2) → i≤j →
      Marked P u v (i+s) (j+s+u) := by
    intro i j ai aj ij
    let f : Row := fun k => if k=1 then i else j
    have valid : Good 2 m f := by
      constructor
      · intro k _ _;unfold f;split <;> omega
      · intro k e hk ke eb;unfold f;split <;> split <;> omega
    have sel : Select 2 l r' f := by
      intro k pk k2
      have eq : k=1 ∨ k=2 := by omega
      rcases eq with rfl|rfl <;> simp [f,ai,aj]
    obtain ⟨a,ha,sa⟩ := full f valid sel
    have k := ok a ha
    rw [sa 1 (by decide) (by decide),sa 2 (by decide) (by decide)] at k
    exact k
  have A := use _ _ (Or.inl rfl) (Or.inl rfl) (by omega)
  have B := use _ _ (Or.inl rfl) (Or.inr rfl) (by omega)
  have D := use _ _ (Or.inr rfl) (Or.inr rfl) (by omega)
  exact no_rect h pu pv (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    A B (fun l' => use _ _ (Or.inr rfl) (Or.inl rfl) (by omega)) D

def lower (s u : Nat) (f : Row) : Row :=
  fun i => if i=1 then f 1-s else f 2-s-u

theorem reduce (h : P.k=2) (ps : s≤1) (pu : u≤1) (pv : v≤1)
    (nd : L.Pairwise (Diff 2)) (cond : ∀ f ∈ L,
      s+1 ≤ f 1 ∧ f 1+u≤f 2 ∧ f 2≤P.m ∧ Marked P u v (f 1) (f 2)) :
    L.length ≤ F 2 (P.m-s-u) := by
  let X := L.map (lower s u)
  have m := P.size
  have mp : ∀ f ∈ X, Marked P u v (f 1+s) (f 2+s+u) := by
    intro f a
    obtain ⟨g,mg,rfl⟩ := List.mem_map.mp a
    obtain ⟨p,q,_,z⟩ := cond g mg
    simp [lower,show g 1-s+s=g 1 by omega,show g 2-s-u+s+u=g 2 by omega]
    exact z
  have fam : Family 2 (P.m-s-u) X := by
    refine ⟨?_,?_,avoid_marks h pu pv (by omega) mp⟩
    · intro f a
      obtain ⟨g,mg,rfl⟩ := List.mem_map.mp a
      have z := cond g mg
      constructor
      · intro j _ _;unfold lower;split <;> omega
      · intro j k pj jk _;unfold lower;split <;> split <;> omega
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ nd
      intro f g hf hg ne
      have := cond f hf
      have := cond g hg
      obtain ⟨i,pi,ik,q⟩ := ne
      refine ⟨i,pi,ik,?_⟩
      have c : i=1 ∨ i=2 := by omega
      rcases c with rfl|rfl <;> simp [lower] <;> omega
  simpa only [X,List.length_map] using family_bound (by decide) fam

end
end PrefixETV.Terminal.Slice

namespace PrefixETV.Terminal.Slice
open Nearby
noncomputable section
open Classical
variable {P : Space} {p q : Tag} {v w r i a b m : Nat} {f g : Row}

theorem ends_nd (h : P.k=2) : P.ends.Pairwise (Diff 2) := by
  have d := P.end_diff;rw [h] at d;exact d

theorem ends_tag (h : P.k=2) (u : f ∈ P.ends) :
    1≤f 1 ∧ f 1≤f 2 ∧ f 2≤P.m ∧ ∃ x, At P x (f 1) (f 2) P.m := by
  obtain ⟨hf,eq⟩ := member.mp u
  obtain ⟨g,x,v,s⟩ := P.listed_at hf
  rw [h] at g eq s
  have a := coord g
  refine ⟨a.1,a.2.1,by omega,x,v,s 1 (by decide) (by decide),s 2 (by decide) (by decide),?_⟩
  exact (s 3 (by decide) (by decide)).trans eq

theorem base_bound (h : P.k=2) : (takeIf P.ends (Base P)).length ≤ F 2 P.m := by
  apply reduce h (s:=0) (u:=0) (v:=0) (by decide) (by decide) (by decide) (pair (ends_nd h))
  intro f hf
  obtain ⟨v,w⟩ := member.mp hf
  obtain ⟨a,b,c,x,tx⟩ := ends_tag h v
  refine ⟨a,b,c,?_⟩
  by_cases e : f 1=1
  · exact ⟨x,tx,Or.inl ⟨e,rfl,rfl⟩⟩
  obtain ⟨X,Y,a',b',c'⟩ := Or.resolve_left w e
  exact ⟨Y,b',Or.inr ⟨by omega,X,a',c'⟩⟩

theorem lo_bound (h : P.k=2) : (takeIf P.ends (NextLow P)).length ≤ F 2 (P.m-2) := by
  rw [show P.m-2=P.m-1-1 by omega]
  apply reduce h (s:=1) (u:=1) (v:=0) (by decide) (by decide) (by decide) (pair (ends_nd h))
  intro f hf
  obtain ⟨v,w,z,X,Y,tx,ty,l⟩ := member.mp hf
  exact ⟨w,z,(ends_tag h v).2.2.1,Y,ty,Or.inr ⟨w,X,tx,l⟩⟩

theorem hi_bound (h : P.k=2) : (takeIf P.ends (NextHigh P)).length ≤ F 2 (P.m-1) := by
  apply reduce h (s:=1) (u:=0) (v:=1) (by decide) (by decide) (by decide) (pair (ends_nd h))
  intro f hf
  obtain ⟨v,w,X,Y,tx,ty,l⟩ := member.mp hf
  have q := ends_tag h v
  exact ⟨w,q.2.1,q.2.2.1,Y,ty,Or.inr ⟨w,X,tx,l⟩⟩

theorem ex_bound (h : P.k=2) : (takeIf P.ends Extra).length ≤ P.m-1 := by
  let A := takeIf P.ends Extra
  let g := fun (f : Row) (_ : Nat) => f 1-1
  have info : ∀ f ∈ A, 2≤f 1 ∧ f 1=f 2 ∧ f 1≤P.m := by
    intro f hf
    have x := ends_tag h (member.mp hf).1
    have y : Extra f := (member.mp hf).2
    unfold Extra at y;omega
  have q := count_grid 1 (P.m-1) (A.map g) (by
    intro f hf
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hf
    have k := info u hu
    refine ⟨fun i _ _ => ?_,fun _ _ _ _ _ => Nat.le_refl _⟩
    unfold g;omega) (by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (pair (p:=Extra) (ends_nd h))
    intro x y hx hy ne
    have := info x hx;have := info y hy
    obtain ⟨i,pi,ik,ni⟩ := ne
    refine ⟨1,by decide,by decide,?_⟩
    unfold g
    have v : i=1 ∨ i=2 := by omega
    rcases v with rfl|rfl <;> omega)
  have lim : ∀ n, box 1 n=n := by
    intro n;induction n with
    | zero => rw [box]
    | succ n ih => rw [box,box,ih,Nat.add_comm]
  rw [List.length_map,lim] at q;exact q

def allowance (m : Nat) := F 2 m + F 2 m + F 2 (m-2) + F 2 (m-1) + (m-1)

theorem all_bound (h : P.k=2) : total P.ends (massAt P) ≤ allowance P.m := by
  unfold massAt
  simp only [totalAdd,total_count,allowance]
  have := base_bound h; have := lo_bound h
  have := hi_bound h; have := ex_bound h
  omega

end
end PrefixETV.Terminal.Slice

namespace PrefixETV.Terminal.Slice
open Nearby
noncomputable section
open Classical
variable {P : Space} {p q : Tag} {v w r i a b m : Nat} {f g : Row}

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rw [choose]
  | succ n ih => rw [choose,choose,ih,Nat.add_comm]

theorem choose_two (n : Nat) : choose n 2 * 2 = n*(n-1) := by
  induction n with
  | zero => simp [choose]
  | succ n ih =>
    rw [choose,choose_one, Nat.add_mul,ih,Nat.add_sub_cancel,Nat.succ_mul]
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel,Nat.mul_succ (n+1) n];omega

theorem choose_three (n : Nat) : (n+1)*(n*(n-1)/2) = choose (n+1) 3 * 3 := by
  rw [← choose_two, Nat.mul_div_cancel _ (by decide : 0<2)]
  induction n with
  | zero => simp [choose]
  | succ n ih =>
    have k := choose_two n
    have t : (n+1+1)*n=choose n 2*2+3*n := by
      rw [k,Nat.succ_mul,Nat.succ_mul]
      cases n with
      | zero => simp
      | succ n => rw [Nat.add_sub_cancel,Nat.mul_succ (n+1) n];omega
    rw [show choose (n+1+1) 3 = choose (n+1) 2 + choose (n+1) 3 by rw [choose],
      show choose (n+1) 2 = choose n 1+choose n 2 by rw [choose],choose_one,
      Nat.mul_add,t,Nat.succ_mul (n+1) (choose n 2),ih]
    omega

theorem refined (h : P.k=2) :
    P.N*3 ≤ choose (P.m+1) 3*3 + allowance P.m + P.ends.length := by
  have a := bill_sum h
  rw [choose_three] at a
  have := all_bound h
  omega

theorem three_layer {N : Nat} {z : Sign} (sm : 3≤m)
    (up : Short z 0 N (m-1)) (dn : Short (flip z) 0 N 3)
    (apart : Separate z N (m-1) 3) :
    N*3 ≤ choose (m+1) 3*3 + choose (m+1) 2 + allowance m := by
  let R : Space := ⟨z,N,m,2,sm,by decide,dn,up,apart⟩
  have a := refined (P:=R) rfl
  have b := count_grid _ _ R.ends (fun _ h => (R.end_info h).1) R.end_diff
  change N*3 ≤ choose (m+1) 3*3 + allowance m + R.ends.length at a
  change R.ends.length ≤ box 2 m at b
  rw [box_val 2 m (by omega),show 2+m-1=m+1 by omega] at b
  omega

#print axioms refined
#print axioms three_layer

end
end PrefixETV.Terminal.Slice

namespace PrefixETV.Terminal.Slice
open Nearby
noncomputable section
open Classical
variable {P : Space} {p q : Tag} {v w r i a b m : Nat} {f g : Row}

variable {n s u A : Nat} {f' : Nat → Nat}

theorem take_le (A : Nat) (f : Nat → Nat) (n : Nat) : takeMin A f n ≤ A := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [takeMin];omega

theorem take_le_at (A : Nat) (f : Nat → Nat) (ps : 1≤s) (sn : s≤n) :
    takeMin A f n ≤ f s := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [takeMin]
    by_cases t : s=n+1
    · subst s;omega
    have := ih (by omega)
    omega

theorem descending (n : Nat) : 2*sumN n (fun c => n-c) = n*(n+1) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    have a : sumN n (fun c => n+1-c) = sumN n (fun c => n-c+1) :=
      Nat.le_antisymm (sumLe (by intros;omega)) (sumLe (by intros;omega))
    rw [sumN,a,sumAdd,sumConst,Nat.succ_mul n (n+1+1),Nat.mul_succ n (n+1),Nat.mul_add 2,Nat.mul_add 2,ih]
    omega

theorem slack_bound (hp : 1≤s) (sn : s≤n) :
    2*slack 1 n s ≤ n*(s*(s-1)) := by
  have bx : ∀ x, box 1 x=x := by
    intro x;induction x with
    | zero => rw [box]
    | succ j ih => rw [box,box,ih,Nat.add_comm]
  have cut : ∀ j, s-1≤j → sumN j (fun i => s-(i+1)) = sumN (s-1) (fun i => s-1-i) := by
    intro j;induction j with
    | zero => intro h;rw [show s-1=0 by omega,sumN,sumN]
    | succ j ih =>
      intro h
      by_cases e : s-1=j+1
      · rw [← e]
        exact Nat.le_antisymm (sumLe (by intros;omega)) (sumLe (by intros;omega))
      rw [sumN,ih (by omega),show s-(j+1)=0 by omega,Nat.add_zero]
  have times : ∀ j, sumN j (fun i => n*(s-(i+1))) = n*sumN j (fun i => s-(i+1)) := by
    intro j;induction j with
    | zero => simp [sumN]
    | succ j ih => simp only [sumN,ih,Nat.mul_add]
  have h : slack 1 n s ≤ sumN n (fun i => n*(s-(i+1))) := by
    apply sumLe
    intro i _;rw [bx];exact Nat.mul_le_mul_right _ (by omega)
  apply Nat.le_trans (Nat.mul_le_mul_left 2 h)
  rw [times,cut n (by omega), Nat.mul_left_comm 2 n,descending,
    show s-1+1=s by omega, Nat.mul_comm (s-1)]
  exact Nat.le_refl _

end
end PrefixETV.Terminal.Slice

namespace PrefixETV.Terminal.Slice
open Nearby
noncomputable section
open Classical
variable {P : Space} {p q : Tag} {v w r i a b m : Nat} {f g : Row}

variable {n s : Nat}

theorem budget_val (n : Nat) : 2*budget (F 1) n = n*(n+1) := by
  have a : (fun c => (n-c)*F 1 (c+1)) = (fun c => n-c) := by
    funext c; rw [F,Nat.min_eq_left (by omega),Nat.mul_one]
  rw [budget,a,descending]

theorem twice_box (n : Nat) : 2*box 2 n = n*(n+1) := by
  have t := choose_two (n+1)
  rw [Nat.add_sub_cancel] at t
  rw [box_val 2 n (by omega),show 2+n-1=n+1 by omega,Nat.mul_comm 2,t,Nat.mul_comm]

theorem small_budget (s : Nat) (ps : 1≤s) (sq : n≤s*s) :
    F 2 n ≤ n*s := by
  rw [F]
  by_cases sn : s≤n
  · apply Nat.le_trans (take_le_at _ _ ps sn)
    have aa := budget_val n
    have bb := slack_bound ps sn
    have q : n+1+s*(s-1) ≤ s*s+s*s := by
      have e : s*(s-1)+s=s*s := by
        calc
          _ = s*(s-1+1) := (Nat.mul_succ s (s-1)).symm
          _ = s*s := by rw [Nat.sub_add_cancel ps]
      omega
    have h := Nat.mul_le_mul_left n q
    rw [Nat.mul_add,Nat.mul_add n (s*s),← Nat.mul_assoc n s s] at h
    apply Nat.le_trans (Nat.div_le_div_right (show
        budget (F 1) n + slack 1 n s ≤ n*s*s by omega))
    rw [Nat.mul_div_cancel _ ps]
    exact Nat.le_refl _
  · apply Nat.le_trans (take_le _ _ _)
    have h := Nat.mul_le_mul_left n (by omega : n+1 ≤ s+s)
    rw [Nat.mul_add n s s] at h
    change box 2 n ≤ _
    have := twice_box n
    omega

theorem simple {N s : Nat} {z : Sign} (sm : 3≤m) (sq : m≤s*s)
    (up : Short z 0 N (m-1)) (dn : Short (flip z) 0 N 3)
    (apart : Separate z N (m-1) 3) :
    N*3 ≤ choose (m+1) 3*3 + choose (m+1) 2 + (4*(m*s)+(m-1)) := by
  have ps : 1≤s := by
    by_cases e : s=0
    · subst s;simp at sq;omega
    · omega
  have h := three_layer sm up dn apart
  have a := small_budget s ps sq
  have b := small_budget s ps (by omega : m-2 ≤ s*s)
  have c := small_budget s ps (by omega : m-1 ≤ s*s)
  have := Nat.mul_le_mul_right s (by omega : m-2 ≤ m)
  have := Nat.mul_le_mul_right s (by omega : m-1 ≤ m)
  unfold allowance at h;omega

#print axioms simple

end
end PrefixETV.Terminal.Slice

