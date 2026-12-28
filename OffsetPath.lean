import Shifted
/-!
# A prescribed terminal offset on the triangular panel

Lean 4.24.0. Compile LinearBound and Shifted first.
Both tag coordinates start at zero. The offset d is arbitrary.
Panel.offset uses cost d = (d+1)*(d+2)/2. The exceptional size m = cost d
is included in Panel.offset_sharp and the sharpness theorem
Panel.Sharp.exact_price, using credit m d.
-/

/- Multiplicity on a strip of the first row -/
namespace Nearby
noncomputable section
open Classical
variable {m : Nat}

def Fog (x : Site m) : Prop := x.2.val=0 ∧ x.1.val+2≤m
def LeftOf (x : Site m) : Site m := (lt x.1,x.2)
def Clear (x : Site m) := ¬Fog (tau x) ∧ ¬Fog (LeftOf (tau x))

theorem clearT (r : Fin m) : ¬Fog (top m,r) := by unfold Fog;rw [topv];omega
theorem clearT1 (r : Fin m) : ¬Fog (lt (top m),r) := by unfold Fog;rw [ltv,topv];split <;> omega
structure Flex (m : Nat) where
  R : Weight m
  L : Weight m
  U : Weight m
  V : Weight m
  A : Weight m
  B : Weight m
  rLo : ∀ x, 0≤R x
  launchAU : ∀ x, U x+A x≤1
  endA : ∀ r, A (top m,r)≠0 → r.val+1<m
  lClear : ∀ x, L x≠0 → Clear x
  aClear : ∀ x, A x≠0 → Clear x
  bClear : ∀ x, B x≠0 → Clear x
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
  cap : ∀ p r, ¬Fog (p,r) → R (rt p,r) + L (p,r) + U (p,r) + V (rt p,lt r) + A (p,r) + B (p,r) ≤ 1

namespace Flex
variable (z : Flex m)
def H : Weight m := fun u => z.R u-z.L u-z.B u-z.A u
def H' : Weight m := fun u => z.R u-z.L u-z.B u-under z.A u
def W : Weight m := fun u => z.U u-z.V u-rise z.B u+next z.A u
def W' : Weight m := fun u => z.U u-z.V u-rise z.B u+z.A u
def back := tot z.L + tot z.A + tot z.B
def north := tot z.U-tot z.V-tot z.B+tot z.A

theorem enter (p : Col m) (r : Fin m) (c : ¬Fog (p,r)) :
    z.R (p,r)+z.L (rt p,r)+z.U (rt p,lt r)+z.V (p,r)+
    z.A (rt (rt p),lt r)+z.B (p,rt r) ≤ 1 :=
  by rw [z.flow];exact z.cap p r c

theorem rBit (x : Site m) (no : ¬Fog x) : Bit (z.R x) := by
  obtain ⟨p,r⟩ := x
  refine ⟨z.rLo _,?_⟩
  have a := z.enter p r no
  have := (z.lBit (rt p,r)).1
  have := (z.uBit (rt p,lt r)).1
  have := (z.vBit (p,r)).1
  have := (z.aBit (rt (rt p),lt r)).1
  have := (z.bBit (p,rt r)).1
  omega

theorem baseR (r : Fin m) : Bit (z.R (0,r)) := by
  refine ⟨z.rLo _,?_⟩
  have a := z.cap (top m) r (clearT _)
  rw [rtop] at a
  have := (z.lBit (top m,r)).1
  have := (z.uBit (top m,r)).1
  have := (z.vBit (0,lt r)).1
  have := (z.aBit (top m,r)).1
  have := (z.bBit (top m,r)).1
  omega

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

end Flex
end
end Nearby

namespace Nearby
noncomputable section
open Classical
variable {m : Nat}
namespace Flex
variable (z : Flex m)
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
end Flex
end
end Nearby

namespace Nearby
noncomputable section
open Classical
variable {m : Nat}
namespace Flex
variable (z : Flex m)

theorem incoming (p : Col m) (r : Fin m) (c : ¬Fog (p,r)) :
    z.R (p,r)+z.L (rt p,r)+z.U (rt p,lt r)+z.A (rt (rt p),lt r)≤1 := by
  have h := z.enter p r c
  have i := (z.vBit (p,r)).1
  have j := (z.bBit (p,rt r)).1;omega

theorem outgoing (p : Col m) (r : Fin m) (c : ¬Fog (p,r)) :
    z.R (rt p,r)+z.L (p,r)+z.U (p,r)+z.A (p,r)≤1 := by
  have h := z.cap p r c
  have i := (z.vBit (rt p,lt r)).1
  have j := (z.bBit (p,r)).1;omega

theorem nonL (x : Site m) : 0≤z.saveL x := by
  apply Int.mul_nonneg (by decide : (0:Int)≤2)
  by_cases e : z.L x=0
  · rw [e,Int.zero_mul];omega
  apply Int.mul_nonneg (z.lBit _).1
  have := (z.rBit (tau x) (z.lClear _ e).1).2;omega

theorem nonB (x : Site m) : 0≤z.saveB x := by
  apply Int.mul_nonneg (by decide : (0:Int)≤2)
  by_cases e : z.B x=0
  · rw [e,Int.zero_mul];omega
  have no := (z.bClear _ e).2
  apply Int.mul_nonneg (z.bBit _).1
  rcases x with ⟨p,r⟩
  simp only [tau,hl]
  have h := z.cap (lt p.rev) (hop r p.val) no
  rw [rl] at h
  have a := (z.lBit (lt p.rev,hop r p.val)).1
  have b := (z.uBit (lt p.rev,hop r p.val)).1
  have c := (z.aBit (lt p.rev,hop r p.val)).1
  have d := (z.bBit (lt p.rev,hop r p.val)).1
  omega

theorem non1 (x : Site m) : 0≤z.save1 x := by
  by_cases e : z.A x=0
  · unfold save1;rw [e];simp
  have no := (z.aClear _ e).1
  apply Int.mul_nonneg (z.aBit _).1
  rcases x with ⟨p,r⟩
  by_cases h : p=0
  · subst p
    simp only [lzero,tau_top,tau_zero,(z.noUp _).1]
    have := (z.rBit (top m,r) (clearT _)).2;omega
  · rw [tau_ltCol p r h]
    have i := z.incoming p.rev (hop r p.val) no
    have l := (z.lBit (rt p.rev,hop r p.val)).1
    have u := (z.aBit (rt (rt p.rev),lt (hop r p.val))).1
    simp only [tau];omega

theorem non2 (x : Site m) : 0≤z.save2 x := by
  by_cases e : z.A x=0
  · unfold save2;rw [e];simp
  have no := (z.aClear _ e).1
  apply Int.mul_nonneg (z.aBit _).1
  rcases x with ⟨p,r⟩
  by_cases h : p=0
  · subst p
    simp only [lzero,tau_top,tau_zero,(z.noUp _).2]
    have := (z.baseR (rt r)).2;omega
  · rw [tau_ltCol p (rt r) h]
    have i := z.outgoing p.rev (hop r p.val) no
    have l := (z.lBit (p.rev,hop r p.val)).1
    have u := (z.aBit (p.rev,hop r p.val)).1
    simp only [tau,hr,lr];omega

end Flex
end
end Nearby
namespace Nearby
noncomputable section
open Classical
variable {m : Nat}
namespace Flex
variable (z : Flex m)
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
  have a := z.cap (top m) r (clearT _)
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
  rw [spare _ _ (z.lBit _) (z.rBit _ (clearT r)) (by unfold b l at hb;omega)];rfl

theorem left_rebate (r : Fin m) :
    z.saveL (top m,r)+z.saveB (top m,r)=2*(z.o r+z.e r) := by
  have h := z.topCap r
  have a : 0≤z.f r := (z.aBit _).1
  have g : 0≤z.o r := (z.lBit _).1
  have k : 0≤z.e r := (z.bBit _).1
  have i := (z.vBit (0,lt r)).1
  have j := z.rLo (0,r)
  unfold s at h
  unfold saveL saveB
  simp only [tau_top]
  rw [show 1-z.R (0,r)-z.V (0,lt r)=1-z.s r by unfold s;omega]
  rw [spare _ _ (z.lBit _) (z.baseR r) (by unfold o at h;omega),
      spare _ _ (z.bBit _) (show Bit (z.s r) by unfold s Bit;omega)
        (by unfold e at h;unfold s;omega)]
  unfold o e;omega

theorem tip1 (pos : 0<m) (r : Fin m) : z.f r*z.u r≤z.save1 (top m,r) := by
  have h := z.topCap r
  have g : 0≤z.o r := (z.lBit _).1
  have k : 0≤z.e r := (z.bBit _).1
  have i := (z.vBit (0,lt r)).1
  have j := z.rLo (0,r)
  have y := z.launchAU (rt 0,lt r)
  have x := z.rLo (rt (rt 0),lt r)
  have x' := (z.lBit (rt 0,lt r)).1
  unfold s at h
  simp only [save1,tau_top,beforeEnd pos]
  by_cases w : z.f r=0
  · unfold f at w;rw [w,show z.f r=0 from w];simp
  have := (z.aBit (top m,r)).1
  unfold f at w h ⊢;unfold u
  apply Int.mul_le_mul_of_nonneg_left _ this;omega

theorem tip2 (pos : 0<m) (r : Fin m) : z.f r*(z.l r+z.d r)≤z.save2 (top m,r) := by
  by_cases e : z.f r=0
  · rw [e,Int.zero_mul];exact z.non2 _
  have t := (z.aClear (top m,r) e).1
  rw [tau_top] at t
  have h := z.outgoing 0 r t
  have i := (z.uBit (0,r)).1
  simp only [save2,tau_top,beforeEnd pos,lr,(z.noUp _).1]
  apply Int.mul_le_mul_of_nonneg_left _ (z.aBit _).1
  unfold l d;omega

theorem prev1 (pos : 0<m) (r : Fin m) :
    z.u r*z.d (lt r)≤z.save1 (rt 0,lt r) := by
  have h := z.incoming (lt (top m)) r (clearT1 _)
  rw [rl,rtop] at h
  have o := (z.lBit (top m,r)).1
  have v := (z.uBit (top m,lt r)).1
  unfold save1
  simp only [rowOne pos,lr,tau_zero,(z.noUp _).2]
  apply Int.mul_le_mul_of_nonneg_left _ (z.aBit _).1
  unfold d;omega

theorem prev2 (pos : 0<m) (r : Fin m) : z.u r*z.f r≤z.save2 (rt 0,lt r) := by
  by_cases e : z.f r=0
  · rw [e,Int.mul_zero];exact z.non2 _
  have hn := z.endA r e
  have h := z.incoming (lt (lt (top m))) (rt r) (by unfold Fog;rw [rtv];split <;> omega)
  rw [rl,rl,lr] at h
  have a := z.rLo (lt (lt (top m)),rt r)
  have i := (z.lBit (lt (top m),rt r)).1
  have y := z.smCap r
  have l0 : 0≤z.l r := (z.lBit _).1
  have b0 : 0≤z.b r := (z.rLo _)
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
end Flex
end
end Nearby
namespace Nearby
noncomputable section
open Classical
variable {m : Nat}
namespace Flex
variable (z : Flex m)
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
    (z.rLo _) (z.lBit _).1 (z.aBit _).1 (z.aBit _).1 (z.aBit _)
    (z.rLo _) k (z.lBit _).1 (z.bBit _).1 (z.aBit _).1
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
end Flex

end
end Nearby

/- Real steps and inserted horizontal segments -/
namespace Nearby.Bias
noncomputable section
open Classical Kind
variable {m d : Nat} {g : Gates m} {x y z w : Site m}
variable {l k a b : List (Leg m)} {p q : Col m} {r s : Fin m} {e : Leg m}

def blank (e : Leg m) : Prop := e.1=R ∧ Fog (src e)

def sound (g : Gates m) (e : Leg m) := Allowed g e ∧
    ((e.1=L ∨ e.1=A ∨ e.1=B) → Clear e.2) ∧ (e.1=B → 0<e.2.2.val) ∧ (e.1=A → e.2.2.val+1<m)

def lastUp (e : Leg m) := e.1=U ∧ e.2.2.val+1=m

def lead (e : Leg m) := e.1=R ∧ e.2.1=0 ∧ e.2.2.val=0
def fee (d : Nat) (e : Leg m) : Int :=
  d*(if lastUp e then 1 else 0)+((d-1:Nat):Int)*(if lead e then 1 else 0)
theorem fee_pos (d : Nat) (e : Leg m) : 0≤fee d e := by
  unfold fee;split <;> split <;> simp <;> omega

structure Jump (g : Gates m) (d : Nat) (e : Leg m) (y : Site m) (a : List (Leg m)) : Prop where
  legal : sound g e
  path : Trail blank (dst e) y a
  pay : (a.length:Int)≤fee d e
  score : move e+acc a move=pot y-pot (src e)

inductive Road (g : Gates m) (d : Nat) : Site m → Site m →
    List (Leg m) → List (Leg m) → Prop
| nil (x) : Road g d x x [] []
| step (e : Leg m) {y z l a b} (h : Jump g d e y a) (rest : Road g d y z l b) :
    Road g d (src e) z (e::l) (a++b)

theorem Road.append (t : Road g d x y l a) (u : Road g d y z k b) :
    Road g d x z (l++k) (a++b) := by
  induction t with
  | nil => exact u
  | step e f _ ih =>
    rw [List.cons_append,List.append_assoc];exact .step e f (ih u)

theorem Road.suffix (t : Road g d x y l a) (nd : Fresh l y)
    (h : z ∈ l.map src ++ [y]) : ∃ k b, Road g d z y k b ∧ Fresh k y := by
  induction t with
  | nil => simp at h;subst z;exact ⟨[],[],.nil _,by simp [Fresh]⟩
  | step e he tl ih =>
    simp only [List.map_cons,List.cons_append,List.mem_cons] at h
    rcases h with rfl|h
    · exact ⟨_,_,.step _ he tl,nd⟩
    · unfold Fresh at nd
      simp only [List.map_cons,List.cons_append,List.nodup_cons] at nd
      exact ih nd.2 h

theorem Road.shorten (t : Road g d x y l a) : ∃ k b, Road g d x y k b ∧ Fresh k y := by
  induction t with
  | nil => exact ⟨[],[],.nil _,by simp [Fresh]⟩
  | @step e _ z _ _ _ he _ ih =>
    obtain ⟨k,b,v,nd⟩ := ih
    by_cases q : src e ∈ k.map src ++ [z]
    · exact v.suffix nd q
    · refine ⟨_,_,.step _ he v,?_⟩
      simp only [Fresh,List.map_cons,List.cons_append,List.nodup_cons]
      exact ⟨q,nd⟩

theorem Road.properties (t : Road g d x y l a) :
    (∀ e∈l,sound g e) ∧ (∀ e∈a,blank e) ∧
    (a.length:Int)≤acc l (fee d) ∧
    acc l move+acc a move=pot y-pot x := by
  induction t with
  | nil => simp [acc]
  | @step e y z l a b h _ ih =>
    refine ⟨?_,?_,?_,?_⟩
    · intro i u
      rcases List.mem_cons.mp u with rfl|f
      · exact h.legal
      exact ih.1 _ f
    · intro i u
      rcases List.mem_append.mp u with f|f
      · exact h.path.all _ f
      exact ih.2.1 _ f
    · rw [List.length_append,Int.natCast_add,acc]
      exact Int.add_le_add h.pay ih.2.2.1
    rw [acc,acc_more];have := h.score;omega

theorem Road.balance (t : Road g d x y l a) (w : Site m) :
    hits ((l++a).map dst) w-hits ((l++a).map src) w =
      (if y=w then 1 else 0)-(if x=w then 1 else 0) := by
  induction t with
  | nil => simp [hits,acc]
  | @step e _ _ _ _ _ h _ ih =>
    have f := Nearby.balance h.path w
    simp only [hits,List.map_append,List.cons_append,List.map_cons,acc_more,acc] at ih f ⊢
    omega

def Way (g : Gates m) (d : Nat) (x y : Site m) := ∃ l a, Road g d x y l a

theorem Way.chain (t : Way g d x y) (u : Way g d y z) : Way g d x z := by
  obtain ⟨_,_,h⟩ := t
  obtain ⟨_,_,f⟩ := u
  exact ⟨_,_,h.append f⟩

end
end Nearby.Bias

/- A closed route -/
namespace Nearby.Bias
noncomputable section
open Classical Kind
variable {m d : Nat} {g : Gates m} {x y z w : Site m}
variable {l k a b : List (Leg m)} {p q : Col m} {r s : Fin m} {e : Leg m}

structure Circle (g : Gates m) (d : Nat) where
  real : List (Leg m)
  fake : List (Leg m)
  distinct : (real.map src).Nodup
  legal : ∀ e∈real,sound g e
  extras : ∀ e∈fake,blank e
  pay : (fake.length:Int)≤acc real (fee d)
  score : acc (real++fake) move=(m:Int)*(m+1)
  flow : ∀ w, hits ((real++fake).map dst) w=hits ((real++fake).map src) w

theorem make_circle (e : Leg m) (h : sound g e)
    {t : List (Leg m)} {q : Site m}
    (trail : Trail blank (dst e) q t) (fee' : (t.length:Int)≤fee d e)
    (bonus : move e+acc t move=pot q-pot (src e)+(m:Int)*(m+1))
    (w : Way g d q (src e)) : Nonempty (Circle g d) := by
  obtain ⟨_,_,v⟩ := w
  obtain ⟨l,a,u,nd⟩ := v.shorten
  obtain ⟨a1,a2,a3,a4⟩ := u.properties
  refine ⟨⟨l++[e],a++t,?_,?_,?_,?_,?_,?_⟩⟩
  · simpa [Fresh] using nd
  · intro v k
    rcases List.mem_append.mp k with j|j
    · exact a1 v j
    exact (List.mem_singleton.mp j).symm ▸ h
  · intro v k
    rcases List.mem_append.mp k with j|j
    · exact a2 v j
    exact trail.all v j
  · rw [List.length_append,Int.natCast_add,acc_more,acc,acc];omega
  · rw [acc_more,acc_more,acc_more,acc,acc];omega
  intro v
  have := u.balance v
  have k := Nearby.balance trail v
  simp only [hits,List.map_append,List.map_cons,List.map_nil,acc_more,acc] at this k ⊢;omega

namespace Circle
variable (c : Circle g d)
def all (c : Circle g d) := c.real++c.fake

theorem bit (k : Kind) (s : Site m) : Bit (amount c.real k s) :=
  bit_hits (ndmap c.distinct) _

theorem lawful (k : Kind) (s : Site m) (nz : amount c.real k s≠0) :
    sound g (k,s) :=
  c.legal _ (Classical.byContradiction fun n=>nz (misses c.real _ n))

theorem fakeR (k : Kind) (s : Site m) (nz : amount c.fake k s≠0) : blank (k,s) :=
  c.extras _ (Classical.byContradiction fun n=>nz (misses c.fake _ n))

theorem added (k : Kind) (s : Site m) :
    amount c.all k s=amount c.real k s+amount c.fake k s := acc_more _ _ _

theorem genuine (k : Kind) (s : Site m) (n : k≠R) : amount c.all k s=amount c.real k s := by
  have e : amount c.fake k s=0 := Classical.byContradiction fun u=>n (c.fakeR k s u).1
  rw [c.added,e,Int.add_zero]

theorem genuineBit {k : Kind} (n : k≠R) (s : Site m) : Bit (amount c.all k s) := by
  rw [c.genuine k s n];exact c.bit _ _

theorem genuineLaw {k : Kind} (n : k≠R) (s : Site m) (h : amount c.all k s≠0) :
    sound g (k,s) := c.lawful k s (by rwa [←c.genuine k s n])

theorem starts (s : Site m) (n : ¬Fog s) : hits (c.all.map src) s≤1 := by
  have f : s∉c.fake.map src := by
    intro u;obtain ⟨e,h,rfl⟩ := List.mem_map.mp u
    exact n (c.extras _ h).2
  rw [all,List.map_append,hits,acc_more]
  change hits _ _+hits _ _≤1
  rw [misses _ _ f,Int.add_zero]
  exact (bit_hits c.distinct _).2

theorem pos (s : Site m) : 0≤amount c.fake R s := by
  unfold amount hits
  induction c.fake with
  | nil => exact Int.le_refl 0
  | cons e a ih => rw [acc];split <;> omega

def chart : Flex m where
  R := amount c.all R
  L := amount c.all L
  U := amount c.all U
  V := amount c.all V
  A := amount c.all A
  B := amount c.all B
  rLo := fun s=>by rw [c.added];exact Int.add_nonneg (c.bit _ _).1 (c.pos _)
  launchAU := by
    rintro ⟨p,r⟩
    rw [c.genuine U _ (by decide),c.genuine A _ (by decide)]
    have a := (bit_hits c.distinct (p,r)).2
    rw [←launch] at a
    have := (c.bit R (rt p,r)).1
    have := (c.bit L (p,r)).1
    have := (c.bit V (rt p,lt r)).1
    have := (c.bit B (p,r)).1
    omega
  endA := fun _ h=>(c.genuineLaw (by decide : A≠R) _ h).2.2.2 rfl
  lClear := fun s h=>(c.genuineLaw (by decide : L≠R) _ h).2.1 (Or.inl rfl)
  aClear := fun s h=>(c.genuineLaw (by decide : A≠R) _ h).2.1 (Or.inr (Or.inl rfl))
  bClear := fun s h=>(c.genuineLaw (by decide : B≠R) _ h).2.1 (Or.inr (Or.inr rfl))
  lBit := c.genuineBit (by decide)
  uBit := c.genuineBit (by decide)
  vBit := c.genuineBit (by decide)
  aBit := c.genuineBit (by decide)
  bBit := c.genuineBit (by decide)
  vertU := by
    intro x
    by_cases a : amount c.all U x=0
    · rw [a,Int.zero_mul]
    have h : amount c.all U (tau x)=0 :=
      Classical.byContradiction fun n => g.exU x
        (c.genuineLaw (by decide : U≠R) x a).1 (c.genuineLaw (by decide : U≠R) _ n).1
    rw [h,Int.mul_zero]
  vertV := by
    intro x
    by_cases a : amount c.all V x=0
    · rw [a,Int.zero_mul]
    have h : amount c.all V (tau x)=0 :=
      Classical.byContradiction fun n => g.exV x
        (c.genuineLaw (by decide : V≠R) x a).1 (c.genuineLaw (by decide : V≠R) _ n).1
    rw [h,Int.mul_zero]
  noUp := by
    intro r
    exact ⟨Classical.byContradiction fun h=>g.up0 _ (c.genuineLaw (by decide : U≠R) _ h).1,
      Classical.byContradiction fun h=>g.upM _ (c.genuineLaw (by decide : U≠R) _ h).1⟩
  flow := by
    intro p r;rw [arrive,launch];exact c.flow _
  cap := by
    intro p r n;rw [launch];exact c.starts _ n

end Circle

end
end Nearby.Bias

/- Vertical flux at the boundary -/
namespace Nearby.Bias
noncomputable section
open Classical Kind
variable {m d : Nat} {g : Gates m} {x y z w : Site m}
variable {l k a b : List (Leg m)} {p q : Col m} {r s : Fin m} {e : Leg m}
theorem north_eval {h v : Weight m} (c : Closed h v) (r : Fin m) :
    tot v=m*tot (fun p=>v (p,r)) := by
  let f := fun r => tot (fun p => v (p,r))
  have step : ∀ t, f (rt t)=f t := by
    intro t
    have e := teq (fun p => c p (rt t))
    simp only [flux,lr,tsub] at e
    rw [rsum (fun p => h (p,rt t)),rsum (fun p => v (p,t))] at e
    exact (show ∀ a b c : Int, a-b=a-c → b=c by intros;omega) _ _ _ e
  rw [grid v,tswap (fun p r => v (p,r)),←const_sum m (f r)]
  apply teq;intro i
  exact rconst step i r

def OneDown (g : Gates m) (strict : Bool) : Prop :=
  ∀ (p : Col m) (s : Fin m), s.val+1=m → g.dn (p,s) → p=0 ∧ strict=false

def avail (d : Nat) (strict : Bool) : Nat := if strict then d-1 else d

theorem sumR (l : List (Leg m)) (u : r.val=0) :
    acc l (fun e=>if lead e then 1 else 0)=amount l R (0,r) := by
  unfold amount hits;apply aeq
  rintro ⟨k,q,s⟩
  have eq : s.val=0 ↔ s=r := by constructor <;> intro <;> (first | omega | exact Fin.ext (by omega))
  simp [lead,eq]

theorem sumU (l : List (Leg m)) (u : r.val+1=m) :
    acc l (fun e=>if lastUp e then 1 else 0) = tot (fun p=>amount l U (p,r)) := by
  unfold amount hits tot
  rw [acc_comm]
  apply aeq
  rintro ⟨k,q,s⟩
  have h : s.val+1=m ↔ s=r := by constructor <;> intro h <;> (first | omega | exact Fin.ext (by omega))
  simp only [lastUp,h]
  by_cases a : k=U ∧ s=r
  · obtain ⟨rfl,rfl⟩ := a
    rw [if_pos (And.intro rfl rfl)]
    apply Eq.trans (single q 1).symm
    apply aeq;intro p;simp [eq_comm]
  rw [if_neg a]
  apply Eq.trans (tzero (X:=Col m)).symm
  apply aeq;intro p
  rw [if_neg];intro e;cases e;exact a ⟨rfl,rfl⟩

namespace Circle
variable (c : Circle g d)
def wind (r : Fin m) := tot (fun p=>c.chart.W (p,r))

theorem jump_count {f : Bool} (dn : OneDown g f) (u : r.val+1=m) :
    acc c.real (fun e=>if lastUp e then 1 else 0) ≤ c.wind r+c.chart.V (0,r) := by
  rw [sumU _ u]
  have e : ∀ p, amount c.real U (p,r)≤c.chart.W (p,r)+(if p=0 then c.chart.V (0,r) else 0) := by
    intro p
    have a := (c.chart.aBit (rt p,r)).1
    have b : c.chart.B (p,rt r)=0 := by
      apply Classical.byContradiction;intro h
      have q := (c.genuineLaw (by decide : B≠R) _ h).2.2.1 rfl
      rw [show ((B,(p,rt r)) : Leg m).2.2.val=0 by dsimp;rw [rtv,if_pos u]] at q
      omega
    have t : c.chart.V (p,r)≤if p=0 then c.chart.V (0,r) else 0 := by
      by_cases f : p=0
      · rw [if_pos f,f];omega
      rw [if_neg f]
      have q : c.chart.V (p,r)=0 := Classical.byContradiction fun h=>
        f (dn p r u (c.genuineLaw (by decide : V≠R) _ h).1).1
      omega
    have t0 : c.chart.U (p,r)=amount c.real U (p,r) := c.genuine _ _ (by decide)
    change _≤c.chart.U (p,r)-c.chart.V (p,r)-c.chart.B (p,rt r)+c.chart.A (rt p,r)+_
    omega
  have h := tle e
  rwa [tadd,single] at h

theorem budget {f : Bool} (dn : OneDown g f) (u : r.val+1=m) :
    (c.fake.length:Int)≤d*c.wind r+avail d f := by
  have h := c.pay
  have y : (rt r).val=0 := by rw [rtv,if_pos u]
  unfold fee at h
  rw [acc_sum,acc_mul,acc_mul,sumR _ y] at h
  have a := c.jump_count dn u
  have b := c.chart.topCap (rt r)
  have := (c.chart.lBit (top m,rt r)).1
  have := (c.chart.bBit (top m,rt r)).1
  have := (c.chart.aBit (top m,rt r)).1
  simp only [Flex.s,Flex.o,Flex.e,Flex.f,lr] at b
  have eq : c.chart.R (0,rt r)=amount c.real R (0,rt r)+amount c.fake R (0,rt r) := c.added _ _
  have := c.pos (0,rt r)
  have v := c.chart.vBit (0,r)
  have g : c.chart.V (0,r)=0 ∨ c.chart.V (0,r)=1 := by unfold Bit at v;omega
  rcases g with j|j
  · have l := Int.mul_le_mul_of_nonneg_left (show acc c.real (fun e=>if lastUp e then 1 else 0)≤c.wind r by omega) (Int.natCast_nonneg d)
    have b0 : amount c.real R (0,rt r)≤1 := by omega
    have b1 := Int.mul_le_mul_of_nonneg_left b0 (Int.natCast_nonneg (d-1))
    rw [Int.mul_one] at b1
    unfold avail;split <;> omega
  · have b0 : c.chart.V (0,r)≠0 := by omega
    have e := (dn 0 r u (c.genuineLaw (by decide : V≠R) _ b0).1).2
    have : amount c.real R (0,rt r)=0 := by have := (c.bit R (0,rt r)).1;omega
    rw [this,Int.mul_zero] at h
    have k := Int.mul_le_mul_of_nonneg_left a (Int.natCast_nonneg d)
    rw [j,Int.mul_add,Int.mul_one] at k
    rw [e,avail];simp;omega

theorem unit : (m:Int)*(tot c.chart.R-c.chart.back)+c.chart.north=(m:Int)*(m+1) :=
  (score_eq c.all).trans c.score

theorem route_area (hm : 2≤m) (r : Fin m) :
    2*(m:Int)+c.wind r*(c.wind r-1) ≤ 2*tot c.chart.R-bracket c.chart.R c.chart.R := by
  have hw : c.chart.north=m*c.wind r := c.chart.wSum.symm.trans (north_eval c.chart.closed r)
  have a := c.unit
  rw [hw,←Int.mul_add] at a
  have j := Int.eq_of_mul_eq_mul_left (show (m:Int)≠0 by omega) a
  apply c.chart.charge_bound hm (n:=1-c.wind r) _ hw (by omega)
  rw [hw,Int.mul_sub,Int.add_mul (m:Int) 1 (c.wind r),Int.one_mul,Int.mul_one];omega

end Circle

end
end Nearby.Bias

/- Counting missing cells -/
namespace Nearby.Bias
noncomputable section
open Classical Kind
variable {m d : Nat} {g : Gates m} {x y z w : Site m}
variable {l k a b : List (Leg m)} {p q : Col m} {r s : Fin m} {e : Leg m}

theorem optimize (d : Nat) (w : Int) :
    2*d*w-w*(w-1)≤(d:Int)*(d+1) := by
  let v := w-d
  have h : 0≤v*(v-1) := by
    by_cases e : 0<v
    · exact Int.mul_nonneg (by omega) (by omega)
    · have q := Int.mul_nonneg (show 0≤-v by omega) (show 0≤-(v-1) by omega)
      rwa [Int.neg_mul,Int.mul_neg,Int.neg_neg] at q
  have a : 2*d*w-w*(w-1) + v*(v-1)=(d:Int)*(d+1) := by
    unfold v;grind
  omega

namespace Circle
variable (c : Circle g d)

theorem support (x : Site m) (nz : amount c.real R x≠0) : g.hole x := (c.lawful R _ nz).1
theorem shut_le (x : Site m) :
    amount c.real R x+amount c.real R (tau x)-amount c.real R x*amount c.real R (tau x) ≤ shut g x := by
  have h := c.bit R x
  have k := c.bit R (tau x)
  unfold Bit at h k
  unfold shut;split
  next =>
    by_cases hh : amount c.real R x=0
    · rw [hh,Int.zero_mul];omega
    · rw [show amount c.real R x=1 by omega,Int.one_mul];omega
  next n =>
    have a : amount c.real R x=0 := Classical.byContradiction fun e => n (c.support x e)
    have b : amount c.real R (tau x)=0 := by
      apply Classical.byContradiction;intro e
      have := g.mirror (tau x) (c.support _ e)
      rw [tt] at this;contradiction
    simp [a,b]
theorem extra_bound :
    2*tot c.chart.R-bracket c.chart.R c.chart.R≤tot (shut g)+2*c.fake.length := by
  have s := tle (c.shut_le)
  rw [tsub,tadd,shift tt tt (amount c.real R)] at s
  have le (x : Site m) : amount c.real R x≤c.chart.R x := by
    change _≤amount c.all R x
    rw [c.added];have := c.pos x;omega
  have u : bracket (amount c.real R) (amount c.real R)≤bracket c.chart.R c.chart.R := by
    apply tle;intro x
    exact Int.mul_le_mul (le _) (le _) (c.bit _ _).1 (c.chart.rLo _)
  have e : tot c.chart.R=tot (amount c.real R)+tot (amount c.fake R) := by
    rw [←tadd];exact teq (c.added R)
  have b : tot (amount c.fake R)≤(c.fake.length:Int) := by
    rw [sum_amount]
    have a : acc c.fake (fun _=>1)=(c.fake.length:Int) := by rw [acc_c,Int.mul_one]
    apply Int.le_trans _ (Int.le_of_eq a)
    apply acc_le;intro i;split <;> decide
  unfold bracket at u ⊢;omega

include c in
theorem area (hm : 2≤m) {f : Bool} (dn : OneDown g f) :
    2*(m:Int) ≤ tot (shut g)+(d:Int)*(d+1)+2*(avail d f:Int) := by
  let r : Fin m := ⟨m-1,by omega⟩
  have pay := c.budget dn (show r.val+1=m by unfold r;dsimp;omega)
  have x := c.route_area hm r
  have e := c.extra_bound
  have u := optimize d (c.wind r)
  rw [Int.mul_assoc] at u
  omega

end Circle

theorem no_ring (hm : 2≤m) {f : Bool} (dn : OneDown g f)
    (hh : tot (shut g)+(d:Int)*(d+1)+2*(avail d f:Int) < 2*(m:Int))
    (e : Leg m) (ok : sound g e)
    {t : List (Leg m)} {q : Site m}
    (trail : Trail blank (dst e) q t) (fee' : (t.length:Int)≤fee d e)
    (bonus : move e+acc t move=pot q-pot (src e)+(m:Int)*(m+1))
    (h : Way g d q (src e)) : False := by
  obtain ⟨c⟩ := make_circle e ok trail fee' bonus h
  have := c.area hm dn;omega

end
end Nearby.Bias

/- Interior transitions -/
namespace Nearby.Bias
noncomputable section
open Classical Kind
variable {m d : Nat} {g : Gates m} {x y z w : Site m}
variable {l k a b : List (Leg m)} {p q : Col m} {r s : Fin m} {e : Leg m}

theorem clear_cell (u : 0<q.val) (r : Fin m) : Clear (cell q r) := by
  unfold Clear
  by_cases h : q.val≤r.val
  · rw [tau_le q r h]
    unfold LeftOf Fog;simp only [cell,place_row];omega
  rw [tau_gt q r (by omega)]
  by_cases e : q.val=1
  · let y : Fin m := ⟨q.val-1,by omega⟩
    have x := slot_val r.castSucc y
    have c : r.castSucc.val=r.val := rfl
    have v : y.val=0 := by dsimp [y];omega
    rw [if_pos (by omega)] at x
    have a : (cell r.castSucc y).1=top m := by apply Fin.ext;rw [topv];omega
    change ¬Fog (cell r.castSucc y) ∧ ¬Fog (LeftOf (cell r.castSucc y))
    constructor
    · exact show ¬Fog ((cell r.castSucc y).1,(cell r.castSucc y).2) by rw [a];apply clearT
    unfold LeftOf;rw [a];apply clearT1
  unfold LeftOf Fog;simp only [cell,place_row];omega

theorem arc (d : Nat) {p q : Col m} {r s : Fin m} (e : Leg m)
    (h : sound g e) (a : src e=place p r) (b : dst e=place q s)
    (c : move e=(m:Int)*q.val+s.val-((m:Int)*p.val+r.val)) :
    Way g d (place p r) (place q s) := by
  rw [←a,←b]
  have t : Jump g d e (dst e) [] := by
    refine ⟨h,.nil _,?_,?_⟩
    · exact fee_pos d e
    rw [a,b,pot_place,pot_place,c,acc,Int.add_zero]
  exact ⟨_,_,.step e t (.nil _)⟩

variable (d : Nat)
theorem right_arc (q : Col m) (r : Fin m) (h : q.val<m) (off : g.hole (cell q r)) :
    Way g d (place q r) (place (rt q) r) := by
  refine arc d (.R,place (rt q) r) ⟨off,by simp,by simp⟩ ?_ rfl ?_
  · refine Prod.ext ?_ rfl
    change lt (place (rt q) r).1=(place q r).1
    rw [pl_R,lr]
  · rw [pcol q h]
    simp only [move,dx,dy,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one];omega

theorem up_arc (q : Col m) (r : Fin m) (h : r.val+1<m) (off : g.up (place q r)) :
    Way g d (place q r) (place q (rt r)) := by
  apply arc d (.U,place q r) ⟨off,by simp,by simp⟩ rfl
  · exact Prod.ext (pl_U q r h).symm rfl
  · rw [prow r h];simp [move,dx,dy];omega

theorem dn_arc (q : Col m) (r : Fin m) (h : r.val+1<m) (off : g.dn (place q r)) :
    Way g d (place q (rt r)) (place q r) := by
  refine arc d (.V,place q r) ⟨off,by simp,by simp⟩ ?_ rfl ?_
  · exact Prod.ext (pl_U q r h).symm rfl
  · rw [prow r h];simp [move,dx,dy];omega

theorem first_arc (g : Gates m) (q : Col m) (r : Fin m) (h : r.val+1<m) (u : q.val<m) (pos : 0<q.val) :
    Way g d (place (rt q) r) (place q (rt r)) := by
  apply arc d (.A,place (rt q) r) ⟨trivial,fun _=>clear_cell pos r,by simp [h]⟩ rfl
  · refine Prod.ext ?_ rfl
    change lt (lt (place (rt q) r).1)=(place q (rt r)).1
    rw [pl_R,lr,pl_U q r h]
  · rw [pcol q u,prow r h];simp [move,dx,dy,Int.mul_add];omega

theorem back_arc (g : Gates m) (q : Col m) (r : Fin m) (h : r.val+1<m) (u : q.val<m) (pos : 0<q.val) :
    Way g d (place (rt q) (rt r)) (place q r) := by
  apply arc d (.B,place (rt q) (rt r)) ⟨trivial,fun _=>clear_cell pos (rt r),by simp [prow r h]⟩ rfl
  · apply Prod.ext
    · change (place (rt q) (rt r)).1=(place q r).1
      rw [pl_R,pl_U q r h,rl]
    · exact lr r
  · rw [pcol q u,prow r h];simp [move,dx,dy,Int.mul_add];omega

theorem left_arc (g : Gates m) (q : Col m) (r : Fin m) (h : 0<q.val) (u : q.val<m) :
    Way g d (place (rt q) r) (place q r) := by
  apply arc d (.L,place (rt q) r) ⟨trivial,fun _=>clear_cell h r,by simp⟩ rfl
  · refine Prod.ext ?_ rfl
    change lt (place (rt q) r).1=(place q r).1
    rw [pl_R,lr]
  rw [pcol q u];simp [move,dx,dy,Int.mul_add];omega

theorem seam_arc (q : Col m) (r : Fin m) (h : r.val+1=m) (u : q.val<m)
    (down : g.dn (place q r)) :
    Way g d (place (rt q) (rt r)) (place q r) := by
  refine arc d (.V,place q r) ⟨down,by simp,by simp⟩ ?_ rfl ?_
  · exact Prod.ext (pl_V q r h).symm rfl
  · rw [pcol q u,rtv,if_pos h];simp [move,dx,dy,Int.mul_add];omega

end
end Nearby.Bias

/- Long transition at the seam -/
namespace Nearby.Bias
noncomputable section
open Classical Kind
variable {m d : Nat} {g : Gates m} {x y z w : Site m}
variable {l k a b : List (Leg m)} {p q : Col m} {r s : Fin m} {e : Leg m}

theorem clear_gap (z : s.val=0) (h : 2≤p.val) (_u : p.val≤m) :
    Fog (place p s) := by
  have a : (lt p).val=p.val-1 := by rw [ltv];split <;> omega
  have b := slot_val (lt p) s
  rw [cell,rl] at b
  unfold Fog;dsimp only [place_row];split at b <;> omega

theorem trail (z : s.val=0) (h : 2≤p.val) (u : p.val+d≤m) :
    ∃ q : Col m, q.val=p.val+d ∧ ∃ a, Trail blank (place p s) (place q s) a ∧
      a.length=d ∧ acc a move=(m:Int)*d := by
  induction d generalizing p with
  | zero => exact ⟨p,rfl,[],.nil _,rfl,by simp [acc]⟩
  | succ d ih =>
    have x := pcol p (by omega)
    obtain ⟨q,v,a,ok,len,val⟩ := ih (p:=rt p) (by omega) (by omega)
    let e : Leg m := (.R,place (rt p) s)
    have r : src e=place p s := by
      refine Prod.ext ?_ rfl
      change lt (place (rt p) s).1=(place p s).1
      rw [pl_R,lr]
    have em : blank e :=
      ⟨rfl,r.symm ▸ clear_gap z h (by omega)⟩
    refine ⟨q,by omega,e::a,?_,by simp [len],?_⟩
    · rw [←r]; exact .step e em ok
    rw [acc,val];simp [move,e,dx,dy,Int.mul_add];omega

theorem trail_end (z : s.val=0) (h : 2≤p.val) (u : p.val+d=m+1) :
    ∃ a, Trail blank (place p s) (place 0 s) a ∧
      a.length=d ∧ acc a move=(m:Int)*d := by
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨q,v,a,ok,len,val⟩ := trail (p:=p) (d:=d) z h (by omega)
    have b : q=top m := by apply Fin.ext;rw [topv];omega
    subst q
    let e : Leg m := (.R,place 0 s)
    have r : src e=place (top m) s := by
      refine Prod.ext ?_ rfl
      change lt (place 0 s).1=(place (top m) s).1
      rw [←rtop,pl_R,lr]
    have em : blank e :=
      ⟨rfl,r.symm ▸ clear_gap z (by rw [topv];omega) (by rw [topv];omega)⟩
    have one : Trail blank (place (top m) s) (place 0 s) [e] := by
      rw [←r]
      exact .step e em (.nil _)
    refine ⟨a++[e],ok.append one,by simp [len],?_⟩
    rw [acc_more,val];simp [move,e,dx,dy,acc,Int.mul_add]

theorem leap (q : Col m) (r : Fin m) (h : r.val+1=m) (lo : 1≤q.val)
    (u : q.val+d+1≤m) (off : g.up (place q r)) :
    ∃ p : Col m, p.val=q.val+d+1 ∧ Way g d (place q r) (place p (rt r)) := by
  have x := pcol q (by omega)
  have y : (rt r).val=0 := by rw [rtv,if_pos h]
  obtain ⟨p,v,a,ok,len,val⟩ := trail (p:=rt q) (d:=d) y (by omega) (by omega)
  let e : Leg m := (.U,place q r)
  have de : dst e=place (rt q) (rt r) := Prod.ext (pl_V q r h).symm rfl
  have ju : Jump g d e (place p (rt r)) a := by
    refine ⟨⟨off,by simp [e],by simp [e]⟩,de.symm ▸ ok,?_,?_⟩
    · rw [len,fee,if_pos (show lastUp e from ⟨rfl,h⟩),Int.mul_one];simp [lead,e]
    change move e+_=pot _-pot (place q r)
    rw [val,pot_place,pot_place,v,x,y]
    simp [move,e,dx,dy,Int.mul_add];omega
  exact ⟨p,by omega,[e],a++[],.step e ju (.nil _)⟩

theorem prefix_arc (g : Gates m) (s : Fin m) (z : s.val=0) (hm : 2≤m)
    (u : d+1≤m) (off : g.hole (cell (rt 0) s)) :
    ∃ p : Col m, d+1≤p.val ∧ Way g d (place (rt 0) s) (place p s) := by
  let q : Col m := rt 0
  have q1 : q.val=1 := by unfold q;rw [rtv,Fin.val_zero];split <;> omega
  have x := pcol q (by omega)
  obtain ⟨p,v,a,ok,len,val⟩ := trail (p:=rt q) (d:=d-1) z (by omega) (by omega)
  let e : Leg m := (.R,place (rt q) s)
  have f : src e=place q s := by
    refine Prod.ext ?_ rfl
    change lt (place (rt q) s).1=(place q s).1
    rw [pl_R,lr]
  have hi : lead e := by
    refine ⟨rfl,?_,z⟩
    change (cell q s).1=0
    apply Fin.ext;rw [slot_val,Fin.val_zero];split <;> omega
  have ju : Jump g d e (place p s) a := by
    refine ⟨⟨off,by simp [e],by simp [e]⟩,ok,?_,?_⟩
    · rw [len,fee,if_pos hi,Int.mul_one];simp [lastUp,e]
    rw [val,f,pot_place,pot_place,v,x]
    simp [move,e,dx,dy,Int.mul_add];omega
  have w : Way g d (src e) (place p s) := ⟨[e],a++[],.step e ju (.nil _)⟩
  rw [f] at w
  exact ⟨p,by omega,w⟩

theorem last_leap (hm : 2≤m) {f : Bool} (dn : OneDown g f)
    (few : tot (shut g)+(d:Int)*(d+1)+2*(avail d f:Int)<2*(m:Int))
    (q : Col m) (r : Fin m) (h : r.val+1=m) (lo : 1≤q.val)
    (u : q.val+d=m) (pos : 0<d) (off : g.up (place q r))
    (link : Way g d (place 0 (rt r)) (place q r)) : False := by
  have x := pcol q (by omega)
  have y : (rt r).val=0 := by rw [rtv,if_pos h]
  obtain ⟨a,ok,len,val⟩ := trail_end (p:=rt q) (d:=d) y (by omega) (by omega)
  let e : Leg m := (.U,place q r)
  have de : dst e=place (rt q) (rt r) := Prod.ext (pl_V q r h).symm rfl
  apply no_ring (d:=d) hm dn few e ⟨off,by simp [e],by simp [e]⟩
      (q:=place 0 (rt r)) (t:=a) (by rw [de];exact ok) _ _ link
  · rw [len,fee,if_pos (show lastUp e from ⟨rfl,h⟩),Int.mul_one];simp [lead,e]
  change move e+_=pot _-pot (place q r)+_
  rw [val,pot_place,pot_place,y,Fin.val_zero]
  have b : (m:Int)*q.val+m*d=(m:Int)*m := by rw [←Int.mul_add,←Int.natCast_add,u]
  simp [move,e,dx,dy,Int.mul_add];omega
end
end Nearby.Bias

/- Maximal accessible positions -/
namespace Nearby.Bias
noncomputable section
open Classical Kind
variable {m d : Nat} {g : Gates m} {x y z w : Site m}
variable {l k a b : List (Leg m)} {p q : Col m} {r s : Fin m} {e : Leg m}
variable {f : Bool}

def Link (g : Gates m) (d : Nat) (f : Bool) (q : Col m) (r : Fin m) :=
  ∀ y : Fin m, f=false ∨ y.val=0 → Way g d (place 0 y) (place q r)

theorem Link.push {p q : Col m} {r s : Fin m}
    (k : Link g d f p r) (w : Way g d (place p r) (place q s)) :
    Link g d f q s := fun y h => (k y h).chain w

structure Side (g : Gates m) (d : Nat) (f : Bool) : Prop where
  down : f=false → ∀ r, g.dn (place 0 r)
  seam : ∀ (q : Col m) (r : Fin m), 0<q.val → q.val<m → r.val+1=m → g.up (place q r)
  border : OneDown g f
  corner : ∀ r : Fin m, r.val=0 → g.hole (cell 0 r) ∧ g.hole (cell (rt 0) r)
  closed : ∀ (p : Col m) (r : Fin m), g.hole (cell p r) → f=false ∨ r.val=0

theorem backward (s : Side g d f) (nf : f=false) (r : Fin m) :
    Way g d (place 0 (rt r)) (place 0 r) := by
  by_cases a : r.val+1<m
  · exact dn_arc d 0 r a (s.down nf r)
  have h : r.val+1=m := by omega
  have hh : (0 : Col m).val<m := by rw [Fin.val_zero];omega
  exact (right_arc d 0 (rt r) hh (s.corner _ (by rw [rtv,if_pos h])).1).chain
    (seam_arc d 0 r h hh (s.down nf r))

theorem rootLink (s : Side g d f) (r : Fin m) (h : f=false ∨ r.val=0) :
    Link g d f 0 r := by
  intro y uy
  by_cases nf : f=false
  · let a := if r.val ≤ y.val then y.val-r.val else m-r.val+y.val
    have z : hop r a=y := by
      apply Fin.ext
      have an : a ≤ m := by unfold a;split <;> omega
      rw [hval _ an];unfold a;split <;> split <;> omega
    rw [←z]
    induction a with
    | zero => exact ⟨[],[],.nil _⟩
    | succ a ih =>
      rw [hop]
      exact (backward s nf _).chain ih
  have t : y=r := Fin.ext ((uy.resolve_left nf).trans (h.resolve_left nf).symm)
  rw [t];exact ⟨[],[],.nil _⟩

theorem no_final (hm : 2≤m) (s : Side g d f)
    (few : tot (shut g)+(d:Int)*(d+1)+2*(avail d f:Int)<2*(m:Int)) (r : Fin m)
    (re : Link g d f (top m) r) : ¬g.hole (cell (top m) r) := by
  intro h
  let e : Leg m := (.R,cell (top m) r)
  have a : src e=place (top m) r := by
    refine Prod.ext ?_ rfl
    change lt (place (rt (top m)) r).1=(place (top m) r).1
    rw [pl_R,lr]
  have b : dst e=place 0 r := by
    change cell (top m) r=_
    rw [cell,rtop]
  apply no_ring (d:=d) hm s.border few e ⟨h,by simp [e],by simp [e]⟩
    (.nil _) (fee_pos _ _)
  · rw [a,b,pot_place,pot_place,topv,Fin.val_zero]
    simp only [move,e,dx,dy,acc,Int.natCast_zero,Int.mul_one,Int.mul_zero,Int.mul_add]
    omega
  · rw [a,b];exact re r (s.closed _ _ h)

def possible (g : Gates m) (d : Nat) (f : Bool) (r : Fin m) (p : Col m) :=
    p=0 ∨ Link g d f p r

def route (_s : Side g d f) (r : Fin m) := Classical.choose
  (max_pred (possible g d f r) (Or.inl rfl))

theorem reached (s : Side g d f) (r : Fin m) (n : (route s r).val≠0) :
    Link g d f (route s r) r :=
  (Classical.choose_spec (max_pred (possible g d f r) (Or.inl rfl))).1.resolve_left
    (fun eq=>n (by unfold route;rw [eq];rfl))

theorem hi (s : Side g d f) {p : Col m} {r : Fin m} (h : Link g d f p r) :
    p.val≤(route s r).val :=
  (Classical.choose_spec (max_pred (possible g d f r) (Or.inl rfl))).2 p (Or.inr h)

theorem open_cell (hm : 2≤m) (few : tot (shut g)+(d:Int)*(d+1)+2*(avail d f:Int)<2*(m:Int))
    (s : Side g d f) (r : Fin m) : ¬g.hole (cell (route s r) r) := by
  intro off
  have a : Link g d f (route s r) r := by
    by_cases n : (route s r).val=0
    · rw [show route s r=0 by exact Fin.ext n];exact rootLink s r (s.closed _ _ off)
    exact reached s r n
  by_cases b : (route s r).val<m
  · have j := hi s (a.push (right_arc d _ _ b off))
    rw [pcol _ b] at j;omega
  have e : route s r=top m := by apply Fin.ext;rw [topv];omega
  rw [e] at off a
  exact no_final hm s few r a off

theorem back_to (s : Side g d f) {p : Col m} {r : Fin m}
    (a : 0<p.val) (b : p.val≤(route s r).val) :
    Link g d f p r := by
  have : ∀ n, ∀ q : Col m, Link g d f q r → p.val+n=q.val → Link g d f p r := by
    intro n
    induction n with
    | zero =>
      intro q u h
      rwa [show p=q from Fin.ext (by omega)]
    | succ n ih =>
      intro q u h
      have l : (lt q).val=p.val+n := by rw [ltv];split <;> omega
      apply ih (lt q) _ (by omega)
      have w := left_arc d g (lt q) r (by omega) (by omega)
      rw [rl] at w
      exact u.push w
  exact this ((route s r).val-p.val) _ (reached s r (by omega)) (by omega)

theorem chain_step (s : Side g d f) (r : Fin m) (h : r.val+1<m) :
    Move g r (route s r) (route s (rt r)) := by
  let i := route s r
  let j := route s (rt r)
  change Move g r i j
  refine ⟨?_,?_,?_,?_⟩
  · by_cases w : i.val≤1
    · omega
    have h' := first_arc d g (lt i) r h (by rw [ltv];split <;> omega) (by rw [ltv];split <;> omega)
    rw [rl] at h'
    have c : (lt i).val≤j.val := hi s ((reached s r (by change i.val≠0;omega)).push h')
    rw [ltv] at c;split at c <;> omega
  · by_cases w : j.val≤1
    · omega
    have h' := back_arc d g (lt j) r h (by rw [ltv];split <;> omega) (by rw [ltv];split <;> omega)
    rw [rl] at h'
    have c : (lt j).val≤i.val := hi s ((reached s (rt r) (by change j.val≠0;omega)).push h')
    rw [ltv] at c;split at c <;> omega
  · intro e off
    have eq : rt j=i := by apply Fin.ext;rw [rtv];split <;> omega
    rw [cell,eq] at off
    have c : i.val≤j.val := hi s ((reached s r (by change i.val≠0;omega)).push (up_arc d _ _ h off));omega
  · intro e off
    have eq : rt i=j := by apply Fin.ext;rw [rtv];split <;> omega
    rw [cell,eq] at off
    have c : j.val≤i.val := hi s ((reached s (rt r) (by change j.val≠0;omega)).push (dn_arc d _ _ h off));omega



theorem chain_ends (hm : 2≤m) (pd : 0<d) (sm : d<m)
    (few : tot (shut g)+(d:Int)*(d+1)+2*(avail d f:Int)<2*(m:Int))
    (s : Side g d f) (r : Fin m) (h : r.val+1=m) :
    (route s r).val+d+1≤(route s (rt r)).val := by
  let i := route s r
  let j := route s (rt r)
  change i.val+d+1≤j.val
  have y : (rt r).val=0 := by rw [rtv,if_pos h]
  have a : i.val+d+1≤m := by
    apply Nat.le_of_not_gt;intro u
    let k : Col m := ⟨m-d,by omega⟩
    have n : k.val=m-d := rfl
    have w := back_to s (r:=r) (p:=k) (by omega) (show k.val≤i.val by omega)
    exact last_leap hm s.border few k r h (by omega) (by omega) pd
      (s.seam _ _ (by omega) (by omega) h) (w _ (Or.inr y))
  by_cases c : 1≤i.val
  · obtain ⟨q,val,w⟩ := leap i r h c a (s.seam _ _ (by omega) (by omega) h)
    have b : q.val≤j.val := hi s ((reached s r (by change i.val≠0;omega)).push w)
    omega
  have e := s.corner _ y
  have w := (rootLink s (rt r) (Or.inr y)).push
    (right_arc d 0 _ (by rw [Fin.val_zero];omega) e.1)
  obtain ⟨p,v,b⟩ := prefix_arc (d:=d) g _ y hm sm e.2
  have k : p.val≤j.val := hi s (w.push b)
  omega

end
end Nearby.Bias


/- The extracted primal path -/
namespace Nearby.Panel
noncomputable section
open Classical
variable {m d : Nat} {b : Panel}

structure Offset (b : Panel) (m d : Nat) (v : Nat → Tag) (c : Nat → Bool) : Prop where
  live : ∀ r, r<m → b.live (v r)
  different : ∀ i j, i<j → j<m → v i≠v j
  step : ∀ r, r+1<m → b.edge (v r) (v (r+1)) (c r) ∧
        UnitStep r (v r) (v (r+1)) (c r)
  mono : ∀ r, r+2<m → c r=true → c (r+1)=true
  ends : (v 0).1=0 ∧ (v (m-1)).2=m-1 ∧
    (v (m-1)).1+d≤(v 0).2

def guarded (b : Panel) (m : Nat) (f : Bool) : Gates m := {
  b.shiftGates m with
  dn := fun x=>(b.shiftGates m).dn x ∧ (x.2.val+1<m ∨ f=false)
  exV := fun x h k=>(b.shiftGates m).exV x h.1 k.1
}

theorem oneDown (b : Panel) (m : Nat) (f : Bool) : Bias.OneDown (b.guarded m f) f := by
  intro p r h t
  obtain ⟨dn,e⟩ := t
  refine ⟨?_,e.resolve_left (by dsimp;omega)⟩
  obtain ⟨j,s,eq⟩ := view (p,r)
  have a : s.val+1=m := by rw [←show r=s from congrArg Prod.snd eq];exact h
  change b.dnShift _ at dn
  rw [eq] at dn
  unfold dnShift at dn
  rw [slot_cell] at dn
  simp only [cell,place_row] at dn
  apply Fin.ext
  have u := congrArg (fun x : Site m => x.1.val) eq
  dsimp only at u;rw [slot_val] at u
  rw [Fin.val_zero];split at u <;> omega

theorem guarded_move {r : Fin m} (hr : r.val+1<m) {i j : Col m} {f : Bool}
    (w : Move (b.guarded m f) r i j) : Move (b.gates m) r i j :=
  b.translate hr ⟨w.1,w.2.1,w.2.2.1,fun e h=>w.2.2.2 e ⟨h,Or.inl hr⟩⟩

theorem make_offset (hm : 2≤m) (pd : 0<d) (sm : d<m) (f : Bool)
    (zero : ¬b.live (0,0))
    (only : ∀ (p : Col m) (r : Fin m), ¬b.live (pos p.val r.val) → f=false ∨ r.val=0)
    (few : tot (shut (b.gates m))+(d:Int)*(d+1)+2*(Bias.avail d f:Int)<2*(m:Int)) :
    ∃ v c, b.Offset m d v c := by
  have s : Bias.Side (b.guarded m f) d f := by
    refine ⟨fun h r => ⟨b.downWall r,Or.inr h⟩,b.seamUp,b.oneDown m f,?_,?_⟩
    · intro r h
      have x : (rt (0:Col m)).val=1 := by rw [rtv,Fin.val_zero];split <;> omega
      change ¬b.live (readCell (cell 0 r)) ∧ ¬b.live (readCell (cell (rt 0) r))
      rw [read_at,read_at,x,h,Fin.val_zero]
      exact ⟨zero,zero⟩
    intro p r t
    change ¬b.live _ at t;rw [read_at] at t
    exact only p r t
  let p := Bias.route s
  have valid := Bias.open_cell (g:=b.guarded m f) hm few s
  have mv := fun r h => b.guarded_move (r:=r) h (Bias.chain_step s r h)
  have last := Bias.chain_ends (g:=b.guarded m f) hm pd sm few s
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
    have pair : q (m-1)+d+1 ≤ q 0 := by
      unfold q
      rw [at_index p pm (by omega : m-1<m),at_index p pm pm];exact fin
    have hi : q (m-1)≤m := Nat.le_of_lt_succ (Fin.isLt _)
    have hq : q 0≤m := Nat.le_of_lt_succ (Fin.isLt _)
    unfold v pos
    split <;> split <;> dsimp only <;> omega

end
end Nearby.Panel

/- Counting the one removed cell -/
namespace Nearby.Panel
noncomputable section
open Classical
variable {m d : Nat} {b : Panel} {L : List Tag}

theorem parity (n : Nat) : n*(n+1)=2*(n*(n+1)/2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (n+1)*(n+1+1)=2*((n+1)*(n+1+1)/2)
    rw [Nat.mul_add (n+1) (n+1) 1,Nat.add_mul n 1 (n+1),Nat.one_mul,Nat.mul_one];omega

def cost (d : Nat) := (d+1)*(d+2)/2
def credit (m d : Nat) := if m=cost d then m-1 else min m (cost d)

theorem cost_eq (d : Nat) : 2*cost d=d*(d+1)+2*d+2 := by
  change 2*((d+1)*(d+1+1)/2)=_
  rw [←parity (d+1)]
  grind

theorem holes_le (hm : 2≤m) (nd : L.Nodup) (valid : ∀ x ∈ L, Valid m x)
    (present : ∀ x ∈ L, b.live x) :
    tot (shut (b.gates m))+2*(L.length:Int) ≤ 2*((m*(m-1)/2:Nat):Int)+2*m := by
  have a := enough (b:=b) (m:=m) nd valid present
  have k := b.volume m
  have e := parity (m-1)
  rw [show m-1+1=m by omega,Nat.mul_comm (m-1) m] at e
  have f : ((m*(m-1):Nat):Int)=2*((m*(m-1)/2:Nat):Int) := by omega
  rw [Int.natCast_mul,Int.natCast_sub (by omega),Int.natCast_one,Int.mul_sub,Int.mul_one] at f
  rw [Int.add_mul,Int.one_mul] at k
  omega

theorem offset_sharp (hm : 2≤m) (nd : L.Nodup) (valid : ∀ x ∈ L, Valid m x)
    (present : ∀ x ∈ L, b.live x)
    (many : m*(m-1)/2+credit m d<L.length) :
    ∃ p c, b.Offset m d p c := by
  by_cases dc : d=0
  · subst d
    have cw : credit m 0=1 := by
      unfold credit;rw [show cost 0=1 by decide];split <;> omega
    rw [cw] at many
    obtain ⟨p,c,h⟩ := shifted hm nd valid present many
    refine ⟨p,c,h.live,h.different,h.step,h.mono,h.ends.1,h.ends.2.1,?_⟩
    have := h.ends.2.2;omega
  let a := b.restrict L present
  have v := holes_le (b:=a) hm nd valid (fun _ h=>h)
  have n : 0≤tot (shut (a.gates m)) := by
    rw [←tzero (X:=Site m)];apply tle;intro i;unfold shut;split <;> decide
  have mx : cost d≤m := by unfold credit at many;split at many <;> omega
  have w := cost_eq d
  have sm : d<m := by omega
  let K := L.erase (0,0)
  have sub : ∀ x ∈ K, x ∈ L := fun _ h => List.mem_of_mem_erase h
  have ps : ∀ x ∈ K, b.live x := fun _ h => present _ (sub _ h)
  let t := b.restrict K ps
  have nd' : K.Nodup := nd.erase _
  have le : L.length≤K.length+1 := by unfold K;rw [List.length_erase];split <;> omega
  let f := decide (m=cost d)
  have few : tot (shut (t.gates m))+(d:Int)*(d+1)+2*(Bias.avail d f:Int)<2*(m:Int) := by
    have x := holes_le (b:=t) hm nd' (fun _ h=>valid _ (sub _ h)) (fun _ h=>h)
    have e : 2*(cost d:Int)=((d*(d+1):Nat):Int)+2*d+2 := by omega
    rw [Int.natCast_mul,Int.natCast_add,Int.natCast_one] at e
    unfold f Bias.avail;unfold credit at many
    by_cases eq : m=cost d
    · rw [if_pos eq] at many
      rw [if_pos (decide_eq_true eq)];omega
    rw [if_neg eq] at many
    rw [if_neg (by simpa using eq)];omega
  have zero : ¬ t.live (0,0) := nd.not_mem_erase
  have only : ∀ (p : Col m) (r : Fin m), ¬t.live (pos p.val r.val) → f=false ∨ r.val=0 := by
    intro p r h
    by_cases eq : m=cost d
    · right
      rw [credit,if_pos eq] at many
      have live : a.live (pos p.val r.val) := by
        apply Classical.byContradiction;intro hh
        have el : 1≤tot (shut (a.gates m)) := by
          rw [←single (cell p r) (1:Int)]
          apply tle;intro x
          split
          next e =>
            subst x
            have : (a.gates m).hole (cell p r) := by change ¬a.live _;rw [read_at];exact hh
            unfold shut;rw [if_pos this];omega
          unfold shut;split <;> omega
        omega
      by_cases z : pos p.val r.val=(0,0)
      · unfold pos at z; split at z <;> simp at z <;> omega
      exact False.elim (h ((List.mem_erase_of_ne z).mpr live))
    left;exact decide_eq_false eq
  obtain ⟨v,c,h⟩ := make_offset hm (by omega : 0<d) sm f zero only few
  exact ⟨v,c,fun i u => ps _ (h.live i u),h.different,h.step,h.mono,h.ends⟩

theorem offset (hm : 2≤m) (nd : L.Nodup) (valid : ∀ x ∈ L, Valid m x)
    (present : ∀ x ∈ L, b.live x) (many : m*(m-1)/2+cost d<L.length) :
    ∃ p c, b.Offset m d p c :=
  offset_sharp hm nd valid present (by unfold credit;split <;> omega)

end
end Nearby.Panel
#print axioms Nearby.Panel.offset_sharp
#print axioms Nearby.Panel.offset

/- The protected columns -/
namespace Nearby.Panel.Sharp
noncomputable section
open Classical
variable {m d i j k r t h n u a x y : Nat}
variable {v : Nat → Tag} {c : Nat → Bool}

def base (m d : Nat) := if cost d≤m then 1 else 0

def level (m d : Nat) : Nat → Nat
  | 0 => base m d
  | i+1 => level m d i+(d-i)

theorem step (m d i : Nat) : level m d (i+1) = level m d i+(d-i) := rfl

theorem level_strict (u : i<j) (w : j≤d) : level m d i<level m d j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [step]
    by_cases eq : i=j
    · subst i;omega
    have := ih (by omega) (by omega);omega

theorem area (m : Nat) (h : i≤d) :
    2*level m d i+(d-i)*(d-i+1) = 2*base m d+d*(d+1) := by
  induction i with
  | zero => simp [level]
  | succ i ih =>
    have a := ih (by omega)
    rw [step];rw [show d-i=(d-(i+1))+1 by omega] at a ⊢
    grind

theorem tail (m d : Nat) : level m d d+d+1=cost d+base m d := by
  have a := area m (Nat.le_refl d)
  rw [Nat.sub_self,Nat.zero_mul] at a
  have := cost_eq d
  omega

def marked (m d u : Nat) := ∃ i, 0<i ∧ i≤d ∧ level m d i=u

def fits (m d k : Nat) (i : Col d) := i.val=0 ∨ level m d i.val≤k
def rank (m d k : Nat) := (choose (max_pred (fits m d k) (Or.inl rfl))).val

theorem bounded (m d k : Nat) : rank m d k≤d := by
  unfold rank
  exact Nat.le_of_lt_succ (Fin.isLt _)

theorem valid_rank (n : rank m d k≠0) : level m d (rank m d k)≤k :=
  (choose_spec (max_pred (fits m d k) (Or.inl rfl))).1.resolve_left n

theorem maximal (w : i≤d) (x : level m d i≤k) : i≤rank m d k :=
  (choose_spec (max_pred (fits m d k) (Or.inl rfl))).2 ⟨i,by omega⟩ (Or.inr x)

theorem rank_mono (m d k : Nat) : rank m d k≤rank m d (k+1) := by
  by_cases a : rank m d k=0
  · omega
  exact maximal (bounded ..) (Nat.le_succ_of_le (valid_rank a))

theorem rank_step (h : marked m d (k+1)) : rank m d k<rank m d (k+1) := by
  obtain ⟨i,pi,le,eq⟩ := h
  have := maximal le (Nat.le_of_eq eq)
  apply Nat.lt_of_not_ge;intro z
  have := valid_rank (show rank m d k≠0 by omega)
  by_cases b : i=rank m d k
  · rw [b] at eq;omega
  have := level_strict (m:=m) (by omega : i<rank m d k) (bounded ..)
  omega

theorem rank0 (m d : Nat) : rank m d 0=0 := by
  apply Classical.byContradiction;intro u
  have := valid_rank u
  have := level_strict (m:=m) (by omega : 0<rank m d 0) (bounded ..)
  omega

theorem narrow (u : x<credit m d) (lo : level m d (rank m d k)≤y)
    (b : x≤k+rank m d k) : x<y+d := by
  by_cases z : rank m d k=d
  · rw [z] at lo
    have := tail m d
    unfold credit at u;unfold base at this
    split at this <;> split at u <;> omega
  have w := bounded m d k
  have a : k<level m d (rank m d k+1) :=
    Nat.lt_of_not_ge (fun v=>by have := maximal (by omega : rank m d k+1≤d) v;omega)
  rw [step] at a
  omega

end
end Nearby.Panel.Sharp


/- Edges in the extremal panel -/
namespace Nearby.Panel.Sharp
noncomputable section
open Classical
variable {m d i j k r t h n u a x y : Nat}
variable {v : Nat → Tag} {c : Nat → Bool}

def retained (m d : Nat) (x : Tag) := Valid m x ∧ (x.1≠0 ∨ x.2<credit m d)

def redEdge (m d : Nat) (x y : Tag) :=
  x.1<y.1 ∧ (y.1=x.1+1 → x.2=y.2+1 → marked m d y.1)
def blueEdge (m d : Nat) (x y : Tag) :=
  x.2<y.2 ∧ (y.2=x.2+1 → x.1=y.1+1 → ¬marked m d x.1)

theorem compare (m d : Nat) (x y : Tag) (le : x.1<y.1) :
    redEdge m d x y ∨ blueEdge m d y x := by
  by_cases h : redEdge m d x y
  · exact Or.inl h
  right
  have t : y.2<x.2 := Nat.lt_of_not_ge (fun k=>h ⟨le,fun _ a=>False.elim (by omega)⟩)
  exact ⟨t,fun _ _ w=>h ⟨le,fun _ _=>w⟩⟩

def model (m d : Nat) : Panel where
  live := retained m d
  edge := fun x y k=>if k then blueEdge m d x y else redEdge m d x y
  rule := by
    intro x y _ _ ne
    rcases Nat.lt_trichotomy x.1 y.1 with a|a|a
    · rcases compare m d x y a with l|l
      · exact Or.inl ⟨a,l⟩
      exact Or.inr (Or.inr (Or.inr ⟨l.1,l⟩))
    · rcases Nat.lt_trichotomy x.2 y.2 with b|b|b
      · exact Or.inr (Or.inl ⟨b,b,fun _ e=>False.elim (by omega)⟩)
      · exact False.elim (ne (Prod.ext a b))
      exact Or.inr (Or.inr (Or.inr ⟨b,b,fun _ e=>False.elim (by omega)⟩))
    · rcases compare m d y x a with l|l
      · exact Or.inr (Or.inr (Or.inl ⟨a,l⟩))
      exact Or.inr (Or.inl ⟨l.1,l⟩)

theorem switch (c : Nat → Bool) (n : Nat)
    (mono : ∀ r, r+1<n → c r=true → c (r+1)=true) :
    ∃ k, k≤n ∧ (∀ r, r<k → c r=false) ∧ (∀ r, k≤r → r<n → c r=true) := by
  induction n with
  | zero => exact ⟨0,by omega,fun _ h=>False.elim (by omega),fun _ _ h=>False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨k,le,a,b⟩ := ih (fun r h=>mono r (by omega))
    by_cases z : c n=true
    · refine ⟨k,by omega,a,?_⟩
      intro r t u
      by_cases v : r=n
      · rwa [v]
      exact b _ t (by omega)
    have t : n=k := by
      by_cases w : k<n
      · have h := mono (n-1) (by omega) (b _ (by omega) (by omega))
        rw [show n-1+1=n by omega] at h;contradiction
      omega
    refine ⟨n+1,by omega,?_,fun _ _ _=>False.elim (by omega)⟩
    intro r u
    by_cases w : r=n
    · rw [w];cases e : c n <;> simp_all
    exact a _ (by omega)

theorem before (h : (model m d).Offset m d v c) (km : k<m)
    (red : ∀ r, r<k → c r=false) :
    (v k).1=k ∧ (v 0).2≤(v k).2+rank m d k := by
  induction k with
  | zero => exact ⟨h.ends.1,Nat.le_add_right ..⟩
  | succ k ih =>
    have a := ih (by omega) (fun _ t=>red _ (by omega))
    have u := h.step k km
    rw [red _ (by omega)] at u
    have e : redEdge m d (v k) (v (k+1)) := u.1
    have s := u.2
    simp only [UnitStep,Bool.false_eq_true,if_false] at s
    refine ⟨s.2.2.2.2.2,?_⟩
    by_cases w : (v k).2≤(v (k+1)).2
    · have := rank_mono m d k;omega
    have y := e.2 (by omega) (by omega)
    rw [show (v (k+1)).1=k+1 by omega] at y
    have := rank_step y;omega

theorem after (h : (model m d).Offset m d v c) (km : k<m)
    (blue : ∀ r, k≤r → r<m-1 → c r=true) (u : marked m d i) (le : i≤(v k).1) :
    i≤(v (m-1)).1 := by
  have stepB : ∀ r, k≤r → r<m → i≤(v r).1 := by
    intro r a
    induction a with
    | refl => exact fun _=>le
    | @step r a ih =>
      intro b
      have t := ih (by omega)
      have s := h.step r b
      rw [blue _ a (by omega)] at s
      have e : blueEdge m d (v r) (v (r+1)) := s.1
      have z := s.2
      simp only [UnitStep,if_true] at z
      apply Nat.le_of_not_gt;intro lt
      change (v (r+1)).1<i at lt
      apply e.2 (by omega) (by omega)
      rwa [show (v r).1=i by omega]
  exact stepB _ (by omega) (by omega)
end
end Nearby.Panel.Sharp


/- The extremal count and the absence of a path -/
namespace Nearby.Panel.Sharp
noncomputable section
open Classical
variable {m d i j k r t h n u a x y : Nat}
variable {v : Nat → Tag} {c : Nat → Bool}

theorem blocked (hm : 2≤m) (path : (model m d).Offset m d v c) : False := by
  obtain ⟨k,le,red,blue⟩ :=
    switch c (m-1) (fun _ u=>path.mono _ (by omega))
  have f := before path (by omega : k<m) red
  have y : (v k).2=k := by
    by_cases t : k=m-1
    · rw [t];exact path.ends.2.1
    have e := (path.step k (by omega)).2
    rw [blue _ (by omega) (by omega)] at e
    simp only [UnitStep,if_true] at e;omega
  have r : retained m d (v 0) := path.live 0 (by omega)
  have a := r.2.resolve_left (fun u=>u path.ends.1)
  have z : level m d (rank m d k)≤(v (m-1)).1 := by
    by_cases u : rank m d k=0
    · rw [u,level]
      unfold base
      split
      next eq =>
        have t : retained m d (v (m-1)) := path.live _ (by omega)
        have b := t.2
        have e := path.ends.2.1
        unfold credit at b;split at b <;> omega
      omega
    exact after path (by omega) blue ⟨_,Nat.pos_of_ne_zero u,bounded ..,rfl⟩
      (by rw [f.1];exact valid_rank u)
  have x := narrow a z (by omega)
  have := path.ends.2.2;omega

def body : Nat → List Tag
  | 0 => []
  | n+1 => body n++(List.range n).map (fun j=>(j+1,n))

theorem body_cells {X : Tag} (h : X∈body n) : Valid n X ∧ X.1≠0 := by
  induction n with
  | zero => simp [body] at h
  | succ n ih =>
    rw [body] at h
    rcases List.mem_append.mp h with h|h
    · have := ih h;unfold Valid at *;omega
    obtain ⟨i,x,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp x
    unfold Valid;dsimp only;omega

theorem body_nd (n : Nat) : (body n).Nodup := by
  induction n with
  | zero => simp [body]
  | succ n ih =>
    rw [body,List.nodup_append]
    refine ⟨ih,?_,?_⟩
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact List.Pairwise.imp (by intro a b h t;exact h (by simpa using congrArg Prod.fst t))
        List.nodup_range
    intro u h v j e
    have := (body_cells h).1.2
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp j
    rw [e] at this;dsimp at this;omega

theorem body_length (n : Nat) : (body n).length=n*(n-1)/2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [body,List.length_append,List.length_map,List.length_range,ih,Nat.add_sub_cancel]
    have a : (n+1)*n=n*(n-1)+2*n := by
      cases n with
      | zero => rfl
      | succ k => rw [Nat.add_sub_cancel];grind
    omega

def points (m d : Nat) :=
  body m++(List.range (credit m d)).map (fun j=>(0,j))

theorem points_nd (m d : Nat) : (points m d).Nodup := by
  rw [points,List.nodup_append]
  refine ⟨body_nd _,?_,?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (by intro a b h t;exact h (congrArg Prod.snd t))
      List.nodup_range
  intro u a v b e
  have := (body_cells a).2
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp b
  exact this (by rw [e])

theorem cells {X : Tag} (h : X∈points m d) : retained m d X := by
  rcases List.mem_append.mp h with h|h
  · exact ⟨(body_cells h).1,Or.inl (body_cells h).2⟩
  obtain ⟨j,b,rfl⟩ := List.mem_map.mp h
  have v := List.mem_range.mp b
  refine ⟨⟨Nat.zero_le _,?_⟩,Or.inr v⟩
  change j<m
  unfold credit at v;split at v <;> omega

theorem lower (hm : 2≤m) (d : Nat) :
    ∃ (b : Panel) (L : List Tag), L.Nodup ∧ (∀ x∈L, Valid m x) ∧
      (∀ x∈L, b.live x) ∧ L.length=m*(m-1)/2+credit m d ∧
      ¬∃ p c, b.Offset m d p c := by
  refine ⟨model m d,points m d,points_nd ..,fun _ h=>(cells h).1,fun _ h=>cells h,?_,?_⟩
  · rw [points,List.length_append,List.length_map,List.length_range,body_length]
  rintro ⟨p,c,h⟩;exact blocked hm h

end
end Nearby.Panel.Sharp


/- The exact threshold -/
namespace Nearby.Panel.Sharp
noncomputable section
open Classical
variable {m d i j k r t h n u a x y : Nat}
variable {v : Nat → Tag} {c : Nat → Bool}

theorem exact_price (hm : 2≤m) (d n : Nat) :
    (∀ (b : Panel) (L : List Tag), L.Nodup → (∀ x∈L, Valid m x) →
      (∀ x∈L, b.live x) → n<L.length → ∃ p c, b.Offset m d p c)
    ↔ m*(m-1)/2+credit m d≤n := by
  constructor
  · intro h
    obtain ⟨b,L,a,t,p,e,w⟩ := lower hm d
    exact Nat.le_of_not_gt (fun u=>w (h b L a t p (by omega)))
  intro le b L nd valid present many
  exact offset_sharp hm nd valid present (by omega)

#print axioms lower
#print axioms exact_price
end
end Nearby.Panel.Sharp

