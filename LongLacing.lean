import Weave
import OffsetPath
/-!
# Interweaved longest cups with longer supports

Lean 4.24.0, Std only. See 加长配链的精确条数.md.
Weave.Long.guaranteed is the lower guarantee, including the full-triangle bonus.
The coordinates on a Board start at 1. The coordinates used by key, path and tile start at 0.
-/

/- From a board to a panel -/

namespace Weave.Long
noncomputable section
open Classical
open Nearby (Tag Valid UnitStep Panel)
variable {n m a d r u v x y i j s t k : Nat} {b : Bool} {z : Triples} {Q : Board n m}

def key (Q : Board n m) (u : Nat) : Tag := (Q.i u-1,Q.j u-1)

theorem valid (h : u<n) (Q : Board n m) : Valid m (key Q u) := by
  have := Q.low u h
  have := Q.ij u h
  have := Q.high u h
  unfold Valid key;dsimp only;omega

theorem unique (h : u<n) (g : v<n) (p : key Q u=key Q v) : u=v := by
  have := Q.low u h
  have := Q.low v g
  have := Q.ij u h
  have := Q.ij v g
  simp [key] at p
  exact Q.distinct h g (by omega) (by omega)

def atKey (Q : Board n m) (p : Tag) := ∃ v, v<n ∧ key Q v=p
def pick (Q : Board n m) (p : Tag) :=
  if h : atKey Q p then Classical.choose h else n

theorem get {p} (h : atKey Q p) : pick Q p<n ∧ key Q (pick Q p)=p := by
  rw [pick,dif_pos h];exact Classical.choose_spec h

theorem coords {p} (h : atKey Q p) :
    pick Q p<n ∧ Q.i (pick Q p)=p.1+1 ∧ Q.j (pick Q p)=p.2+1 := by
  obtain ⟨w,h⟩ := get h
  have := Q.low _ w
  have := Q.ij _ w
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [key] at h1 h2
  exact ⟨w,by omega,by omega⟩

theorem pick_key (Q : Board n m) (h : u<n) : pick Q (key Q u)=u := by
  have q := get (show atKey Q (key Q u) from ⟨u,h,rfl⟩)
  exact unique q.1 h q.2

def line (Q : Board n m) (p q : Tag) (b : Bool) :=
  pick Q p < pick Q q ∧ Q.color (pick Q p) (pick Q q)=b

theorem orient {p q} (hp : atKey Q p) (hq : atKey Q q) (l : pick Q p < pick Q q) :
    (p.1<q.1 ∧ line Q p q false) ∨ (p.2<q.2 ∧ line Q p q true) := by
  have u := coords hp
  have v := coords hq
  cases e : Q.color (pick Q p) (pick Q q)
  · have := Q.incR _ _ l v.1 e
    exact Or.inl ⟨by omega,l,e⟩
  · have := Q.incB _ _ l v.1 e
    exact Or.inr ⟨by omega,l,e⟩

theorem rule {p q} (hp : atKey Q p) (hq : atKey Q q) (dif : p≠q) :
    (p.1<q.1 ∧ line Q p q false) ∨ (p.2<q.2 ∧ line Q p q true) ∨
    (q.1<p.1 ∧ line Q q p false) ∨ (q.2<p.2 ∧ line Q q p true) := by
  rcases Nat.lt_trichotomy (pick Q p) (pick Q q) with l|e|l
  · rcases orient hp hq l with z|z
    · exact Or.inl z
    · exact Or.inr (Or.inl z)
  · have u := (get hp).2
    rw [e,(get hq).2] at u
    exact False.elim (dif u.symm)
  · exact Or.inr (Or.inr (orient hq hp l))

def grid (f : Q.Flow) : Panel where
  live p := atKey Q p ∧ f.Good (pick Q p)
  edge := line Q
  rule _ _ hp hq dif := rule hp.1 hq.1 dif


end
end Weave.Long

/- Following a path without losing height -/
namespace Weave.Long
noncomputable section
open Classical
open Nearby (Tag Valid UnitStep Panel)
variable {n m a d r u v x y i j s t k : Nat} {b : Bool} {z : Triples} {Q : Board n m}

namespace Climb
variable {f : Q.Flow} {p : Nat → Tag} {c : Nat → Bool}
variable (h : (grid f).Offset m a p c)

def Holds (f : Q.Flow) (w r v : Nat) (b : Bool) :=
    (if b then Q.j v else Q.i v)=r+1 ∧ f.ht (red w)≤f.ht (v,b)

include h

theorem move (e : r+1<m) {w : Nat} (q : b=true → c r=true)
    (u : Holds f w r (pick Q (p r)) b) :
    Holds f w (r+1) (pick Q (p (r+1))) (c r) := by
  have i := coords (h.live r (by omega)).1
  have j := coords (h.live (r+1) e).1
  have x := (h.live r (by omega)).2
  have y := (h.live (r+1) e).2
  obtain ⟨⟨l,col⟩,step⟩ := h.step r e
  unfold Holds at u ⊢
  unfold UnitStep at step
  cases d : c r <;> rw [d] at col step
  · have bb : b=false := by cases b <;> simp_all
    subst b
    simp only [Bool.false_eq_true,if_false] at step u ⊢
    have z := f.feas (red (pick Q (p r))) (node_mem.mpr x.1) (red (pick Q (p (r+1)))) (node_mem.mpr y.1)
      (.r l col (by omega) (by unfold Board.close;omega))
    rw [x.2.1] at z
    unfold red at z u ⊢;omega
  · simp only [if_true] at step ⊢
    have z := f.feas (blue (pick Q (p r))) (node_mem.mpr x.1) (blue (pick Q (p (r+1)))) (node_mem.mpr y.1)
      (.b l col (by omega) (by unfold Board.close;omega))
    rw [x.2.2] at z
    have b' : f.ht (red w)≤f.ht (blue (pick Q (p r))) := by
      cases b
      · simp only [Bool.false_eq_true,if_false] at u
        exact Nat.le_trans u.2 (f.turn_price x (by omega))
      · exact u.2
    exact ⟨by omega,Nat.le_trans b' (by unfold blue at z ⊢;omega)⟩

theorem track (e : r<m) :
    ∃ b, Holds f (pick Q (p 0)) r (pick Q (p r)) b ∧
      (r+1<m → b=true → c r=true) := by
  induction r with
  | zero =>
    have g := coords (h.live 0 e).1
    refine ⟨false,⟨?_,Nat.le_refl _⟩,by simp⟩
    simp only [Bool.false_eq_true,if_false,h.ends.1] at g ⊢
    exact g.2.1
  | succ r ih =>
    obtain ⟨b,u,t⟩ := ih (by omega)
    exact ⟨_, move h e (t e) u, h.mono r⟩

theorem impossible (hm : 2≤m) (tariff : Q.tariff=a+1) : False := by
  have s := coords (h.live 0 (by omega)).1
  have t := coords (h.live (m-1) (by omega)).1
  have y := (h.live 0 (by omega)).2
  have x := (h.live (m-1) (by omega)).2
  have r := h.ends
  have z := f.feas (blue (pick Q (p (m-1)))) (node_mem.mpr x.1) (red (pick Q (p 0))) (node_mem.mpr y.1)
      (.back (by omega) (by omega) (by omega))
  rw [x.2.2,show Board.reward (blue (pick Q (p (m-1)))) (red (pick Q (p 0)))=1 from rfl] at z
  obtain ⟨b,u,_⟩ := track h (show m-1<m by omega)
  unfold Holds at u
  have b' : f.ht (red (pick Q (p 0)))≤f.ht (blue (pick Q (p (m-1)))) := by
    cases b
    · simp only [Bool.false_eq_true,if_false] at u
      exact Nat.le_trans u.2 (f.turn_price x (by omega))
    · exact u.2
  omega
end Climb

end
end Weave.Long

/- Counting the return arcs -/
namespace Weave.Long
noncomputable section
open Classical
open Nearby (Tag Valid UnitStep Panel)
variable {n m a d r u v x y i j s t k : Nat} {b : Bool} {z : Triples} {Q : Board n m}

/-- A path with a prescribed surplus in its two end coordinates. -/
def Wire (Q : Board n m) (a u v : Nat) :=
  u<n ∧ v<n ∧ Q.i u=1 ∧ Q.j v=m ∧ Q.i v+a≤Q.j u ∧ Run n Q.color true false u v (m-1)

def Wires (Q : Board n m) (a : Nat) (L : List Nat) (S : Nat → Nat) :=
  L.Nodup ∧ (∀ v ∈ L, Wire Q a (S v) v) ∧ ∀ u ∈ L, ∀ v ∈ L, u<v → S u<S v

def Shadow (m a : Nat) := m*(m-1)/2+Panel.cost a

theorem pay (hm : 2≤m) (f : Q.Flow) (tariff : Q.tariff=a+1) :
    n ≤ f.returns.length + Shadow m a := by
  suffices k : 2*n ≤ 2*f.returns.length + 2*Shadow m a by omega
  apply f.quota
  intro G nd sub
  apply Classical.byContradiction;intro h
  let L := G.map (key Q)
  have mG : ∀ v ∈ G, v<n := fun v hv => (sub v hv).1
  have mon : L.Nodup := nodupImage nd (fun u hu v hv eq => unique (mG u hu) (mG v hv) eq)
  have vp : ∀ p ∈ L, Valid m p ∧ (grid f).live p := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    refine ⟨valid (mG v hv) Q,⟨v,mG v hv,rfl⟩,?_⟩
    rw [pick_key _ (mG v hv)];exact sub v hv
  have many : Shadow m a < L.length := by unfold L;rw [List.length_map];omega
  obtain ⟨_,_,w⟩ := Panel.offset hm mon (fun _ t => (vp _ t).1) (fun _ t => (vp _ t).2) many
  exact Climb.impossible w hm tariff

theorem draw (f : Q.Flow) (tariff : Q.tariff=a+1) : Wires Q a f.returns f.start := by
  refine ⟨List.nodup_range.sublist List.filter_sublist,?_,fun _ p _ q l => (f.start_lt p q l).2⟩
  intro v h
  obtain ⟨vn,y,un,x,g,_⟩ := f.return_data h
  refine ⟨un,vn,x,y,by omega,?_⟩
  obtain ⟨l,q⟩ := f.aligned h
  have k := (f.info q).2.2
  change Q.i (f.start v) + l.length=m at k
  rw [show m-1=l.length by omega]
  exact follow q

end
end Weave.Long

/- A full triangle -/
namespace Weave.Long
noncomputable section
open Classical
open Nearby (Tag Valid UnitStep Panel)
variable {n m a d r u v x y i j s t k : Nat} {b : Bool} {z : Triples} {Q : Board n m}

/-- A complete board has every possible coordinate. -/
def Full (Q : Board n m) := ∀ p, Valid m p → atKey Q p

open Board.Flow in
theorem complete (Q : Board n m) (many : m*(m-1)/2+m≤n) : Full Q := by
  intro p hp
  apply Classical.byContradiction
  intro missing
  let L := (List.range n).map (fun v => (Q.i v,Q.j v))
  have nd : L.Nodup := by
    apply nodupImage List.nodup_range
    intro u hu v hv e
    exact Q.distinct (List.mem_range.mp hu) (List.mem_range.mp hv)
      (congrArg Prod.fst e) (congrArg Prod.snd e)
  have miss : (p.1+1,p.2+1) ∉ L := by
    intro e
    obtain ⟨u,w,d⟩ := List.mem_map.mp e
    simp only [Prod.mk.injEq] at d
    exact missing ⟨u,List.mem_range.mp w,by simp [key,d]⟩
  have inj := List.nodup_cons.mpr ⟨miss,nd⟩
  have sub : (p.1+1,p.2+1)::L ⊆ triangle (m+1) := by
    intro v hv
    rcases List.mem_cons.mp hv with h|h
    · subst v;unfold Valid at hp
      exact tri_mem ⟨by omega,by omega,by omega⟩
    obtain ⟨v,t,rfl⟩ := List.mem_map.mp h
    have vn := List.mem_range.mp t
    exact tri_mem ⟨Q.low v vn,Q.ij v vn,Nat.lt_succ_of_le (Q.high v vn)⟩
  have len := sublen inj sub
  simp only [List.length_cons,L,List.length_map,List.length_range] at len
  have r := tri_size (m+1)
  have t : (m+1)*m=m*(m-1)+2*m := by
    cases m with
    | zero => rfl
    | succ k => simp only [Nat.succ_sub_one];grind
  rw [Nat.add_sub_cancel,t] at r
  omega

/-- At level i the passive coordinate is x. -/
def tile (i x : Nat) : Tag := (min i x,max i x)
def hue (i x : Nat) : Bool := decide (x≤i)
def fall (Q : Board n m) (i x : Nat) :=
  0<x ∧ line Q (tile i x) (tile (i+1) (x-1)) (hue i x)

theorem cell (F : Full Q) (i' : i<m) (x' : x<m) : atKey Q (tile i x) :=
  F _ (by unfold tile Valid;dsimp only;omega)

theorem flat (F : Full Q) (i' : i+1<m) (x' : x<m) :
    line Q (tile i x) (tile (i+1) x) (hue i x) := by
  have h := rule (cell F (show i<m by omega) x') (cell F i' x')
    (by simp only [tile,ne_eq,Prod.mk.injEq];omega)
  by_cases e : x≤i
  · rw [hue,decide_eq_true e]
    simp only [tile] at h ⊢
    rcases h with t|t|t|t <;> first | exact t.2 | omega
  rw [hue,decide_eq_false e]
  simp only [tile] at h ⊢
  rcases h with t|t|t|t <;> first | exact t.2 | omega

theorem contest (F : Full Q) (l : x<y) (e : y+1<m) :
    fall Q x (y+1) ∨ fall Q y (x+1) := by
  have h := rule (cell F (show x<m by omega) e)
    (cell F (show y<m by omega) (show x+1<m by omega))
    (by simp only [tile,ne_eq,Prod.mk.injEq];omega)
  simp only [fall,hue,Nat.add_sub_cancel,tile,Nat.min_eq_left (show x≤y+1 by omega),
    Nat.max_eq_right (show x≤y+1 by omega),Nat.min_eq_right (show x+1≤y by omega),
    Nat.max_eq_left (show x+1≤y by omega),Nat.min_comm (x+1) y,Nat.max_comm (x+1) y,
    Nat.min_comm (y+1) x,Nat.max_comm (y+1) x,decide_eq_true (show x+1≤y by omega),
    decide_eq_false (show ¬y+1≤x by omega)] at h ⊢
  rcases h with t|t|t|t
  · exact Or.inl ⟨by omega,t.2⟩
  · omega
  · omega
  · exact Or.inr ⟨by omega,t.2⟩

end
end Weave.Long

/- Greedy paths and clipping -/
namespace Weave.Long
noncomputable section
open Classical
open Nearby (Tag Valid UnitStep Panel)
variable {n m a d r u v x y i j s t k : Nat} {b : Bool} {z : Triples} {Q : Board n m}

def path (Q : Board n m) (s : Nat) : Nat → Nat
  | 0 => s
  | r+1 => let x := path Q s r
           if fall Q r x then x-1 else x

def dest (Q : Board n m) (s : Nat) := path Q s (m-1)
def dropN (Q : Board n m) (s : Nat) := s-dest Q s
def Clip (Q : Board n m) (a s r : Nat) := max (s-a) (path Q s r)

theorem step (Q : Board n m) (s i : Nat) :
    path Q s (i+1) ≤ path Q s i ∧ path Q s i ≤ path Q s (i+1)+1 := by
  rw [path];split <;> omega

theorem walks (Q : Board n m) (s : Nat) (l : i≤j) :
    path Q s j ≤ path Q s i ∧ path Q s i + i ≤ path Q s j + j := by
  induction j with
  | zero => have w : i=0 := by omega
            subst i;omega
  | succ j ih =>
    by_cases h : i=j+1
    · subst i;omega
    have := ih (by omega)
    have := step Q s j;omega

theorem short (Q : Board n m) (s i : Nat) : path Q s i ≤ s :=
  (walks Q s (Nat.zero_le i)).1

theorem dest_le (Q : Board n m) (s : Nat) : dest Q s ≤ s := short Q s _

theorem preserve (Q : Board n m) (h : path Q s i ≤ path Q t i) (l : i≤j) :
    path Q s j ≤ path Q t j := by
  induction j with
  | zero =>
    have p : i=0 := by omega
    subst i;exact h
  | succ j ih =>
    by_cases z : i=j+1
    · subst i;exact h
    have p := ih (by omega)
    by_cases eq : path Q s j=path Q t j
    · rw [path,path,eq];exact Nat.le_refl _
    have := step Q t j
    have := step Q s j;omega

theorem ordered (h : dest Q s < dest Q t) (l : i<m) : path Q s i < path Q t i := by
  exact Nat.lt_of_not_ge (fun k => Nat.not_le.mpr h
    (preserve Q k (show i≤m-1 by omega)))

theorem edge (F : Full Q) (sn : s<m) (a : Nat) (ri : r+1<m) :
    line Q (tile r (Clip Q a s r)) (tile (r+1) (Clip Q a s (r+1))) (hue r (Clip Q a s r)) := by
  have := short Q s r
  by_cases e : Clip Q a s (r+1)=Clip Q a s r
  · rw [e];exact flat F ri (by unfold Clip;omega)
  have i := step Q s r
  unfold Clip at e ⊢
  have w : fall Q r (path Q s r) := by
    rw [path] at e
    split at e
    · assumption
    · contradiction
  have g : path Q s (r+1)=path Q s r-1 := by rw [path];exact if_pos w
  rw [Nat.max_eq_right (show s-a≤path Q s r by omega),
    Nat.max_eq_right (show s-a≤path Q s (r+1) by omega),g]
  exact w.2

theorem hue_le (Q : Board n m) (s a i : Nat) :
    hue i (Clip Q a s i)≤hue (i+1) (Clip Q a s (i+1)) := by
  have := step Q s i
  by_cases d : Clip Q a s i ≤ i
  · have d' : Clip Q a s (i+1)≤i+1 := by unfold Clip at *;omega
    rw [hue,hue,decide_eq_true d,decide_eq_true d']
    exact Bool.le_true _
  · rw [hue,decide_eq_false d];exact Bool.false_le _

end
end Weave.Long

/- Extracting the interweaved chains -/
namespace Weave.Long
noncomputable section
open Classical
open Nearby (Tag Valid UnitStep Panel)
variable {n m a d r u v x y i j s t k : Nat} {b : Bool} {z : Triples} {Q : Board n m}

def point (Q : Board n m) (a s i : Nat) := pick Q (tile i (Clip Q a s i))

theorem build (F : Full Q) (sn : s<m) (a : Nat) (e : i+k+1=m) :
    Run n Q.color true (hue i (Clip Q a s i)) (point Q a s i) (point Q a s (m-1)) k := by
  induction k generalizing i with
  | zero =>
    have t := short Q s i
    have u := (get (cell F (show i<m by omega) (show Clip Q a s i<m by unfold Clip;omega))).1
    rw [show m-1=i by omega]
    exact .stop u (Bool.le_true _)
  | succ k ih =>
    have h := edge F sn a (show i+1<m by omega)
    refine .step (x := point Q a s (i+1)) h.1 (Bool.le_of_eq h.2.symm) ?_
    exact (ih (i:=i+1) (by omega)).mono (Bool.le_trans (Bool.le_of_eq h.2) (hue_le Q s a i))

def head (Q : Board n m) (s : Nat) := pick Q (0,s)
def tail (Q : Board n m) (t : Nat) := pick Q (t,m-1)

theorem hd (F : Full Q) (sn : s<m) :
    head Q s<n ∧ Q.i (head Q s)=1 ∧ Q.j (head Q s)=s+1 :=
  coords (F (0,s) ⟨Nat.zero_le _,sn⟩)

theorem tl (F : Full Q) (tn : t<m) :
    tail Q t<n ∧ Q.i (tail Q t)=t+1 ∧ Q.j (tail Q t)=m := by
  have h := coords (F (t,m-1) (by unfold Valid;dsimp only;omega))
  rwa [show m-1+1=m by omega] at h

theorem chooseWire (F : Full Q) (sn : s<m) (e : a≤dropN Q s) :
    Wire Q a (head Q s) (tail Q (s-a)) := by
  have i := hd F sn
  have j := tl F (show s-a<m by omega)
  unfold dropN dest at e
  refine ⟨i.1,j.1,i.2.1,j.2.2,by omega,?_⟩
  have p : point Q a s 0 = head Q s := by
    simp [point,Clip,tile,path,head,Nat.max_eq_right (Nat.sub_le s a)]
  have q : point Q a s (m-1) = tail Q (s-a) := by
    have := short Q s (m-1)
    unfold point Clip tile tail
    rw [Nat.max_eq_left (show path Q s (m-1)≤s-a by omega),
      Nat.min_eq_right (show s-a≤m-1 by omega),Nat.max_eq_left (show s-a≤m-1 by omega)]
  rw [←p,←q]
  exact (build F sn a (by omega)).mono (Bool.false_le _)

def picked (Q : Board n m) (a : Nat) :=
  (List.range m).filter (fun s => decide (a ≤ dropN Q s))
def indexOf (Q : Board n m) (a v : Nat) := Q.i v - 1 + a
def endOf (Q : Board n m) (a s : Nat) := tail Q (s-a)

theorem restore (F : Full Q) (h : s ∈ picked Q a) :
    indexOf Q a (endOf Q a s)=s := by
  simp only [picked,List.mem_filter,List.mem_range,decide_eq_true_eq,dropN] at h
  have d := tl F (show s-a<m by omega)
  unfold indexOf endOf;omega

theorem takeGood (F : Full Q) (a : Nat) :
    Wires Q a ((picked Q a).map (endOf Q a)) (fun v => head Q (indexOf Q a v)) := by
  refine ⟨nodupImage (List.nodup_range.sublist List.filter_sublist) ?_,?_,?_⟩
  · intro s hs t ht e
    exact (restore F hs).symm.trans ((congrArg (indexOf Q a) e).trans (restore F ht))
  · intro v hv
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hv
    dsimp only
    rw [restore F hs]
    simp only [picked,List.mem_filter,List.mem_range,decide_eq_true_eq] at hs
    exact chooseWire F hs.1 hs.2
  · intro u hu v hv l
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hu
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    dsimp only
    rw [restore F hs,restore F ht]
    simp only [picked,List.mem_filter,List.mem_range,decide_eq_true_eq,dropN] at hs ht
    have u := tl F (show s-a<m by omega)
    have v := tl F (show t-a<m by omega)
    have b := (Q.end_order u.1 v.1 u.2.2 v.2.2).mp l
    have c := hd F hs.1
    have d := hd F ht.1
    exact Q.start_order c.1 d.1 c.2.1 d.2.1 (by omega)

end
end Weave.Long

/- A decrease shared by two indices -/
namespace Weave.Long
noncomputable section
open Classical
open Nearby (Tag Valid UnitStep Panel)
variable {n m a d r u v x y i j s t k : Nat} {b : Bool} {z : Triples} {Q : Board n m}

theorem fixNat (g : Nat → Nat) (small : ∀ i, g i < m)
    (mono : ∀ i j, i≤j → g i≤g j) : ∃ i, g i=i := by
  suffices ∀ k i, m≤i+k → i≤g i → ∃ j, g j=j from
    this m 0 (by omega) (Nat.zero_le _)
  intro k
  induction k with
  | zero =>
    intro i hi e
    have := small i;omega
  | succ k ih =>
    intro i hi e
    by_cases h : g i=i
    · exact ⟨i,h⟩
    exact ih (g i) (by omega) (mono _ _ e)

def lower (Q : Board n m) (s i : Nat) := i+1<m ∧ path Q s i=path Q s (i+1)+1
def owns (Q : Board n m) (s t i : Nat) :=
  lower Q s i ∧ path Q t (path Q s i-1)=i+1
def owes (Q : Board n m) (s t : Nat) := ∃ i, owns Q s t i

theorem win (h : fall Q i (path Q s i)) (e : i+1<m) : lower Q s i := by
  have p := h.1
  refine ⟨e,?_⟩
  rw [path,if_pos h];omega

theorem paid (F : Full Q) (sm : s<m) (tm : t<m)
    (sp : 0<dest Q s) (l : dest Q s<dest Q t) : owes Q s t ∨ owes Q t s := by
  let g := fun i => path Q s (path Q t i-1)-1
  have bound : ∀ i, g i<m := by
    intro i;have := short Q s (path Q t i-1);unfold g;omega
  have monotone : ∀ i j, i≤j → g i≤g j := by
    intro i j h
    exact Nat.sub_le_sub_right
      (walks Q s (Nat.sub_le_sub_right (walks Q t h).1 1)).1 _
  obtain ⟨x,eq⟩ := fixNat g bound monotone
  have xm : x<m := by have := bound x;omega
  let y := path Q t x-1
  have h := ordered l xm
  have ly : path Q t x=y+1 := by unfold y;omega
  have ym : y+1<m := by have := short Q t x;omega
  have lx : path Q s y=x+1 := by
    have := (walks Q s (show y≤m-1 by omega)).1
    change path Q s y - 1=x at eq
    unfold dest at sp;omega
  have xy : x<y := by
    apply Nat.lt_of_not_ge;intro h'
    have := (walks Q s h').2;omega
  rcases contest F xy ym with r|b
  · rw [←ly] at r
    exact Or.inr ⟨x,win r (by omega),lx⟩
  · rw [←lx] at b
    exact Or.inl ⟨y,win b ym,by rw [lx,Nat.add_sub_cancel,ly]⟩

theorem witness_unique (sm : s<m) (p : owns Q s t i) (q : owns Q s u i) :
    dest Q t=dest Q u := by
  have e : path Q s i-1<m := by
    have := short Q s i;omega
  rcases Nat.lt_trichotomy (dest Q t) (dest Q u) with l|l|l
  · have := ordered l e;have := p.2;have := q.2;omega
  · exact l
  · have := ordered l e;have := p.2;have := q.2;omega

end
end Weave.Long

/- Counting incidences -/
namespace Weave.Long
noncomputable section
open Classical
open Nearby (Tag Valid UnitStep Panel)
variable {n m a d r u v x y i j s t k : Nat} {b : Bool} {z : Triples} {Q : Board n m}

theorem constAmount (L : List Nat) (a : Nat) : amount L (fun _ => a)=L.length*a := by
  induction L with
  | nil => simp [amount]
  | cons u L ih => rw [amount,ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

def tally (L K : List Nat) (P : Nat → Nat → Prop) :=
  amount L (fun s => (K.filter (fun t => decide (P s t))).length)

theorem flip (L K : List Nat) (P : Nat → Nat → Prop) :
    tally L K P = tally K L (fun i j => P j i) := by
  induction L with
  | nil =>
    unfold tally
    simp only [amount,List.filter_nil,List.length_nil,constAmount,Nat.mul_zero]
  | cons a L ih =>
    unfold tally at ih ⊢
    rw [amount,ih,filterAmount,←addAmount]
    apply eqAmount;intro t _
    cases e : decide (P a t) <;> simp [e,Nat.add_comm]

theorem subAmount (L : List Nat) (p : Nat → Bool) (g : Nat → Nat) :
    amount (L.filter p) g ≤ amount L g := by
  rw [←permAmount (List.filter_append_perm p L) g,appendAmount]
  omega

theorem countPairs {K : List Nat} {P : Nat → Nat → Prop} (nd : K.Nodup)
    (h : ∀ i ∈ K, ∀ j ∈ K, i≠j → P i j ∨ P j i) :
    K.length*K.length ≤ 2*tally K K P + K.length := by
  have g : amount K (fun _ => K.length) ≤ tally K K P +
      tally K K (fun i j => P j i) + amount K (fun _ => 1) := by
    unfold tally;rw [←addAmount,←addAmount]
    apply leAmount;intro i hi
    have q := units (A:=[i]) nd (by simp) (by simp [hi])
    rw [List.length_singleton] at q
    rw [filterAmount,filterAmount,←q,←addAmount,←addAmount,←Nat.mul_one K.length,←constAmount]
    apply leAmount
    intro j hj
    by_cases e : i=j
    · subst j;simp [unitCost]
    rcases h _ hi _ hj e with b|b <;> simp [b,q,unitCost] <;> omega
  rw [←flip K K P,constAmount,constAmount,Nat.mul_one] at g
  omega

theorem partition {B R : List Nat} {p : Nat → Nat → Prop}
    (h : ∀ x ∈ B, ∃ i ∈ R, p i x) : B.length ≤ tally R B p := by
  rw [flip];unfold tally
  conv => lhs;rw [←Nat.mul_one B.length,←constAmount]
  apply leAmount;intro x hx
  obtain ⟨i,hi,e⟩ := h x hx
  exact List.length_pos_of_mem (show i ∈ R.filter (fun s => decide (p s x)) by simp [hi,e])

theorem lim (m a k : Nat)
    (b : 2*m+k*k≤2*((k+1)*a)+k) : m+1≤Panel.cost a := by
  have e := Panel.cost_eq a
  have x : 2*((k+1)*a)=k*a+k*a+2*a := by grind
  have v : k*a+a*k+k ≤ k*k+a*a+a := by
    by_cases h : k≤a
    · have r : a=k+(a-k) := by omega
      conv => lhs;arg 1;rw [r]
      conv => rhs;arg 1;arg 2;rw [r]
      grind
    · have r : k=a+1+(k-a-1) := by omega
      rw [r];grind
  rw [Nat.mul_comm a k] at v
  rw [Nat.mul_add,Nat.mul_one] at e
  omega

end
end Weave.Long

/- Grouping by destination -/
namespace Weave.Long
noncomputable section
open Classical
open Nearby (Tag Valid UnitStep Panel)
variable {n m a d r u v x y i j s t k : Nat} {b : Bool} {z : Triples} {Q : Board n m}

def bad (Q : Board n m) (a : Nat) :=
  (List.range m).filter (fun s => !(decide (a≤dropN Q s)))
def minimal (Q : Board n m) (a s : Nat) :=
  ∀ t ∈ bad Q a, dest Q s=dest Q t → s≤t
def reps (Q : Board n m) (a : Nat) :=
  (bad Q a).filter (fun s => decide (minimal Q a s))
def positive (Q : Board n m) (s : Nat) := decide (0<dest Q s)
def plus (Q : Board n m) (a : Nat) := (reps Q a).filter (positive Q)

theorem bad_iff : s ∈ bad Q a ↔ s<m ∧ dropN Q s<a := by
  simp [bad,Nat.not_le]
theorem rep_iff : s ∈ reps Q a ↔ s ∈ bad Q a ∧ minimal Q a s := by
  simp only [reps,List.mem_filter,decide_eq_true_eq]
theorem pos_iff : s ∈ plus Q a ↔ s ∈ reps Q a ∧ 0<dest Q s := by
  simp only [plus,List.mem_filter,positive,decide_eq_true_eq]

theorem in_range (h : s ∈ reps Q a) : s<m := (bad_iff.mp (rep_iff.mp h).1).1
theorem bad_nd (Q : Board n m) (a : Nat) : (bad Q a).Nodup :=
  List.nodup_range.sublist List.filter_sublist
theorem rep_nd (Q : Board n m) (a : Nat) : (reps Q a).Nodup :=
  (bad_nd Q a).sublist List.filter_sublist
theorem pos_nd (Q : Board n m) (a : Nat) : (plus Q a).Nodup :=
  (rep_nd Q a).sublist List.filter_sublist

theorem rep_eq (h : s∈reps Q a) (g : t∈reps Q a) (e : dest Q s=dest Q t) : s=t :=
  Nat.le_antisymm ((rep_iff.mp h).2 t (rep_iff.mp g).1 e)
    ((rep_iff.mp g).2 s (rep_iff.mp h).1 e.symm)

theorem has_rep (h : s∈bad Q a) : ∃ i ∈ reps Q a, dest Q i=dest Q s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases k : minimal Q a s
    · exact ⟨s,rep_iff.mpr ⟨h,k⟩,rfl⟩
    apply Classical.byContradiction;intro notfound
    apply k;intro t ht eq
    apply Nat.le_of_not_gt;intro l
    obtain ⟨i,w,g⟩ := ih t l ht
    exact notfound ⟨i,w,g.trans eq.symm⟩

theorem at_zero (Q : Board n m) (a : Nat) : (reps Q a).length≤(plus Q a).length+1 := by
  let D := (reps Q a).filter (fun i => !(positive Q i))
  have L : (plus Q a).length+D.length=(reps Q a).length := by
    have p := (List.filter_append_perm (positive Q) (reps Q a)).length_eq
    rw [List.length_append] at p;exact p
  have h : D.length≤1 := by
    have g : InjOn (dest Q) D := by
      intro s hs t ht e
      exact rep_eq (List.mem_filter.mp hs).1 (List.mem_filter.mp ht).1 e
    have k := nodupImage ((rep_nd Q a).sublist List.filter_sublist) g
    have P : D.map (dest Q) ⊆ [0] := by
      intro v hv
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hv
      simp [D,positive] at hs
      simp;omega
    have le := sublen k P
    simpa using le
  omega

theorem bucket (h : s∈reps Q a) :
    ((bad Q a).filter (fun t => @decide (dest Q s=dest Q t) (Classical.propDecidable _))).length + dropN Q s ≤ a := by
  let K := (bad Q a).filter (fun t => @decide (dest Q s=dest Q t) (Classical.propDecidable _))
  have b : ∀ t∈K, s≤t ∧ t-s<a-dropN Q s := by
    intro t ht
    simp only [K,List.mem_filter,decide_eq_true_eq] at ht
    have r := (rep_iff.mp h).2 _ ht.1 ht.2
    have p := (bad_iff.mp ht.1).2
    have := dest_le Q s
    unfold dropN at *;omega
  have g : InjOn (fun t => t-s) K := by
    intro u hu v hv e;dsimp only at e;have := b u hu;have := b v hv;omega
  have k := nodupImage ((bad_nd Q a).sublist List.filter_sublist) g
  have sub : K.map (fun t => t-s) ⊆ List.range (a-dropN Q s) := by
    intro v hv
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    exact List.mem_range.mpr (b t ht).2
  have len := sublen k sub
  rw [List.length_map,List.length_range] at len
  have := (bad_iff.mp (rep_iff.mp h).1).2
  omega

end
end Weave.Long

/- The full triangle bonus -/
namespace Weave.Long
noncomputable section
open Classical
open Nearby (Tag Valid UnitStep Panel)
variable {n m a d r u v x y i j s t k : Nat} {b : Bool} {z : Triples} {Q : Board n m}

theorem losses (s : Nat) (ri : r<m) (Q : Board n m) :
    ((List.range r).filter (fun i => decide (lower Q s i))).length + path Q s r=s := by
  induction r with
  | zero => simp [path]
  | succ r ih =>
    have d := ih (by omega)
    have t := step Q s r
    rw [List.range_succ,List.filter_append,List.length_append]
    by_cases l : lower Q s r
    · have e := l.2
      simp [l];omega
    · have q : path Q s r ≠ path Q s (r+1)+1 := fun k => l ⟨ri,k⟩
      simp [l];omega

theorem degree (h : s∈reps Q a) :
    ((plus Q a).filter (fun t => decide (owes Q s t))).length ≤ dropN Q s := by
  let L := (plus Q a).filter (fun t => decide (owes Q s t))
  let K := (List.range (m-1)).filter (fun i => decide (lower Q s i))
  let f := fun t => if h : owes Q s t then Classical.choose h else m
  have used : ∀ t ∈ L, t∈reps Q a ∧ owns Q s t (f t) := by
    intro t ht
    simp only [L,List.mem_filter,decide_eq_true_eq] at ht
    rw [show f t=Classical.choose ht.2 by unfold f;rw [dif_pos ht.2]]
    exact ⟨(pos_iff.mp ht.1).1,Classical.choose_spec ht.2⟩
  have g : InjOn f L := by
    intro u hu v hv e
    obtain ⟨ur,a⟩ := used u hu
    obtain ⟨vr,b⟩ := used v hv
    rw [e] at a
    exact rep_eq ur vr (witness_unique (in_range h) a b)
  have k := nodupImage ((pos_nd Q a).sublist List.filter_sublist) g
  have p : L.map f ⊆ K := by
    intro w hw
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
    have q := (used t ht).2.1
    have := q.1
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true q⟩
  have b := sublen k p
  rw [List.length_map] at b
  have sm := in_range h
  have e := losses s (show m-1<m by omega) Q
  unfold K at b;unfold dropN dest;omega

theorem meets (F : Full Q) (a : Nat) :
    (plus Q a).length*(plus Q a).length ≤ 2*tally (plus Q a) (plus Q a) (owes Q)
      + (plus Q a).length := by
  apply countPairs (pos_nd Q a)
  intro i hi j hj ne
  have s := pos_iff.mp hi
  have t := pos_iff.mp hj
  rcases Nat.lt_trichotomy (dest Q i) (dest Q j) with l|l|l
  · exact paid F (in_range s.1) (in_range t.1) s.2 l
  · exact False.elim (ne (rep_eq s.1 t.1 l))
  · exact (paid F (in_range t.1) (in_range s.1) t.2 l).symm

theorem few (F : Full Q) (a : Nat) : (bad Q a).length+1≤Panel.cost a := by
  have g : tally (reps Q a) (bad Q a) (fun i j => dest Q i=dest Q j) +
      tally (reps Q a) (plus Q a) (owes Q) ≤ (reps Q a).length*a := by
    unfold tally;rw [←addAmount,←constAmount]
    apply leAmount
    intro s hs
    exact Nat.le_trans (Nat.add_le_add_left (degree hs) _) (bucket hs)
  have h := partition (B:=bad Q a) (R:=reps Q a)
    (p:=fun i j => dest Q i=dest Q j) (fun _ t => has_rep t)
  have r : tally (plus Q a) (plus Q a) (owes Q)≤tally (reps Q a) (plus Q a) (owes Q) :=
    subAmount (reps Q a) (positive Q) _
  have := Nat.mul_le_mul_right a (at_zero Q a)
  have := meets F a
  apply lim _ _ (plus Q a).length
  omega

theorem many (F : Full Q) (a : Nat) :
    m+1 ≤ (picked Q a).length + Panel.cost a := by
  have t : (picked Q a).length+(bad Q a).length=m := by
    have w := (List.filter_append_perm (fun s => decide (a≤dropN Q s)) (List.range m)).length_eq
    rw [List.length_append,List.length_range] at w
    exact w
  have := few F a;omega

end
end Weave.Long

/- The ordered triple statement -/
namespace Weave.Long
noncomputable section
open Classical
open Nearby (Tag Valid UnitStep Panel)
variable {n m a d r u v x y i j s t k : Nat} {b : Bool} {z : Triples} {Q : Board n m}

def Supported (n : Nat) (z : Triples) (m a u v : Nat) :=
  HasCup n z u v m ∧ ∃ i j x y, HasCup n z x u i ∧ HasCup n z v y j ∧ m+1+a ≤ i+j

def Family (n : Nat) (z : Triples) (m a : Nat) (ends : List Nat) (starts : Nat → Nat) :=
  ends.Nodup ∧ (∀ v ∈ ends, Supported n z m a (starts v) v) ∧
  ∀ u ∈ ends, ∀ v ∈ ends, u<v → starts u < starts v ∧ starts v ≤ u

def guard (n m a : Nat) :=
  n+(if n=m*(m-1)/2+m then 1 else 0)-Shadow m a

def board (cap : NoCap4 n z) (cup : NoLong n z m) (a : Nat) :=
  { layout cap cup with tariff := a+1 }

theorem proveWire (hm : 2≤m) (cap : NoCap4 n z) (cup : NoLong n z m)
    (w : Wire (board cap cup a) a u v) :
    Supported n z m a u v ∧ starting n (mark n z) false u + 1=m ∧
      ending n (mark n z) true v + 1=m := by
  obtain ⟨un,vn,x,y,g,p⟩ := w
  change (layout cap cup).i v+a≤(layout cap cup).j u at g
  have A := first_coord cap cup un x
  have B := last_coord cap cup vn y
  obtain ⟨i,l⟩ := (end_rule n (mark n z) true un).2
  obtain ⟨j,r⟩ := (start_rule n (mark n z) false vn).2
  change Run n (mark n z) true false u v (m-1) at p
  have c := Run.cup cap p
  rw [show m-1+1=m by omega] at c
  have e := (start_rule n (mark n z) false un).1 _ ⟨_,p⟩
  have d := (end_rule n (mark n z) true vn).1 _ ⟨_,p⟩
  have s := rank_sum cap cup false un
  have t := rank_sum cap cup true vn
  exact ⟨⟨c,_,_,i,j,Run.cup cap l,Run.cup cap r,by omega⟩,by omega,by omega⟩

theorem proveFamily (hm : 2≤m) (cap : NoCap4 n z) (cup : NoLong n z m)
    {L : List Nat} {S : Nat → Nat} (w : Wires (board cap cup a) a L S) : Family n z m a L S := by
  refine ⟨w.1,fun v hv => (proveWire hm cap cup (w.2.1 v hv)).1,?_⟩
  intro u hu v hv e
  have r := w.2.1 v hv
  have t := w.2.1 u hu
  exact ⟨w.2.2 _ hu _ hv e,separate cap cup r.1 t.2.1 (proveWire hm cap cup r).2.1
    (proveWire hm cap cup t).2.2⟩

/-- Every ordered triple coloring with no four-cap and no (m+1)-cup admits
    at least guard n m a interweaved m-cups with supports totalling m+1+a or more. -/
theorem guaranteed (n m a : Nat) (z : Triples) (hm : 2≤m)
    (cap : NoCap4 n z) (cup : NoLong n z m) :
    ∃ ends starts, Family n z m a ends starts ∧ guard n m a ≤ ends.length := by
  let Q := board cap cup a
  unfold guard
  by_cases h : n=m*(m-1)/2+m
  · rw [if_pos h]
    have F := complete Q (Nat.le_of_eq h.symm)
    refine ⟨_,_,proveFamily hm cap cup (takeGood F a),?_⟩
    have := many F a
    rw [List.length_map];unfold Shadow;omega
  · rw [if_neg h]
    obtain ⟨f⟩ := Q.existence
    have p : Q.tariff=a+1 := rfl
    have := pay hm f p
    exact ⟨_,_,proveFamily hm cap cup (draw f p),by omega⟩

#print axioms Weave.Long.guaranteed

end
end Weave.Long

