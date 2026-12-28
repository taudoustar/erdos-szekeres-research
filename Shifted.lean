import LinearBound
/-!
# A shifted endpoint condition on a triangular grid

Lean 4.24.0, Std and the companion LinearBound.lean.
Nearby.Panel.shifted proves the sharp threshold with the terminal column
equal to the starting row or one less. Rows and columns here start at zero.
-/

/- A shifted seam in the dual grid. -/
namespace Nearby
noncomputable section
open Classical
variable {m : Nat}
namespace Panel
variable (b : Panel)
def upShift (x : Site m) :=
  (slot x).val<m ∧ ((x.2.val+1=m ∧ (slot x).val+1<m) ∨
      (x.2.val+1<m ∧ b.fall (slot x).val x.2.val))
def dnShift (x : Site m) :=
  (slot x).val=m ∨ (x.2.val+1<m ∧ b.climb (slot x).val x.2.val)

theorem upShift_ex : ∀ x : Site m, b.upShift x → ¬ b.upShift (tau x) := by
  apply from_low
  intro j r h a e
  rw [tau_le j r h] at e
  unfold upShift at a e
  rw [slot_cell] at a e
  simp only [cell,place_row,Fin.val_succ] at a e
  have p := a.2.resolve_left (by intro q;omega)
  have q := e.2.resolve_left (by intro q;omega)
  exact b.pair_fall _ _ h p.2 q.2

theorem dnShift_ex : ∀ x : Site m, b.dnShift x → ¬ b.dnShift (tau x) := by
  apply from_low
  intro j r h a e
  rw [tau_le j r h] at e
  unfold dnShift at a e
  rw [slot_cell] at a e
  simp only [cell,place_row,Fin.val_succ] at a e
  have p := a.resolve_left (by omega)
  have q := e.resolve_left (by omega)
  exact b.pair_climb _ _ h p.2 q.2

theorem upShift_off (x : Site m) (k : x.1.val=0 ∨ x.1.val=m) : ¬ b.upShift x := by
  obtain ⟨j,r,rfl⟩ := view x
  intro h
  unfold upShift at h
  rw [slot_cell] at h
  rw [slot_val] at k
  simp only [cell,place_row] at h
  have e : j.val=r.val ∨ j.val=r.val+1 := by split at k <;> omega
  exact b.nofall _ _ e (h.2.resolve_left (by intro u;omega)).2

def shiftGates (m : Nat) : Gates m where
  hole := fun x => ¬ b.live (readCell x)
  up := b.upShift
  dn := b.dnShift
  mirror := by intro x h; rw [read_pair];exact h
  exU := b.upShift_ex
  exV := b.dnShift_ex
  up0 := fun _ => b.upShift_off _ (Or.inl rfl)
  upM := fun _ => b.upShift_off _ (Or.inr rfl)

theorem downWall (r : Fin m) : (b.shiftGates m).dn (place 0 r) := by
  change b.dnShift _
  left
  simp only [slot,head_place,lzero,topv]

theorem seamUp (q : Col m) (r : Fin m) (u : 0<q.val) (v : q.val<m)
    (h : r.val+1=m) : (b.shiftGates m).up (place q r) := by
  change b.upShift _
  unfold upShift slot
  rw [head_place,ltv,if_neg (by omega)]
  exact ⟨by omega,Or.inl ⟨h,by omega⟩⟩

theorem translate {r : Fin m} (hr : r.val+1<m) {i j : Col m}
    (w : Move (b.shiftGates m) r i j) : Move (b.gates m) r i j := by
  obtain ⟨p,q,f,u⟩ := w
  refine ⟨p,q,?_,?_⟩
  · intro h a
    apply f h
    change b.upShift _
    change b.up _ at a
    unfold up at a
    unfold upShift
    rw [slot_cell] at a ⊢
    exact ⟨by omega,Or.inr ⟨hr,a.2.resolve_left (by omega)⟩⟩
  · intro h a
    apply u h
    change b.dnShift _
    change b.dn _ at a
    unfold dn at a
    unfold dnShift
    rw [slot_cell] at a ⊢
    simp only [cell,place_row] at a
    exact Or.inr (a.2.resolve_left (by omega))

end Panel
end
end Nearby

namespace Nearby.Shift
noncomputable section
open Classical Kind
variable {m : Nat} {g : Gates m}

theorem upSeam (q : Col m) (r : Fin m) (h : r.val+1=m) (u : q.val<m)
    (off : g.up (place q r)) :
    Reach g pot (place q r) (place (rt q) (rt r)) := by
  apply arc (.U,place q r) off rfl
  · exact Prod.ext (pl_V q r h).symm rfl
  · rw [pcol q u,rtv,if_pos h];simp [move,dx,dy,Int.mul_add];omega

theorem backSeam (g : Gates m) (q : Col m) (r : Fin m) (h : r.val+1=m) (u : q.val+1<m) :
    Reach g pot (place (rt (rt q)) (rt r)) (place q r) := by
  apply arc (.B,place (rt (rt q)) (rt r)) (by trivial) rfl
  · apply Prod.ext
    · change (place (rt (rt q)) (rt r)).1=(place q r).1
      rw [pl_R,pl_V q r h,rl]
    · exact lr r
  · have v := pcol q (by omega)
    rw [pcol (rt q) (by omega),v,rtv,if_pos h];simp [move,dx,dy,Int.mul_add];omega

def Side (g : Gates m) :=
  (∀ r, g.dn (place 0 r)) ∧
  (∀ r, r.val=0 → g.hole (cell 0 r)) ∧
  (∀ (q : Col m) (r : Fin m), 0<q.val → q.val<m → r.val+1=m → g.up (place q r))

theorem backward (s : Side g) (r : Fin m) : Reach g pot (place 0 (rt r)) (place 0 r) := by
  by_cases a : r.val+1<m
  · exact dn_arc 0 r a (s.1 r)
  have h : r.val+1=m := by omega
  have hh : (0 : Col m).val<m := by rw [Fin.val_zero];omega
  exact (right_arc 0 (rt r) hh (s.2.1 _ (by rw [rtv,if_pos h]))).chain
    (seam_arc 0 r h hh (s.1 r))

theorem rootLink (s : Side g) (r : Fin m) : Link g 0 r := by
  intro y
  let a := if r.val ≤ y.val then y.val-r.val else m-r.val+y.val
  have z : hop r a=y := by
    apply Fin.ext
    have an : a ≤ m := by unfold a;split <;> omega
    rw [hval _ an];unfold a;split <;> split <;> omega
  rw [←z]
  induction a with
  | zero => exact ⟨[],.nil _⟩
  | succ a ih =>
    rw [hop]
    exact (backward s _).chain ih

end
end Nearby.Shift

namespace Nearby.Shift
noncomputable section
open Classical
variable {m : Nat} {g : Gates m}

def route (s : Side g) (r : Fin m) := Classical.choose
  (max_pred (fun p => Link g p r) (rootLink s r))

theorem reached (s : Side g) (r : Fin m) : Link g (route s r) r :=
  (Classical.choose_spec (max_pred (fun p => Link g p r) (rootLink s r))).1

theorem hi (s : Side g) {p : Col m} {r : Fin m} (h : Link g p r) :
    p.val≤(route s r).val :=
  (Classical.choose_spec (max_pred (fun p => Link g p r) (rootLink s r))).2 p h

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
    ((route s r).val+1≤(route s (rt r)).val ∨
      (route s r).val=m ∧ (route s (rt r)).val=m) ∧
    (route s (rt r)).val ≤ (route s r).val+2 := by
  let a := route s r
  let b := route s (rt r)
  have ar : Link g a r := reached s _
  have br : Link g b (rt r) := reached s _
  have mp : 0<m := by omega
  have bpos : 0 < b.val := by
    have t := right_arc (g:=g) 0 (rt r) (by rw [Fin.val_zero];omega)
      (s.2.1 _ (by rw [rtv,if_pos h]))
    have e : (rt (0 : Col m)).val≤b.val := hi s ((rootLink s _).push t)
    rw [pcol _ (by rw [Fin.val_zero];omega),Fin.val_zero] at e
    omega
  change (a.val+1≤b.val ∨ a.val=m ∧ b.val=m) ∧ b.val≤a.val+2
  constructor
  · have up : ∀ q : Col m, Link g q r → 0<q.val → q.val<m → q.val+1≤b.val := by
      intro q l lo u
      have z : (rt q).val ≤ b.val := hi s (l.push (upSeam q r h u (s.2.2 _ _ lo u h)))
      rw [pcol q u] at z;exact z
    by_cases lo : a.val=0
    · omega
    by_cases u : a.val<m
    · exact Or.inl (up a ar (by omega) u)
    by_cases hm : m=1
    · omega
    have e : (lt a).val+1=m := by rw [ltv];split <;> omega
    have z := left_arc g (lt a) r (by omega)
    rw [rl] at z
    have c := up _ (ar.push z) (by omega) (by omega)
    omega
  · by_cases z : b.val≤2
    · omega
    have e : (lt (lt b)).val+2=b.val := by rw [ltv,ltv];split <;> split <;> omega
    have t := backSeam g (lt (lt b)) r h (by omega)
    rw [rl,rl] at t
    have c : (lt (lt b)).val≤a.val := hi s (br.push t)
    omega

end
end Nearby.Shift

namespace Nearby
noncomputable section
open Classical
variable {m : Nat}
namespace Panel
variable {b : Panel}
structure LowerPath (b : Panel) (m : Nat) (v : Nat → Tag) (c : Nat → Bool) : Prop where
  live : ∀ r, r<m → b.live (v r)
  different : ∀ i j, i<j → j<m → v i≠v j
  step : ∀ r, r+1<m → b.edge (v r) (v (r+1)) (c r) ∧
        UnitStep r (v r) (v (r+1)) (c r)
  mono : ∀ r, r+2<m → c r=true → c (r+1)=true
  ends : (v 0).1=0 ∧ (v (m-1)).2=m-1 ∧
    ((v (m-1)).1=(v 0).2 ∨ (v (m-1)).1+1=(v 0).2)

theorem make_lower (hm : 2≤m) (zero : ¬ b.live (0,0)) (few : tot (shut (b.gates m))<2*(m:Int)) :
    ∃ v c, b.LowerPath m v c := by
  have s : Shift.Side (b.shiftGates m) :=
    ⟨b.downWall,by
      intro r h; change ¬ b.live _
      rw [read_at,Fin.val_zero,h]
      exact zero,b.seamUp⟩
  let p := Shift.route s
  have valid := Shift.open_cell (g:=b.shiftGates m) hm few s
  have mv := fun r h => b.translate (r:=r) h (Shift.chain_step s r h)
  have last := Shift.chain_ends s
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
    have pair : (q (m-1)+1 ≤ q 0 ∨ q (m-1)=m ∧ q 0=m) ∧ q 0≤q (m-1)+2 := by
      unfold q
      rw [at_index p pm (by omega : m-1<m),at_index p pm pm];exact fin
    have hi : q (m-1)≤m := Nat.le_of_lt_succ (Fin.isLt _)
    have hq : q 0≤m := Nat.le_of_lt_succ (Fin.isLt _)
    unfold v pos
    split <;> split <;> dsimp only <;> omega

end Panel
end
end Nearby

namespace Nearby.Panel
noncomputable section
open Classical
variable {m : Nat} {b : Panel} {L : List Tag}

theorem shifted (hm : 2≤m) (nd : L.Nodup) (valid : ∀ x ∈ L, Valid m x)
    (present : ∀ x ∈ L, b.live x) (many : m*(m-1)/2+1<L.length) :
    ∃ p c, b.LowerPath m p c := by
  let K := L.erase (0,0)
  have sub : ∀ x ∈ K, x ∈ L := fun _ h => List.mem_of_mem_erase h
  have ps : ∀ x ∈ K, b.live x := fun _ h => present _ (sub _ h)
  let t := b.restrict K ps
  have nd' : K.Nodup := nd.erase _
  have few : tot (shut (t.gates m)) < 2*(m:Int) := by
    have x : m*(m-1)/2<K.length := by
      unfold K;rw [List.length_erase];split <;> omega
    have a := enough (b:=t) (m:=m) nd' (fun _ u => valid _ (sub _ u)) (fun _ h => h)
    have z := t.volume m
    have h : ((m*(m-1):Nat):Int)<2*(K.length:Int) := by omega
    rw [Int.natCast_mul,Int.natCast_sub (by omega),Int.natCast_one,Int.mul_sub,Int.mul_one] at h
    rw [Int.add_mul,Int.one_mul] at z
    omega
  have zero : ¬ t.live (0,0) := nd.not_mem_erase
  obtain ⟨v,c,h⟩ := make_lower hm zero few
  exact ⟨v,c,fun i u => ps _ (h.live i u),h.different,h.step,h.mono,h.ends⟩

end
end Nearby.Panel
#print axioms Nearby.Panel.shifted

