import IntervalHoles

/-!
# A triangular stage of a path with disjoint coordinate intervals

The tags use 0-based indices. The corner (0,n) is excluded.
The input (0,i) is named by the opposite boundary position (i+1,n).
The matching assigns it either a real arrival position or a vacancy
with strictly positive first component. This excludes the entry seam.
-/
namespace Nearby.Panel
noncomputable section
open Classical
variable {b : Panel} {n : Nat}

def inside (n : Nat) : List Tag :=
  (body (n+1)).map fun a => (a.1+1,a.2)

theorem inside_mem {x : Tag} :
    x ∈ inside n ↔ 0<x.1 ∧ Valid (n+1) x := by
  rw [inside,List.mem_map]
  constructor
  · rintro ⟨z,t,rfl⟩
    have := mem_body.mp t
    unfold Valid
    dsimp only
    omega
  · rintro ⟨u,w,h⟩
    refine ⟨(x.1-1,x.2),mem_body.mpr ?_,Prod.ext ?_ rfl⟩ <;> dsimp <;> omega

theorem inside_nd (n : Nat) : (inside n).Nodup := by
  unfold inside List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ (body_nd _)
  intro x y h e
  exact h (Prod.ext (Nat.succ.inj (congrArg Prod.fst e)) (by have z := congrArg Prod.snd e; exact z))

theorem inside_size (n : Nat) : (inside n).length = (n+1)*n/2 := by
  rw [inside,List.length_map,body_length,Nat.add_sub_cancel]

def entry (x : Tag) : Tag := (0,x.1-1)
def ExitLink (b : Panel) (n : Nat) (x y : Tag) : Prop :=
  x.2=n → b.live (entry x) → b.live y →
  y.2=n ∧ ∃ v c, b.Path (n+1) v c ∧ v 0=entry x ∧ v n=y ∧
    ∀ i, i<n+1 → v i≠(0,n)

theorem inside_hall (b : Panel) (hn : 1≤n) :
    Weave.Hall (b.ExitLink n) (inside n) (inside n) := by
  intro A B nd md sub inc none
  by_cases e : A=[]
  · simpa [e] using Weave.sublen md inc
  by_cases f : B=[]
  · simpa [f] using Weave.sublen nd sub
  have ends (x) (a : x∈A) : x.2=n ∧ b.live (entry x) := by
    obtain ⟨y,h⟩ := List.exists_mem_of_ne_nil B f
    exact Classical.byContradiction fun q =>
      none x a y h (fun w l => False.elim (q ⟨w,l⟩))
  have real (y) (h : y∈B) : 0<y.1 ∧ Valid (n+1) y ∧ b.live y := by
    obtain ⟨x,a⟩ := List.exists_mem_of_ne_nil A e
    have v := inside_mem.mp (inc h)
    exact ⟨v.1,v.2,Classical.byContradiction fun q =>
      none x a y h (fun _ _ t => False.elim (q t))⟩
  let K := A.map entry ++ B
  have first (x) (h : x∈A) : 0<x.1 ∧ x.1≤n := by
    have t := inside_mem.mp (sub h)
    have := (ends x h).1
    exact ⟨t.1,by have := t.2.1; omega⟩
  have kl (z) (w : z∈K) : Valid (n+1) z ∧ b.live z ∧ z≠(0,n) := by
    rcases List.mem_append.mp w with t|t
    · obtain ⟨x,h,rfl⟩ := List.mem_map.mp t
      have := first x h
      refine ⟨⟨Nat.zero_le _,?_⟩,(ends x h).2,fun e => ?_⟩
      · dsimp [entry]; omega
      · have := congrArg Prod.snd e; dsimp [entry] at this; omega
    have p := real z t
    exact ⟨p.2.1,p.2.2,fun eq => by have := congrArg Prod.fst eq;dsimp at this;omega⟩
  have knd : K.Nodup := by
    refine List.nodup_append.mpr ⟨?_,md,?_⟩
    · apply Weave.nodupImage nd
      intro x hx y hy s
      have := congrArg Prod.snd s
      dsimp [entry] at this
      exact Prod.ext (by have := first x hx; have := first y hy; omega)
        ((ends x hx).1.trans (ends y hy).1.symm)
    · intro u h z t eq
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      have := congrArg Prod.fst eq
      dsimp [entry] at this
      have := (real z t).1
      omega
  apply Nat.le_of_not_lt
  intro big
  have many : (n+1)*(n+1-1)/2 < K.length := by
    simpa [K,inside_size] using big
  let r := b.restrict K (fun z h => (kl z h).2.1)
  obtain ⟨v,c,p⟩ := nearby (b:=r) (L:=K) (m:=n+1) (by omega) knd
    (fun z h => (kl z h).1) (fun _ h => h) many
  have vp (i) (h : i<n+1) : v i ∈ K := p.live i h
  have path : b.Path (n+1) v c :=
    ⟨fun i h => (kl _ (vp i h)).2.1,p.different,p.step,p.mono,p.ends⟩
  have init : v 0 ∈ A.map entry := by
    rcases List.mem_append.mp (vp 0 (by omega)) with h|h
    · exact h
    have := (real _ h).1
    have := path.ends.1
    omega
  have last : (v n).2=n := by simpa using path.ends.2.1
  have fin : v n ∈ B := by
    rcases List.mem_append.mp (vp n (by omega)) with h|h
    · obtain ⟨x,a,s⟩ := List.mem_map.mp h
      have u := first x a
      rw [← s] at last; dsimp [entry] at last; omega
    exact h
  obtain ⟨x,a,h⟩ := List.mem_map.mp init
  exact none x a (v n) fin (fun _ _ _ => ⟨last,v,c,path,h.symm,rfl,
    fun i t => (kl _ (vp i t)).2.2⟩)

def AdjacentEnd (b : Panel) (n i : Nat) (y : Tag) : Prop :=
  ¬ b.live y ∨ (y.2=n ∧ (y.1=i ∨ y.1=i+1) ∧
  ∃ v c, b.Path (n+1) v c ∧ v 0=(0,i) ∧ v n=y ∧
    ∀ t, t<n+1 → v t≠(0,n))

/-- All live inputs simultaneously. A failed input gets a distinct blank off
    the input boundary. No path can use the omitted corner. -/
theorem stage (b : Panel) (hn : 1≤n) :
    ∃ f : Nat → Tag,
      (∀ i, i<n → ∀ j, j<n → f i=f j → i=j) ∧
      ∀ i, i<n → 0<(f i).1 ∧ Valid (n+1) (f i) ∧
        (b.live (0,i) → b.AdjacentEnd n i (f i)) := by
  obtain ⟨g,inj,ok⟩ := Weave.matching (inside_nd n) (inside_nd n) rfl (inside_hall b hn)
  have place (i) (h : i<n) : (i+1,n) ∈ inside n :=
    inside_mem.mpr ⟨by dsimp;omega,by unfold Valid;dsimp;omega⟩
  refine ⟨fun i => g (i+1,n),?_,?_⟩
  · intro i h j k e
    have := congrArg Prod.fst (inj _ (place i h) _ (place j k) e)
    dsimp at this; omega
  intro i h
  obtain ⟨mem,p⟩ := ok _ (place i h)
  obtain ⟨a,w⟩ := inside_mem.mp mem
  refine ⟨a,w,?_⟩
  intro live
  by_cases l : b.live (g (i+1,n))
  · obtain ⟨y,v,c,t,r,s,corner⟩ := p rfl (by simpa [entry] using live) l
    have u : v 0=(0,i) := by simpa [entry] using r
    refine .inr ⟨y,?_,v,c,t,u,s,corner⟩
    simpa [u,s] using t.ends.2.2
  · exact .inl l

end
end Nearby.Panel
#print axioms Nearby.Panel.stage

/-! Compose the local injections. An intermediate state records its current
parameter and the next stage. Different parameters can have different
stage boundaries. A bit tells whether a coordinate can still change. -/
namespace Stage
noncomputable section
open Classical

structure Net (N H : Type) where
  start : N → Prop
  last : N → Prop
  goes : N → N → Prop
  miss : N → H → Prop
  time : N → Nat
  limit : Nat
  param : N → Nat → Nat
  fresh : N → Nat → Prop
  send : N → H ⊕ N
  bound : ∀ z, time z ≤ limit
  fail : ∀ x h, ¬last x → send x=.inl h → miss x h
  step : ∀ x y, ¬last x → send x=.inr y →
    goes x y ∧ ¬start y ∧ time x<time y
  change : ∀ x y, goes x y → ∀ i, (fresh y i → fresh x i) ∧
    (param y i=param x i ∨
      (fresh x i ∧ ¬fresh y i ∧ param y i+1=param x i))
  unique : ∀ x y, ¬last x → ¬last y → send x=send y → x=y

namespace Net
variable {N H : Type} {b : Net N H} {x y z : N}
inductive Walk (b : Net N H) : N → N → Prop where
  | nil {x} : Walk b x x
  | cons {x y z} : ¬ b.last x → b.send x=.inr y → Walk b y z → Walk b x z

theorem falls (w : b.Walk x y) :
    ∀ i, (b.fresh y i → b.fresh x i) ∧
      (b.param y i=b.param x i ∨
      (b.fresh x i ∧ ¬b.fresh y i ∧ b.param y i+1=b.param x i)) := by
  induction w with
  | nil => exact fun _ => ⟨id,.inl rfl⟩
  | @cons _ u v m e _ ih =>
    intro i
    have k := b.change _ _ (b.step _ _ m e).1 i
    have h := ih i
    refine ⟨fun a => k.1 (h.1 a),?_⟩
    rcases k.2 with a|⟨a,j,c⟩
    · rw [← a]
      exact h.2.imp_right (fun q => ⟨k.1 q.1,q.2⟩)
    · have t := h.2.resolve_right (fun r => j r.1)
      exact .inr ⟨a,fun v => j (h.1 v),t ▸ c⟩

theorem goes_forward (w : b.Walk x y) : b.time x ≤ b.time y := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons m e _ ih => exact Nat.le_trans (Nat.le_of_lt (b.step _ _ m e).2.2) ih

theorem rewind (w : b.Walk x y) : x=y ∨
    ∃ a, b.Walk x a ∧ ¬b.last a ∧ b.send a=.inr y := by
  induction w with
  | nil => exact .inl rfl
  | cons m e _ ih =>
    right
    rcases ih with rfl|⟨a,h,s,t⟩
    · exact ⟨_,.nil,m,e⟩
    · exact ⟨a,.cons m e h,s,t⟩

theorem once (w : b.Walk x z) (r : b.Walk y z) (a : b.start x) (d : b.start y) : x=y := by
  generalize eq : b.time z = n
  induction n using Nat.strongRecOn generalizing z with
  | ind n ih =>
    rcases rewind w with e|⟨u,h,m,p⟩ <;> rcases rewind r with t|⟨v,k,l,q⟩
    · exact e.trans t.symm
    · exact False.elim ((b.step _ _ l q).2.1 (e ▸ a))
    · exact False.elim ((b.step _ _ m p).2.1 (t ▸ d))
    · have := b.unique _ _ m l (p.trans q.symm)
      subst v
      exact ih _ (by rw [← eq];exact (b.step _ _ m p).2.2) h k rfl

def Result (b : Net N H) (x : N) : H ⊕ N → Prop
  | .inl h => ∃ z, b.Walk x z ∧ ¬b.last z ∧ b.send z=.inl h
  | .inr z => b.Walk x z ∧ b.last z

theorem arrive (b : Net N H) (x : N) : ∃ u, b.Result x u := by
  generalize eq : b.limit-b.time x=n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases m : b.last x
    · exact ⟨.inr x,Walk.nil,m⟩
    cases e : b.send x with
    | inl h => exact ⟨.inl h,x,Walk.nil,m,e⟩
    | inr y =>
      have h := (b.step _ _ m e).2.2
      have := b.bound y
      obtain ⟨r,t⟩ := ih (b.limit-b.time y) (by omega) y rfl
      refine ⟨r,?_⟩
      cases r with
      | inl a =>
        obtain ⟨z,w,l,q⟩ := t
        exact ⟨z,Walk.cons m e w,l,q⟩
      | inr z => exact ⟨Walk.cons m e t.1,t.2⟩

theorem result_unique {u : H ⊕ N} (p : b.Result x u) (q : b.Result y u)
    (a : b.start x) (d : b.start y) : x=y := by
  cases u with
  | inl h =>
    obtain ⟨z,w,k,r⟩ := p
    obtain ⟨z',v,k',t⟩ := q
    have e := b.unique _ _ k k' (r.trans t.symm)
    subst z'
    exact once w v a d
  | inr z => exact once p.1 q.1 a d

theorem distribute (b : Net N H) :
    ∃ f : N → H ⊕ N,
      (∀ x y, b.start x → b.start y → f x=f y → x=y) ∧
      (∀ x h, f x=.inl h → ∃ z, b.Walk x z ∧ b.miss z h) ∧
      (∀ x y, f x=.inr y → b.Walk x y ∧ b.last y ∧
        ∀ i, b.param y i=b.param x i ∨ b.param y i+1=b.param x i) := by
  let f x := choose (arrive b x)
  have ok (x) : b.Result x (f x) := choose_spec (arrive b x)
  refine ⟨f,?_,?_,?_⟩
  · intro x y p q e
    exact result_unique (ok x) (by rw [e];exact ok y) p q
  · intro x h e
    have t := ok x
    rw [e] at t
    obtain ⟨z,w,k,r⟩ := t
    exact ⟨z,w,b.fail _ _ k r⟩
  · intro x y e
    have t := ok x
    rw [e] at t
    exact ⟨t.1,t.2,fun i => (falls t.1 i).2.imp_right (fun q => q.2.2)⟩

end Net
end
end Stage
#print axioms Stage.Net.distribute
