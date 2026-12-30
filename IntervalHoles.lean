import Adjacent
import Weave

/-!
# Local bounds in a triangular array
Two human-facing labels (i,j) and (r,r) correspond to the interval [i,j]
and a possible place to change color. Coordinates in this file start at 0.
-/
namespace Nearby.Panel
noncomputable section
open Classical
variable {b : Panel} {m : Nat}

def Meets (D : List Nat) (a : Tag) := ∃ i ∈ D, a.1 ≤ i ∧ i ≤ a.2

theorem expand {D : List Nat} {a x : Tag} (p : Meets D a)
    (l : x.1 ≤ a.1) (r : a.2 ≤ x.2) : Meets D x := by
  obtain ⟨i,u,h,k⟩ := p
  exact ⟨i,u,by omega,by omega⟩

def paint (b : Panel) (m : Nat) (D : List Nat) : Panel where
  live a := Valid m a ∧ (if Meets D a then b.live a else a.1 < a.2)
  edge a x k :=
    (Meets D a → Meets D x → b.edge a x k) ∧
    (k = false → Meets D x → Meets D a) ∧
    (k = true → Meets D a → Meets D x)
  rule := by
    intro a x p q ne
    by_cases e : Meets D a <;> by_cases f : Meets D x
    · simpa [e,f] using b.rule a x (by simpa [e] using p.2) (by simpa [f] using q.2) ne
    · have h : ¬(x.1 ≤ a.1 ∧ a.2 ≤ x.2) := fun t => f (expand e t.1 t.2)
      simp [e,f];omega
    · have h : ¬(a.1 ≤ x.1 ∧ x.2 ≤ a.2) := fun t => e (expand f t.1 t.2)
      simp [e,f];omega
    · have h : a.1 ≠ x.1 ∨ a.2 ≠ x.2 := by
        by_cases h : a.1 = x.1
        · exact .inr (fun t => ne (Prod.ext h t))
        · exact .inl h
      simp [e,f];omega

variable {D : List Nat} {v : Nat → Tag} {c : Nat → Bool}

theorem in_region (p : (b.paint m D).Path m v c) (r : Nat) (h : r<m) :
    Meets D (v r) := by
  have strict (i : Nat) (hi : i<m) (a : ¬ Meets D (v i)) : (v i).1 < (v i).2 := by
    have d := (p.live i hi).2
    simpa [a] using d
  have left (i : Nat) (hi : i<m) (a : ¬ Meets D (v i)) : (v i).1 = i := by
    induction i with
    | zero => exact p.ends.1
    | succ i ih =>
      obtain ⟨e,s⟩ := p.step i hi
      cases w : c i with
      | false => rw [w] at s;exact s.2.2.2.2.2
      | true =>
        have d : ¬ Meets D (v i) := fun z => a (e.2.2 w z)
        have h₁ := strict i (by omega) d
        have h₂ := ih (by omega) d
        rw [w] at s
        have h₃ : (v i).2 = i := s.2.2.2.2.1
        omega
  have bound : r+(m-r) ≥ m := by omega
  generalize m-r=n at bound
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    apply Classical.byContradiction
    intro a
    have u := left r h a
    have w := strict r h a
    by_cases hr : r+1<m
    · obtain ⟨e,s⟩ := p.step r hr
      cases t : c r with
      | true =>
        rw [t] at s
        have : (v r).2 = r := s.2.2.2.2.1
        omega
      | false =>
        exact False.elim (a (e.2.1 t (ih (r+1) hr (by omega))))
    · have := p.ends.2.1
      rw [show m-1 = r by omega] at this;omega

theorem pull_back (p : (b.paint m D).Path m v c) : b.Path m v c := by
  refine ⟨?_,p.different,?_,p.mono,p.ends⟩
  · intro i h
    simpa [in_region p i h] using (p.live i h).2
  · intro i h
    obtain ⟨e,s⟩ := p.step i h
    exact ⟨e.1 (in_region p i (by omega)) (in_region p _ h),s⟩

def body : Nat → List Tag
  | 0 => []
  | n+1 => body n ++ (List.range n).map (fun i => (i,n))

theorem mem_body {x : Tag} : x ∈ body m ↔ x.1 < x.2 ∧ x.2 < m := by
  induction m with
  | zero => simp [body]
  | succ m ih =>
    rw [body,List.mem_append,ih]
    constructor
    · rintro (h|h)
      · omega
      · obtain ⟨i,w,rfl⟩ := List.mem_map.mp h
        have := List.mem_range.mp w
        dsimp only;omega
    intro h
    by_cases a : x.2 = m
    · exact .inr (List.mem_map.mpr ⟨x.1,List.mem_range.mpr (by omega),Prod.ext rfl a.symm⟩)
    · exact .inl (by omega)

theorem body_nd (n : Nat) : (body n).Nodup := by
  induction n with
  | zero => simp [body]
  | succ n ih =>
    rw [body,List.nodup_append]
    refine ⟨ih,?_,?_⟩
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h t => h (congrArg Prod.fst t)) List.nodup_range
    intro u h v j e
    have := (mem_body.mp h).2
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp j
    rw [e] at this;dsimp at this;omega

theorem body_length (n : Nat) : (body n).length = n*(n-1)/2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [body,List.length_append,List.length_map,List.length_range,ih,Nat.add_sub_cancel]
    have a : (n+1)*n=n*(n-1)+2*n := by
      cases n with
      | zero => rfl
      | succ n => rw [Nat.add_sub_cancel];grind
    rw [a];omega

def spots (m : Nat) (D : List Nat) := body m ++ D.map (fun i => (i,i))

theorem spots_nd (m : Nat) (nd : D.Nodup) : (spots m D).Nodup := by
  rw [spots,List.nodup_append]
  refine ⟨body_nd _,?_,?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h t => h (congrArg Prod.fst t)) nd
  intro u h v j e
  have := (mem_body.mp h).1
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp j
  rw [e] at this;dsimp at this;omega

theorem spots_mem {x : Tag} : x ∈ spots m D ↔
    (x.1 < x.2 ∧ x.2 < m) ∨ (x.1=x.2 ∧ x.1∈D) := by
  rw [spots,List.mem_append,mem_body]
  apply or_congr_right
  constructor
  · intro h
    obtain ⟨i,w,rfl⟩ := List.mem_map.mp h
    exact ⟨rfl,w⟩
  rintro ⟨a,j⟩
  exact List.mem_map.mpr ⟨x.1,j,Prod.ext rfl a⟩

theorem spots_valid (dv : ∀ i ∈ D,i<m) {x : Tag} (hx : x∈spots m D) : Valid m x := by
  rcases spots_mem.mp hx with y|⟨e,h⟩
  · unfold Valid;omega
  · have := dv _ h
    unfold Valid;omega

def holes (b : Panel) (m : Nat) (D : List Nat) :=
  (spots m D).filter (fun x => decide (Meets D x ∧ ¬ b.live x))

theorem holes_mem {x : Tag} (dv : ∀ i ∈ D,i<m) :
    x ∈ b.holes m D ↔ Valid m x ∧ Meets D x ∧ ¬ b.live x := by
  rw [holes,List.mem_filter,decide_eq_true_iff]
  constructor
  · rintro ⟨p,q⟩;exact ⟨spots_valid dv p,q⟩
  rintro ⟨⟨u,w⟩,⟨i,a,y,z⟩,h⟩
  refine ⟨spots_mem.mpr ?_,⟨i,a,y,z⟩,h⟩
  by_cases e : x.1 = x.2
  · exact .inr ⟨e,by rwa [show x.1 = i by omega]⟩
  exact .inl (by omega)

def Good (b : Panel) (m : Nat) (D : List Nat) (v : Nat → Tag) (c : Nat → Bool) :=
  b.Path m v c ∧ ∀ i, i<m → Valid m (v i) ∧ Meets D (v i)

theorem sublen {α : Type} [DecidableEq α] {X Y : List α} (h : X.Nodup) (sub : X ⊆ Y) :
    X.length ≤ Y.length := by
  induction X generalizing Y with
  | nil => simp
  | cons x X ih =>
    have m := sub (a:=x) (by simp)
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    have q : X ⊆ Y.erase x := by
      intro u hu
      have t : u ≠ x := fun a => ne (a ▸ hu)
      exact (List.mem_erase_of_ne t).mpr (sub (List.mem_cons_of_mem _ hu))
    have r := ih nd q
    rw [List.length_erase_of_mem m] at r
    rw [List.length_cons]
    cases Y with
    | nil => simp at m
    | cons y Y => simp at r; simp; omega

theorem local_route (b : Panel) (hm : 2≤m) (nd : D.Nodup) (dv : ∀ i ∈ D,i<m)
    (avoid : List Tag) (few : (b.holes m D).length + avoid.length < D.length) :
    ∃ v c, b.Good m D v c ∧ ∀ i, i<m → v i ∉ avoid := by
  let K := (spots m D).filter (fun x => !decide (Meets D x ∧ ¬ b.live x))
  have nd' : K.Nodup := (spots_nd m nd).filter _
  have size : K.length + (b.holes m D).length = m*(m-1)/2 + D.length := by
    rw [Nat.add_comm,show m*(m-1)/2+D.length=(spots m D).length by
      simp [spots,body_length]]
    exact (List.length_append.symm.trans (List.filter_append_perm (fun x => decide (Meets D x ∧ ¬ b.live x)) (spots m D)).length_eq)
  let L := K.filter (fun x => !decide (x∈avoid))
  have d : L.Nodup := nd'.filter _
  have sub : ∀ x ∈ L, x∈K := fun _ y => (List.mem_filter.mp y).1
  have valid : ∀ x∈L,Valid m x := fun x y => spots_valid dv (List.mem_filter.mp (sub x y)).1
  have live : ∀ x∈L,(b.paint m D).live x := by
    intro x h
    refine ⟨valid x h,?_⟩
    have y := List.mem_filter.mp (sub x h)
    have e : ¬ (Meets D x ∧ ¬ b.live x) := by
      intro t
      have := y.2
      rw [decide_eq_true t] at this
      contradiction
    split
    next p => exact Classical.byContradiction (fun a => e ⟨p,a⟩)
    next p =>
      rcases spots_mem.mp y.1 with a|⟨u,w⟩
      · exact a.1
      · exact False.elim (p ⟨_,w,Nat.le_refl _,by omega⟩)
  let A := K.filter (fun x => decide (x∈avoid))
  have small : A.length ≤ avoid.length :=
    sublen (X:=A) (nd'.filter _) (fun {_} h => of_decide_eq_true (List.mem_filter.mp h).2)
  have part : A.length + L.length = K.length := by
    rw [← List.length_append]; exact (List.filter_append_perm (fun x => decide (x∈avoid)) K).length_eq
  let P := (b.paint m D).restrict L live
  obtain ⟨v,c,p⟩ := nearby (b:=P) (L:=L) hm d valid (fun _ h => h) (by omega)
  have h : (b.paint m D).Path m v c :=
    ⟨fun j t => live _ (p.live j t),p.different,p.step,p.mono,p.ends⟩
  exact ⟨v,c,⟨pull_back h,fun i hi => ⟨valid _ (p.live i hi),in_region h i hi⟩⟩,
    fun i hi => by simpa using (List.mem_filter.mp (p.live i hi : v i ∈ L)).2⟩

/-- A monotone coloring of the boundary rectangle, with blue-red paths
excluded on each pair of endpoints of a full path. -/
structure Boundary (b : Panel) (m : Nat) where
  rank : Tag → Nat
  red : ∀ x y, b.live x → b.live y → x.1 < y.1 → b.edge x y false → rank y < rank x
  blue : ∀ x y, b.live x → b.live y → x.2 < y.2 → b.edge x y true → rank x < rank y
  clear : ∀ v c, b.Path m v c → ∀ z, b.live z →
    (v 0).2 < z.2 → z.1 < (v (m-1)).1 →
    b.edge (v 0) z true → b.edge z (v (m-1)) false → False

def LinkEnds (b : Panel) (m : Nat) (x y : Tag) :=
  b.live x ∧ b.live y ∧ x.1=0 ∧ y.2=m-1 ∧ x.2<m-1 ∧ 0<y.1 ∧
  ∀ z, b.live z → x.2<z.2 → z.1<y.1 →
    b.edge x z true → b.edge z y false → False

variable {x y u w : Tag}

theorem direct (a : b.LinkEnds m x y) (d : b.LinkEnds m u w)
    (e : x.2 < u.2) (f : y.1 < w.1) : False := by
  rcases a with ⟨ax,ay,x₀,y₁,_,y₀,k⟩
  rcases d with ⟨au,aw,u₀,w₁,u₁,_,l⟩
  have xu : b.edge x u true := by
    have h := b.rule x u ax au (by intro z;rw [z] at e;omega)
    rcases h with h|h|h|h <;> first | exact h.2 | omega
  have yw : b.edge y w false := by
    have h := b.rule y w ay aw (by intro z;rw [z] at f;omega)
    rcases h with h|h|h|h <;> first | exact h.2 | omega
  have h := b.rule u y au ay (by intro z;rw [z] at u₀;omega)
  rcases h with h|h|h|h
  · exact k u au e h.1 xu h.2
  · exact l y ay h.1 f h.2 yw
  · omega
  · omega

theorem reverse_ends (s : b.Boundary m) (a : b.LinkEnds m x y) (d : b.LinkEnds m u w)
    (e : x.2 < u.2) (f : w.1 < y.1) : False := by
  rcases a with ⟨ax,ay,x₀,y₁,_,y₀,k⟩
  rcases d with ⟨au,aw,u₀,w₁,u₁,w₀,_⟩
  have xu : b.edge x u true := by
    have h := b.rule x u ax au (by intro z;rw [z] at e;omega)
    rcases h with h|h|h|h <;> first | exact h.2 | omega
  have wy : b.edge w y false := by
    have h := b.rule w y aw ay (by intro z;rw [z] at f;omega)
    rcases h with h|h|h|h <;> first | exact h.2 | omega
  have h := s.blue _ _ ax au e xu
  have i := s.red _ _ aw ay f wy
  have j : s.rank u < s.rank y := by
    rcases b.rule u y au ay (by intro z;rw [z] at u₀;omega) with g|g|g|g
    · exact False.elim (k u au e g.1 xu g.2)
    · exact s.blue _ _ au ay g.1 g.2
    · omega
    · omega
  rcases b.rule x w ax aw (by intro z;rw [z] at x₀;omega) with g|g|g|g
  · have := s.red _ _ ax aw g.1 g.2;omega
  · exact k w aw g.1 f g.2 wy
  · omega
  · omega

theorem intersect (s : b.Boundary m) (a : b.LinkEnds m x y) (d : b.LinkEnds m u w) :
    x=u ∨ y=w := by
  have x₀ := a.2.2.1
  have u₀ := d.2.2.1
  have y₁ := a.2.2.2.1
  have w₁ := d.2.2.2.1
  rcases Nat.lt_trichotomy x.2 u.2 with h|h|h
  · rcases Nat.lt_trichotomy y.1 w.1 with f|f|f
    · exact False.elim (direct a d h f)
    · exact .inr (Prod.ext f (by omega))
    · exact False.elim (reverse_ends s a d h f)
  · exact .inl (Prod.ext (by omega) h)
  · rcases Nat.lt_trichotomy w.1 y.1 with f|f|f
    · exact False.elim (direct d a h f)
    · exact .inr (Prod.ext f.symm (by omega))
    · exact False.elim (reverse_ends s d a h f)

theorem covered (s : b.Boundary m) :
    ∃ z, ∀ x y, b.LinkEnds m x y → x=z ∨ y=z := by
  by_cases t : ∃ x y, b.LinkEnds m x y
  · obtain ⟨x,y,p⟩ := t
    by_cases r : ∀ u w, b.LinkEnds m u w → u=x
    · exact ⟨x,fun u w h => .inl (r u w h)⟩
    simp only [not_forall] at r
    obtain ⟨u,w,q,ne⟩ := r
    have f := (intersect s q p).resolve_left ne
    subst w
    refine ⟨y,?_⟩
    intro a d e
    have e₁ := intersect s e p
    have e₂ := intersect s e q
    by_cases h : d=y
    · exact .inr h
    · exact False.elim (ne ((e₂.resolve_right h).symm.trans (e₁.resolve_right h)))
  · exact ⟨(0,0),fun x y h => False.elim (t ⟨x,y,h⟩)⟩

theorem hit (s : b.Boundary m) (hm : 2≤m) :
    ∃ z, ∀ D v c, b.Good m D v c → ∃ i, i<m ∧ v i=z := by
  let o : Tag := (0,m-1)
  have link (D v c) (p : b.Good m D v c) (a : v 0 ≠ o) (e : v (m-1) ≠ o) :
      b.LinkEnds m (v 0) (v (m-1)) := by
    have h := p.1.ends
    have q := (p.2 0 (by omega)).1.2
    refine ⟨p.1.live 0 (by omega),p.1.live _ (by omega),h.1,h.2.1,?_,?_,s.clear v c p.1⟩
    · have ne : (v 0).2 ≠ m-1 := fun t => a (Prod.ext h.1 t)
      omega
    · have ne : (v (m-1)).1 ≠ 0 := fun t => e (Prod.ext t h.2.1)
      omega
  by_cases corner : b.live o
  · refine ⟨o,?_⟩
    intro D v c p
    by_cases a : v 0 = o
    · exact ⟨0,by omega,a⟩
    by_cases e : v (m-1)=o
    · exact ⟨m-1,by omega,e⟩
    obtain ⟨ax,ay,x₀,y₁,l,r,k⟩ := link D v c p a e
    have xo : b.edge (v 0) o true := by
      rcases b.rule _ _ ax corner a with g|g|g|g <;> first |exact g.2 |unfold o at *;dsimp only at *;omega
    have oy : b.edge o (v (m-1)) false := by
      rcases b.rule _ _ corner ay (Ne.symm e) with g|g|g|g <;> first |exact g.2 |unfold o at *;dsimp only at *;omega
    exact False.elim (k o corner l r xo oy)
  obtain ⟨z,w⟩ := covered s
  refine ⟨z,?_⟩
  intro D v c p
  have bad (i : Nat) (hi : i<m) (e : v i=o) : False := corner (e ▸ p.1.live i hi)
  rcases w _ _ (link D v c p (bad _ (by omega)) (bad _ (by omega))) with a|a
  · exact ⟨0,by omega,a⟩
  · exact ⟨m-1,by omega,a⟩

theorem interval_bound (s : b.Boundary m) (hm : 2≤m)
    (nd : D.Nodup) (dv : ∀ i ∈ D,i<m) :
    D.length ≤ (b.holes m D).length + 1 := by
  apply Nat.le_of_not_lt
  intro f
  obtain ⟨z,p⟩ := hit s hm
  obtain ⟨v,c,h,w⟩ := local_route b hm nd dv [z] f
  obtain ⟨i,j,k⟩ := p _ _ _ h
  exact w i j (by simp [k])

def domain (m : Nat) : List Tag := (m,0) :: spots m (List.range m)

theorem domain_mem (_hm : 2≤m) {x : Tag} : x ∈ domain m ↔ x=(m,0) ∨ Valid m x := by
  simp only [domain,List.mem_cons,spots_mem,List.mem_range,Valid]
  apply or_congr_right
  omega

theorem domain_nd (hm : 2≤m) : (domain m).Nodup := by
  refine List.nodup_cons.mpr ⟨?_,spots_nd m List.nodup_range⟩
  simp only [spots_mem,List.mem_range]
  omega

def Room (b : Panel) (m : Nat) (x y : Tag) :=
  x.1≠x.2 ∨ y=(m,0) ∨ (Valid m y ∧ ¬b.live y ∧ y.1≤x.1 ∧ x.1≤y.2)

theorem hall (s : b.Boundary m) (hm : 2≤m) :
    Weave.Hall (b.Room m) (domain m) (domain m) := by
  intro A B ha hb ax byy bad
  cases A with
  | nil => simpa using Weave.sublen hb byy
  | cons a A =>
    have ne : a∈a::A := List.mem_cons_self
    cases B with
    | nil => simpa using Weave.sublen ha ax
    | cons f B =>
      have diag (x) (hx : x∈a::A) : x.1=x.2 := by
        exact Classical.byContradiction (fun d => bad x hx f List.mem_cons_self (.inl d))
      have noextra : (m,0) ∉ f::B := fun h => bad a ne _ h (.inr (.inl rfl))
      let D := (a::A).map Prod.fst
      have distinct : D.Nodup := by
        apply Weave.nodupImage ha
        intro i w j z e
        exact Prod.ext e (by rw [← diag i w,← diag j z,e])
      have dv (i) (hi : i ∈ D) : i<m := by
        obtain ⟨x,y,rfl⟩ := List.mem_map.mp hi
        have := diag x y
        rcases (domain_mem hm).mp (ax y) with t|t
        · rw [t] at this;dsimp only at this;omega
        exact Nat.lt_of_le_of_lt t.1 t.2
      have count := interval_bound s hm distinct dv
      have nodup : ((m,0) :: (b.holes m D ++ (f::B))).Nodup := by
        apply List.nodup_cons.mpr
        constructor
        · intro u
          rcases List.mem_append.mp u with h|h
          · have := ((holes_mem dv).mp h).1.1
            dsimp only at this;omega
          exact noextra h
        refine List.nodup_append.mpr ⟨(spots_nd m distinct).filter _,hb,?_⟩
        intro y h w p e
        subst w
        obtain ⟨valid,⟨r,rD,u,v⟩,absent⟩ := (holes_mem dv).mp h
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp rD
        exact bad x hx y p (.inr (.inr ⟨valid,absent,u,v⟩))
      have sub : (m,0) :: (b.holes m D ++ (f::B)) ⊆ domain m := by
        intro x w
        rcases List.mem_cons.mp w with rfl|w
        · exact (domain_mem hm).mpr (.inl rfl)
        rcases List.mem_append.mp w with y|y
        · exact (domain_mem hm).mpr (.inr ((holes_mem dv).mp y).1)
        exact byy y
      have bound := Weave.sublen nodup sub
      have eq : D.length = (a::A).length := List.length_map _
      rw [List.length_cons,List.length_append] at bound
      omega

theorem interval_matching (s : b.Boundary m) (hm : 2≤m) :
    ∃ f : Nat → Tag,
      (∀ i, i<m → ∀ j, j<m → f i=f j → i=j) ∧
      ∀ i, i<m → f i=(m,0) ∨
        (Valid m (f i) ∧ ¬ b.live (f i) ∧ (f i).1 ≤ i ∧ i ≤ (f i).2) := by
  obtain ⟨f,inj,h⟩ := Weave.matching (domain_nd hm) (domain_nd hm) rfl (hall s hm)
  have good (i) (e : i<m) : (i,i)∈domain m :=
    (domain_mem hm).mpr (.inr ⟨Nat.le_refl _,e⟩)
  refine ⟨fun i => f (i,i),?_,?_⟩
  · intro i u j v e
    exact congrArg Prod.fst (inj _ (good i u) _ (good j v) e)
  intro i u
  exact (h _ (good i u)).2.resolve_left (fun ne => ne rfl)

end
end Nearby.Panel

#print axioms Nearby.Panel.local_route
#print axioms Nearby.Panel.interval_bound
#print axioms Nearby.Panel.interval_matching
