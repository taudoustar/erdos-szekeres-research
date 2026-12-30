import Std

/- A sign on the extreme pair determines every triple with that pair.
   It is only queried on pairs at distance at least two. -/
namespace UniformChord
abbrev Hue := Nat → Nat → Bool

def Merge (f : Hue) (l r : Nat) :=
  ∀ ⦃i j k h⦄, l ≤ i → i < j → j < k → k < h → h ≤ r →
    f i k = f j h → f i h = f i k

def Cut (f : Hue) (l t r : Nat) (b : Bool) :=
  ∀ ⦃i j⦄, l ≤ i → i < t → t < j → j ≤ r → f i j = b

structure Chain (f : Hue) (l r : Nat) (b : Bool) (L : List Nat) : Prop where
  once : L.Nodup
  inside : ∀ i ∈ L, l ≤ i ∧ i ≤ r
  sign : ∀ i ∈ L, ∀ j ∈ L, ∀ k ∈ L, i < j → j < k → f i k = b

def Short (f : Hue) (l r : Nat) (b : Bool) (a : Nat) :=
  ∀ ⦃L⦄, Chain f l r b L → L.length ≤ a

variable {f : Hue} {l r t i j k a d : Nat} {b : Bool} {X Y : List Nat}

theorem largest {p : Nat → Prop} (one : ∃ v, p v)
    (bound : ∀ v, p v → v ≤ a) :
    ∃ v, p v ∧ ∀ w, p w → w ≤ v := by
  induction a with
  | zero => obtain ⟨v, hv⟩ := one; exact ⟨v, hv, fun w hw => by have := bound w hw; omega⟩
  | succ a ih =>
    by_cases h : p (a+1)
    · exact ⟨a+1, h, bound⟩
    · apply ih
      intro w hw
      have hx := bound w hw
      have : w ≠ a+1 := fun e => h (e ▸ hw)
      omega

theorem pivot (m : Merge f l r) (big : l+1 < r) :
    ∃ t, l < t ∧ t < r ∧ Cut f l t r (f l r) := by
  let p := fun v => l < v ∧ v < r ∧ (v = l+1 ∨ f l v ≠ f l r)
  obtain ⟨v, ⟨vl, vr, vp⟩, mx⟩ := largest (p := p) (a := r)
    ⟨l+1, Nat.lt_succ_self _, big, Or.inl rfl⟩ (fun _ y => Nat.le_of_lt y.2.1)
  refine ⟨v, vl, vr, ?_⟩
  intro i j li iv vj jr
  apply Classical.byContradiction
  intro bad
  have nj : f l j ≠ f l r := by
    by_cases e : l = i
    · exact e.symm ▸ bad
    · have hl : l < i := by omega
      have nv : f l v ≠ f l r := vp.resolve_left (by omega)
      have eq : f l v = f i j := by
        rw [Bool.eq_not_of_ne nv, Bool.eq_not_of_ne bad]
      rw [m (Nat.le_refl _) hl iv vj jr eq]
      exact nv
  have : j ≠ r := fun e => nj (by rw [e])
  have z := mx j ⟨by omega, by omega, Or.inr nj⟩
  omega

theorem Chain.widen (h : Chain f l r b X) (u : i ≤ l) (v : r ≤ j) :
    Chain f i j b X :=
  ⟨h.once, fun k hk => by have := h.inside k hk; omega, h.sign⟩

theorem Short.restrict (h : Short f l r b a) (u : l ≤ i) (v : j ≤ r) :
    Short f i j b a := fun _ hc => h (hc.widen u v)

theorem Short.maximal (h : Short f l r b a) :
    ∃ X, Chain f l r b X ∧ Short f l r b X.length := by
  let p := fun n => ∃ L, Chain f l r b L ∧ L.length = n
  have first : p 0 := by
    refine ⟨[], ⟨by simp, by simp, by simp⟩, rfl⟩
  obtain ⟨n, ⟨L, hl, le⟩, mx⟩ := largest (p := p) (a := a) ⟨0, first⟩
    (by rintro _ ⟨Y, hy, rfl⟩; exact h hy)
  subst n
  exact ⟨L, hl, fun W hw => mx _ ⟨W, hw, rfl⟩⟩

theorem join (c : Cut f l t r b) (x : Chain f l t b X) (y : Chain f t r b Y)
    (lt : l < t) (tr : t < r) (agree : t ∈ X ↔ t ∈ Y)
    {Z : List Nat} (nd : Z.Nodup) (mem : ∀ i, i ∈ Z ↔ i ∈ X ∨ i ∈ Y) :
    Chain f l r b Z := by
  refine ⟨nd, ?_, ?_⟩
  · intro i hi
    rcases (mem _).mp hi with h|h
    · have := x.inside i h
      exact ⟨this.1, by omega⟩
    · have := y.inside i h
      exact ⟨by omega, this.2⟩
  · intro i hi j hj k hk ij jk
    have ax : ∀ a ∈ X, l ≤ a ∧ a ≤ t := x.inside
    have ay : ∀ a ∈ Y, t ≤ a ∧ a ≤ r := y.inside
    simp only [mem] at hi hj hk
    by_cases a : k ≤ t
    · have ix : i ∈ X := hi.resolve_right (fun h => by have := ay i h; omega)
      have jx : j ∈ X := hj.resolve_right (fun h => by have := ay j h; omega)
      rcases hk with hx|hy
      · exact x.sign i ix j jx k hx ij jk
      · have : k = t := by have := ay k hy; omega
        subst k
        exact x.sign i ix j jx t (agree.mpr hy) ij jk
    · by_cases e : t ≤ i
      · have ky : k ∈ Y := hk.resolve_left (fun h => by have := ax k h; omega)
        have jy : j ∈ Y := hj.resolve_left (fun h => by have := ax j h; omega)
        rcases hi with hx|hy
        · have : i = t := by have := ax i hx; omega
          subst i
          exact y.sign t (agree.mp hx) j jy k ky ij jk
        · exact y.sign i hy j jy k ky ij jk
      · have ix : i ∈ X := hi.resolve_right (fun h => by have := ay i h; omega)
        have ky : k ∈ Y := hk.resolve_left (fun h => by have := ax k h; omega)
        exact c (ax i ix).1 (by omega) (by omega) (ay k ky).2

theorem joinOff (c : Cut f l t r b) (lt : l < t) (tr : t < r)
    (x : Chain f l (t-1) b X) (y : Chain f (t+1) r b Y) :
    Chain f l r b (X ++ Y) := by
  have nx : t ∉ X := fun h => by have := x.inside t h; omega
  have ny : t ∉ Y := fun h => by have := y.inside t h; omega
  apply join c (x.widen (Nat.le_refl _) (by omega)) (y.widen (by omega) (Nat.le_refl _))
    lt tr (by simp [nx,ny]) _ (fun _ => List.mem_append)
  apply List.nodup_append.mpr
  refine ⟨x.once, y.once, ?_⟩
  intro i ix j jy
  have := x.inside i ix
  have := y.inside j jy
  omega

theorem joinOn (c : Cut f l t r b) (lt : l < t) (tr : t < r)
    (x : Chain f l t b X) (y : Chain f t r b Y) (tx : t ∈ X) (ty : t ∈ Y) :
    Chain f l r b (X ++ Y.erase t) := by
  apply join c x y lt tr (by simp [tx, ty])
  · refine List.nodup_append.mpr ⟨x.once, y.once.erase t, ?_⟩
    intro i ix j jy
    have : j ≠ t := fun e => y.once.not_mem_erase (e ▸ jy)
    have := x.inside i ix
    have := y.inside j (List.erase_subset jy)
    omega
  · intro a
    by_cases e : a = t
    · subst a; simp [tx]
    simp [List.mem_erase_of_ne e]

theorem upperOffL (lt : l < t) (h : Short f l (t-1) b a)
    (x : Chain f l t b X) (big : a < X.length) :
    t ∈ X ∧ X.length ≤ a + 1 := by
  have y : Chain f l (t-1) b (X.erase t) := by
    refine ⟨x.once.erase t, ?_, fun i hi j hj k hk =>
      x.sign i (List.erase_subset hi) j (List.erase_subset hj) k (List.erase_subset hk)⟩
    intro i hi
    have : i ≠ t := fun e => x.once.not_mem_erase (e ▸ hi)
    have := x.inside i (List.erase_subset hi)
    omega
  have m := h y
  by_cases tx : t ∈ X
  · rw [List.length_erase_of_mem tx] at m; exact ⟨tx, by omega⟩
  · rw [List.erase_of_not_mem tx] at m; omega

theorem upperOffR (h : Short f (t+1) r b a)
    (x : Chain f t r b X) (big : a < X.length) :
    t ∈ X ∧ X.length ≤ a + 1 := by
  have y : Chain f (t+1) r b (X.erase t) := by
    refine ⟨x.once.erase t, ?_, fun i hi j hj k hk =>
      x.sign i (List.erase_subset hi) j (List.erase_subset hj) k (List.erase_subset hk)⟩
    intro i hi
    have : i ≠ t := fun e => x.once.not_mem_erase (e ▸ hi)
    have := x.inside i (List.erase_subset hi)
    omega
  have m := h y
  by_cases tx : t ∈ X
  · rw [List.length_erase_of_mem tx] at m; exact ⟨tx, by omega⟩
  · rw [List.erase_of_not_mem tx] at m; omega

theorem split (c : Cut f l t r b) (lt : l < t) (tr : t < r)
    (h : Short f l r b a) :
    ∃ i u v, l ≤ i ∧ i < r ∧ Short f l i b u ∧ Short f (i+1) r b v ∧ u + v ≤ a := by
  obtain ⟨X, hx, x⟩ := (h.restrict (Nat.le_refl _) (show t-1 ≤ r by omega)).maximal
  obtain ⟨Y, hy, y⟩ := (h.restrict (show l ≤ t+1 by omega) (Nat.le_refl _)).maximal
  have sum := h (joinOff c lt tr hx hy)
  rw [List.length_append] at sum
  obtain ⟨S, hs, s⟩ := (h.restrict (Nat.le_refl _) (show t ≤ r by omega)).maximal
  obtain ⟨T, ht, u⟩ := (h.restrict (show l ≤ t by omega) (Nat.le_refl _)).maximal
  by_cases ok : S.length + Y.length ≤ a
  · exact ⟨t, _, _, by omega, tr, s, y, ok⟩
  have ⟨ts, ds⟩ := upperOffL lt x hs (by omega)
  have left : X.length + T.length ≤ a := by
    by_cases e : T.length ≤ Y.length
    · omega
    have ⟨tt, _⟩ := upperOffR y ht (by omega)
    have hj := h (joinOn c lt tr hs ht ts tt)
    rw [List.length_append, List.length_erase_of_mem tt] at hj
    omega
  have ht' : t-1+1 = t := by omega
  exact ⟨t-1, X.length, T.length, by omega, by omega, x, by rw [ht']; exact u, left⟩


theorem minOne (h : Short f l r b a) (le : l ≤ r) : 1 ≤ a := by
  have x : Chain f l r b [l] := by
    refine ⟨by simp, by simp [le], ?_⟩
    simp
  exact h x

theorem minTwo (h : Short f l r b a) (le : l < r) : 2 ≤ a := by
  have x : Chain f l r b [l,r] := by
    refine ⟨by simp [Nat.ne_of_lt le], ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      intro i e; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      intro i e j p k q ij jk; omega
  exact h x

theorem Merge.restrict (m : Merge f l r) (x : l ≤ i) (y : j ≤ r) : Merge f i j := by
  intro u v w z iu uv vw wz zj
  exact m (Nat.le_trans x iu) uv vw wz (Nat.le_trans zj y)

def Result (f : Hue) (l r : Nat) :=
  ∀ {b : Bool} {a d : Nat}, Short f l r b a → Short f l r (!b) d →
    (2 ≤ a ∨ 2 ≤ d) → 2*(r+1-l) ≤ a*d

theorem step (h : Short f l r b a) (g : Short f l r (!b) d)
    (c : Cut f l t r b) (lt : l < t) (tr : t < r)
    (ih : ∀ i, l ≤ i → i < r → Result f l i ∧ Result f (i+1) r) :
    2*(r+1-l) ≤ a*d := by
  obtain ⟨i,u,v,li,ir,x,y,uv⟩ := split c lt tr h
  have two := minTwo g (by omega)
  have u1 := (ih i li ir).1 x (g.restrict (Nat.le_refl _) (by omega)) (Or.inr two)
  have v1 := (ih i li ir).2 y (g.restrict (by omega) (Nat.le_refl _)) (Or.inr two)
  have q := Nat.mul_le_mul_right d uv
  rw [Nat.add_mul] at q
  omega

theorem estimate (m : Merge f l r) (lr : l ≤ r) : Result f l r := by
  suffices ∀ n, ∀ s t, t-s ≤ n → s ≤ t → Merge f s t → Result f s t from
    @this (r-l) l r (by omega) lr m
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s t st le h b a d x y two
    by_cases e : s = t
    · have xa := minOne x le
      have yd := minOne y le
      rcases two with u|v
      · have := Nat.mul_le_mul u yd; omega
      · have := Nat.mul_le_mul xa v; omega
    have ss : s < t := by omega
    by_cases small : s+1 = t
    · have := Nat.mul_le_mul (minTwo x ss) (minTwo y ss)
      omega
    have smaller : ∀ i, s ≤ i → i < t → Result f s i ∧ Result f (i+1) t := by
      intro i si it
      exact ⟨ih (i-s) (by omega) _ _ (by omega) si
                (h.restrict (Nat.le_refl _) (by omega)),
             ih (t-(i+1)) (by omega) _ _ (by omega) (by omega)
                (h.restrict (by omega) (Nat.le_refl _))⟩
    obtain ⟨k, sk, kt, c⟩ := pivot h (by omega)
    by_cases pos : f s t = b
    · rw [pos] at c
      exact step x y c sk kt smaller
    · rw [Bool.eq_not_of_ne pos] at c
      rw [Nat.mul_comm a d]
      exact step y (by simp; exact x) c sk kt smaller

theorem product_bound {n : Nat} (ne : 0 < n)
    (m : Merge f 0 (n-1)) (cu : Short f 0 (n-1) true a) (ca : Short f 0 (n-1) false d)
    (ha : 2 ≤ a) : 2*n ≤ a*d := by
  have hh := estimate m (by omega) cu ca (Or.inl ha)
  omega

#print axioms pivot
#print axioms split
#print axioms product_bound
end UniformChord
