import Std
/-!
# Distinct hull triangles for points with three positive runs
Lean 4.24, Std only. See 内点与凸包三角形.md.
Maps.fixed checks the two-sided choice of endpoint indices.
Board.space and Board.separate are the geometric inputs (8) and the
consequence of (6),(7) for the two interval limits in `5.
Board.range_z and Board.decrease verify the greedy lifted assignment.
Board.unique and Board.count prove injectivity and the binomial bound.
-/


namespace HullMatch

variable {a b c d k e i j n : Nat} {F G : Nat → Nat}

/-- Prefix and suffix maps on the two sides of a gap. -/
structure Maps (k e : Nat) (F G : Nat → Nat) : Prop where
  left : 0 < e
  fr : ∀ i, 0<i → i≤e → e<F i ∧ F i<k
  gr : ∀ j, e<j → j<k → 0<G j ∧ G j≤e
  fa : ∀ i j, 0<i → i≤j → j≤e → F j ≤ F i
  ga : ∀ i j, e<i → i≤j → j<k → G j ≤ G i

theorem Maps.fixed_after (M : Maps k e F G) (n a : Nat)
    (lo : 0<a) (hi : a≤e) (inc : a≤G (F a)) (fuel : e ≤ a+n) :
    ∃ x y, 0<x ∧ x≤e ∧ e<y ∧ y<k ∧ F x=y ∧ G y=x := by
  induction n generalizing a with
  | zero =>
    have f := M.fr a lo hi
    have g := M.gr (F a) f.1 f.2
    exact ⟨a,F a,lo,hi,f.1,f.2,rfl,by omega⟩
  | succ n ih =>
    have f := M.fr a lo hi
    have g := M.gr (F a) f.1 f.2
    by_cases eq : G (F a) = a
    · exact ⟨a,F a,lo,hi,f.1,f.2,rfl,eq⟩
    have f' := M.fr (G (F a)) g.1 g.2
    exact ih _ g.1 g.2 (M.ga _ _ f'.1 (M.fa _ _ lo inc g.2) f.2) (by omega)

theorem Maps.fixed (M : Maps k e F G) :
    ∃ x y, 0<x ∧ x≤e ∧ e<y ∧ y<k ∧ F x=y ∧ G y=x := by
  have f := M.fr 1 (by decide) M.left
  have g := M.gr _ f.1 f.2
  exact M.fixed_after e 1 (by decide) M.left g.1 (by omega)

/-- Columns use zero-based positions and positive hull indices. -/
structure Board (k : Nat) where
  len : Nat → Nat → Nat
  L : Nat → Nat → Nat → Nat
  R : Nat → Nat → Nat → Nat
  limits : ∀ a b i, i < len a b →
    0 < L a b i ∧ L a b i ≤ a ∧ a < b ∧ b ≤ R a b i ∧ R a b i < k
  space : ∀ a b i j, i≤j → j < len a b →
    R a b j + (j-i) + 2 ≤ k + L a b i
  separate : ∀ a b c i j, i < len a b → j < len b c →
    c ≤ R a b i ∨ L b c j ≤ a

namespace Board
variable (D : Board k)

def z (a b : Nat) : Nat → Nat
  | 0 => k + D.L a b 0 - 1
  | i+1 => min (k + D.L a b (i+1) - 1) (z a b i - 1)

theorem lower (ij : i≤j) (hj : j < D.len a b) :
    D.R a b j + (j-i) < D.z a b i := by
  induction i with
  | zero =>
    have p := D.space a b 0 j ij hj
    rw [z]
    omega
  | succ i ih =>
    have p := D.space a b (i+1) j ij hj
    have q := ih (by omega)
    rw [z, Nat.min_def]
    split <;> omega

theorem range_z (h : i < D.len a b) :
    D.R a b i < D.z a b i ∧ D.z a b i < k + D.L a b i := by
  have u := D.lower (i:=i) (Nat.le_refl i) h
  have v := D.limits a b i h
  constructor
  · omega
  · cases i with
    | zero => rw [z]; omega
    | succ i => rw [z, Nat.min_def]; split <;> omega

theorem decrease (ij : i<j) (hj : j < D.len a b) : D.z a b j < D.z a b i := by
  induction j with
  | zero => omega
  | succ j ih =>
    have p := D.range_z (i:=j) (a:=a) (b:=b) (by omega)
    have q : D.z a b j ≤ D.z a b i := by
      by_cases e : i=j
      · rw [e]; exact Nat.le_refl _
      exact Nat.le_of_lt (ih (by omega) (by omega))
    rw [z, Nat.min_def]
    split <;> omega

abbrev Triple := Nat × Nat × Nat

def triangle (a b i : Nat) : Triple :=
  if D.z a b i < k then (a,b,D.z a b i) else (D.z a b i-k,a,b)

theorem ordered (h : i < D.len a b) :
    let t := D.triangle a b i
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < k := by
  have p := D.range_z h
  have q := D.limits a b i h
  simp only [triangle]
  split <;> simp only <;> omega

theorem unique (h : i < D.len a b) (g : j < D.len c d)
    (eq : D.triangle a b i = D.triangle c d j) :
    a=c ∧ b=d ∧ i=j := by
  have p := D.range_z h
  have q := D.range_z g
  have inj : ∀ {a b i j}, i < D.len a b → j < D.len a b →
      D.z a b i = D.z a b j → i=j := by
    intro x y s t hs ht e
    rcases Nat.lt_trichotomy s t with lt|et|gt
    · have w := D.decrease lt ht
      omega
    · exact et
    · have w := D.decrease gt hs
      omega
  unfold triangle at eq
  split at eq <;> split at eq <;> simp only [Prod.mk.injEq] at eq
  · obtain ⟨rfl,rfl,v⟩ := eq
    exact ⟨rfl,rfl,inj h g v⟩
  · obtain ⟨_,rfl,_⟩ := eq
    have v := D.separate _ _ _ _ _ h g
    omega
  · obtain ⟨_,rfl,_⟩ := eq
    have v := D.separate _ _ _ _ _ g h
    omega
  · obtain ⟨v,rfl,rfl⟩ := eq
    exact ⟨rfl,rfl,inj h g (by omega)⟩

end Board
end HullMatch


namespace HullMatch
namespace Board

def pairs : Nat → List (Nat × Nat)
  | 0 => []
  | k+1 => pairs k ++ (List.range k).map (fun i => (i,k))

def triples : Nat → List Triple
  | 0 => []
  | k+1 => triples k ++ (pairs k).map (fun x => (x.1,x.2,k))

variable {a b i j c k : Nat}

theorem in_pairs (ab : a<b) (bk : b<k) : (a,b) ∈ pairs k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [pairs,List.mem_append]
    by_cases e : b=k
    · subst b; exact .inr (List.mem_map.mpr ⟨a,List.mem_range.mpr ab,rfl⟩)
    · exact .inl (ih (by omega))

theorem in_triples (ab : a<b) (bc : b<c) (ck : c<k) : (a,b,c) ∈ triples k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [triples,List.mem_append]
    by_cases e : c=k
    · subst c; exact .inr (List.mem_map.mpr ⟨(a,b),in_pairs ab bc,rfl⟩)
    · exact .inl (ih (by omega))

theorem pair_count (k : Nat) : 2*(pairs k).length = k*(k-1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pairs,List.length_append,List.length_map,List.length_range]
    cases k with
    | zero => rfl
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at *
      omega

theorem triangle_count (k : Nat) : 6*(triples k).length = k*(k-1)*(k-2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have q := pair_count k
    simp only [triples,List.length_append,List.length_map]
    match k with
    | 0 | 1 => rfl
    | n+2 =>
      have h : n+2+1-2=n+1 := by omega
      have hs : n+2-1=n+1 := by omega
      rw [Nat.add_sub_cancel,h]
      rw [hs,Nat.add_sub_cancel] at ih
      rw [hs] at q
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_succ] at *
      omega

def Good (D : Board k) (p : Triple) := p.2.2 < D.len p.1 p.2.1
def image (D : Board k) (p : Triple) := D.triangle p.1 p.2.1 p.2.2

theorem image_len (D : Board k) (S T : List Triple) (nd : S.Nodup)
    (good : ∀ p ∈ S, D.Good p) (sub : ∀ p ∈ S, D.image p ∈ T) :
    S.length ≤ T.length := by
  induction S generalizing T with
  | nil => simp
  | cons p S ih =>
    have h := good p (by simp)
    have m := sub p (by simp)
    obtain ⟨ne,ns⟩ := List.nodup_cons.mp nd
    have G : ∀ q ∈ S, D.Good q := fun q hq => good q (by simp [hq])
    have dl : ∀ q ∈ S, D.image q ∈ T.erase (D.image p) := by
      intro q hq
      have t : D.image q ≠ D.image p := by
        intro e
        obtain ⟨a,b,c⟩ := D.unique (G q hq) h e
        have eq : q=p := Prod.ext a (Prod.ext b c)
        exact ne (eq ▸ hq)
      exact (List.mem_erase_of_ne t).mpr (sub _ (by simp [hq]))
    have q := ih _ ns G dl
    rw [List.length_erase_of_mem m] at q
    rw [List.length_cons]
    cases T with
    | nil => simp at m
    | cons t T => simp at q; simp; omega

theorem count (D : Board k) (S : List Triple) (nd : S.Nodup) (good : ∀ p ∈ S, D.Good p) :
    6*S.length ≤ k*(k-1)*(k-2) := by
  have sub : ∀ p ∈ S, D.image p ∈ triples k := by
    intro p hp
    have q := D.ordered (good p hp)
    exact in_triples q.1 q.2.1 q.2.2
  have t := D.image_len S (triples k) nd good sub
  rw [← triangle_count]
  exact Nat.mul_le_mul_left 6 t

end Board

#print axioms Maps.fixed
#print axioms Board.range_z
#print axioms Board.unique
#print axioms Board.count
end HullMatch

