import Semicircle
import StrongArcs
/-!
  Deleting the last column in an outward arc, and applying the
  two-window bound after trimming.  Only Lean Std and the local notes.
-/
namespace CommonSide
open List
abbrev Labels := List Nat
abbrev Up (u : Labels) := u.Pairwise (· < ·)
abbrev Down (u : Labels) := u.Pairwise (· > ·)
variable {u v w z : Labels} {a b r t x y : Nat}

/-- Join subsequences at their unique copy of a label. -/
theorem splice (h : u.Nodup) (q : w ++ [x] <+ u) (p : x::v <+ u) :
    w ++ x::v <+ u := by
  induction u generalizing w with
  | nil => simp at p
  | cons i l ih =>
    obtain ⟨hx,hl⟩ := nodup_cons.mp h
    cases w with
    | nil => exact p
    | cons j m =>
      have same : i ≠ x := by
        intro e
        rcases sublist_cons_iff.mp q with q | ⟨k,eq,hk⟩
        · apply hx
          exact q.subset (by simp [e])
        · simp at eq
          obtain ⟨_,rfl⟩ := eq
          apply hx
          exact hk.subset (by simp [e])
      have p' : x :: v <+ l := by
        rcases sublist_cons_iff.mp p with e | ⟨k,eq,_⟩
        · exact e
        · simp at eq
          exact (same eq.1.symm).elim
      rcases sublist_cons_iff.mp q with q | ⟨k,eq,hk⟩
      · exact (ih hl q p').cons i
      · simp at eq
        obtain ⟨rfl,rfl⟩ := eq
        exact (ih hl hk p').cons₂ _

structure Best (u : Labels) (a : Nat) : Prop where
  limit : ∀ w : Labels, w <+ u → Up w → w.length ≤ a
  witness : ∃ w : Labels, w <+ u ∧ Up w ∧ w.length = a

def Tip (u : Labels) (a x : Nat) : Prop :=
  ∃ w : Labels, w ++ [x] <+ u ∧ Up (w ++ [x]) ∧ w.length + 1 = a

open Classical in
noncomputable def pick (u : Labels) (a x : Nat) : Bool := decide (Tip u a x)

noncomputable def lastCol (u : Labels) (a : Nat) := u.filter (pick u a)
noncomputable def rest (u : Labels) (a : Nat) := u.filter (fun x => !pick u a x)

theorem memCol : x ∈ lastCol u a ↔ Tip u a x := by
  simp only [lastCol,mem_filter,pick,decide_eq_true_eq,and_iff_right_iff_imp]
  rintro ⟨w,s,_,_⟩
  exact s.subset (by simp)

theorem splitLength : (lastCol u a).length + (rest u a).length = u.length := by
  unfold lastCol rest
  generalize pick u a = p
  induction u with
  | nil => rfl
  | cons i l ih =>
    cases e : p i <;> simp [filter,e] <;> omega

theorem descending (h : u.Nodup) (B : Best u a) : Down (lastCol u a) := by
  refine pairwise_iff_forall_sublist.mpr ?_
  intro x y s
  have k := s.trans (show lastCol u a <+ u from filter_sublist)
  have ne : x ≠ y := by simpa using h.sublist k
  obtain ⟨w,q,g,e⟩ := memCol.mp (s.subset (show x ∈ [x,y] by simp))
  have f := splice h q k
  apply Classical.byContradiction
  intro bad
  have lt : x < y := by omega
  have l := pairwise_append.mp g
  have big : Up (w ++ [x,y]) := by
    refine pairwise_append.mpr ⟨l.1,by simp [lt],?_⟩
    intro i hi j hj
    have := l.2.2 i hi x (by simp)
    simp at hj
    omega
  have := B.limit _ f big
  simp at this
  omega

theorem endpoint (p : 0 < a) (s : w <+ u) (g : Up w) (e : w.length = a) :
    ∃ x, x ∈ w ∧ x ∈ lastCol u a := by
  rcases eq_nil_or_concat w with f | ⟨l,x,f⟩
  · simp [f] at e
    omega
  rw [concat_eq_append] at f
  subst w
  exact ⟨x, by simp, memCol.mpr ⟨l,s,g,by simpa using e⟩⟩

theorem dropLast (p : 0 < a) (B : Best u a) :
    ∀ w : Labels, w <+ rest u a → Up w → w.length < a := by
  intro w hw g
  have j := hw.trans (show rest u a <+ u from filter_sublist)
  have le := B.limit w j g
  by_cases eq : w.length = a
  · obtain ⟨x,xw,xk⟩ := endpoint p j g eq
    have op := (mem_filter.mp (hw.subset xw)).2
    have hit := (mem_filter.mp xk).2
    simp [hit] at op
  · omega

theorem someCol (p : 0 < a) (B : Best u a) : lastCol u a ≠ [] := by
  obtain ⟨w,q,g,e⟩ := B.witness
  obtain ⟨x,_,h⟩ := endpoint p q g e
  intro z
  simp [z] at h

theorem lowTip (p : 0 < a) (B : Best u a) :
    ∃ x, x ∈ lastCol u a ∧ ∀ y ∈ lastCol u a, x ≤ y := by
  have : ∀ l : Labels, l ≠ [] → ∃ x, x ∈ l ∧ ∀ y ∈ l, x ≤ y := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      intro _
      by_cases e : l=[]
      · exact ⟨i,by simp,by simp [e]⟩
      obtain ⟨z,hz,small⟩ := ih e
      refine ⟨min i z, ?_, ?_⟩
      · cases Nat.le_total i z with
        | inl h => simp [Nat.min_eq_left h]
        | inr h => simp [Nat.min_eq_right h,hz]
      · intro y hy
        rcases mem_cons.mp hy with h|h
        · omega
        · have := small y h
          omega
  exact this _ (someCol p B)

def PeakBound (u v : Labels) (r : Nat) : Prop :=
  ∀ (w : Labels) (x : Nat) (z : Labels), w ++ x::z <+ u ++ v.reverse →
     Up (w ++ [x]) → Down (x::z) → w.length + 1 + z.length ≤ r

theorem joinArc (h : u.Nodup) (B : Best u a) (p : 0 < a)
    (q : z <+ v) (g : Up z)
    (before : ∀ x ∈ z, ∀ y ∈ lastCol u a, x < y)
    (peak : PeakBound u v r) :
    (lastCol u a).length + a + z.length ≤ r+1 := by
  have nz := someCol p B
  have d := descending h B
  have s : lastCol u a <+ u := filter_sublist
  have e : Down (lastCol u a ++ z.reverse) := by
    refine pairwise_append.mpr ⟨d,pairwise_reverse.mpr g,?_⟩
    intro i hi j hj
    exact before j (mem_reverse.mp hj) i hi
  cases eq : lastCol u a with
  | nil => contradiction
  | cons i l =>
    have iCol : i ∈ lastCol u a := by simp [eq]
    obtain ⟨w,hw,gu,len⟩ := memCol.mp iCol
    rw [eq] at s e
    have path := (splice h hw s).append q.reverse
    rw [append_assoc,cons_append] at path
    have bound := peak w i (l ++ z.reverse) path gu e
    simp at bound ⊢
    omega

def Cut (u v : Labels) (t r : Nat) : Prop :=
  ∃ l h : Labels, l <+ u ∧ h <+ v ∧
    (∀ i j : Labels, i <+ l → j <+ h → Up i → Up j → i.length+j.length < t) ∧
    u.length + v.length + t ≤ l.length + h.length + r + 1

theorem swapCut (h : Cut u v t r) : Cut v u t r := by
  obtain ⟨l,k,ll,kk,small,lim⟩ := h
  refine ⟨k,l,kk,ll,?_,by omega⟩
  intro i j ij ji gi gj
  have := small j i ji ij gj gi
  omega

theorem leftCut (h : u.Nodup) (B : Best u a) (D : Best v b)
    (p : 0 < a) (peak : PeakBound u v r)
    (e : b=0 ∨ ∃ x, x ∈ lastCol v b ∧ ∀ y ∈ lastCol u a, x<y) :
    Cut u v (a+b) r := by
  have existsList : ∃ z : Labels, z <+ v ∧ Up z ∧ z.length = b ∧
      ∀ x ∈ z, ∀ y ∈ lastCol u a, x < y := by
    rcases e with f|⟨x,k,q⟩
    · exact ⟨[],by simp, by simp [Up],by simp [f],by simp⟩
    obtain ⟨l,lp,g,len⟩ := memCol.mp k
    refine ⟨l ++ [x],lp,g,by simpa using len,?_⟩
    intro i hi j hj
    have := q j hj
    simp at hi
    rcases hi with m|m
    · have := (pairwise_append.mp g).2.2 i m x (by simp)
      omega
    · omega
  obtain ⟨z,zl,zu,len,before⟩ := existsList
  have lim := joinArc h B p zl zu before peak
  have counting := splitLength (u:=u) (a:=a)
  refine ⟨rest u a,v,filter_sublist,Sublist.refl _,?_,by omega⟩
  intro i j hi hj gi gj
  have := dropLast p B i hi gi
  have := D.limit j hj gj
  omega

/-- A longest far chain consists of an increasing list on each arc.
Delete endpoints on the side whose earliest final endpoint occurs later. -/
theorem outward (h : (u ++ v).Nodup) (B : Best u a) (D : Best v b)
    (pos : 0 < a+b) (left : PeakBound u v r) (right : PeakBound v u r) :
    Cut u v (a+b) r := by
  obtain ⟨noU,noV,neq⟩ := nodup_append.mp h
  by_cases pa : 0<a
  · by_cases pb : 0<b
    · obtain ⟨x,hx,lo⟩ := lowTip pa B
      obtain ⟨y,hy,hi⟩ := lowTip pb D
      have ne := neq x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
      rcases Nat.lt_or_gt_of_ne ne with lt|gt
      · rw [Nat.add_comm a b]
        exact swapCut (leftCut noV D B pb right (.inr ⟨x,hx,
          fun z hz => Nat.lt_of_lt_of_le lt (hi z hz)⟩))
      · exact leftCut noU B D pa left (.inr ⟨y,hy,
          fun z hz => Nat.lt_of_lt_of_le gt (lo z hz)⟩)
    · exact leftCut noU B D pa left (.inl (by omega))
  · rw [Nat.add_comm a b]
    exact swapCut (leftCut noV D B (by omega) right (.inl (by omega)))

open Twin StrongArcs HalfTurn
variable {s p g l m k i j n h q c : Nat}

theorem nearStep (v z : Nat) (cost : z + t ≤ p + 1 ∨ z = 0)
    (clip : v = s - (p+1-t))
    (next : m + z = l + s) (pos : 0 < v) : l + v ≤ m := by omega

theorem farStep (v : Nat) (clip : v = s - (p+1-t)) (pos : 0 < v)
    (lim : s+g ≤ p+1) : v+g ≤ t := by omega

theorem trimSum (W V : Row)
    (hW : ∀ i, i<n → W i + V i ≤ W (i+1)) :
    total n V ≤ W n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih (fun i hi => hW i (by omega))
    have := hW n (by omega)
    rw [step]
    omega

theorem toBand (r q t : Nat) (hq : q ≤ r) :
    rect r q t + band t (r-q) = band t r := by
  induction q with
  | zero => simp [rect]
  | succ q ih =>
    have := ih (by omega)
    rw [rect]
    have k := stepB t (r-(q+1))
    rw [show r-(q+1)+1=r-q by omega] at k
    omega

/-- After the reverse pass, apply the proved half-turn theorem to
the actual remaining singletons. No assumption that their number is optimal. -/
theorem combine (W V : Row) (hW : ∀ i, i<n → W i + V i ≤ W (i+1))
    (w : Word) (y : Int) (bound : ∀ i, w i ≤ y)
    (distinct : ∀ i j, i < j → j < i+W n → w i ≠ w j)
    (flip : ∀ i, w (i+W n) = -w i)
    (limit : ∀ i l, Found w i (W n) y l → l ≤ r)
    (first : ∀ l, Found w 0 (W n) y l → l ≤ q)
    (second : ∀ l, Found w (W n) (W n) y l → l ≤ t)
    (hq : q ≤ r) : total n V + band t (r-q) ≤ band t r := by
  have count := trimSum W V hW
  have full := toBand r q t hq
  by_cases e : 0 < W n
  · have := two_halves e bound distinct flip limit first second
    omega
  · omega

theorem copyFar (ha : 1 ≤ a) (hn : a < j) (hs : j ≤ s)
    (easy : s+g ≤ max b (s-1) + 2) :
    j-a + (g-a) ≤ max b (j-1) - a + 1 := by omega

theorem crop (hj : j ≤ p+1) (ha : a < j) (hp : p < l)
    (hl : l ≤ m) (hs : j+g ≤ l) (hg : p < m-a) :
    j-a ≤ p-a+1 ∧ p-a < m-max a (m-l)-a ∧
    j-a+(g-a) ≤ m-max a (m-l)-a ∧
    m-1-p-max a (m-l) = m-max a (m-l)-a-1-(p-a) := by omega

end CommonSide
