/-
  Prescribed checkpoints for binary prefix codes.
  Standard Lean 4.24.0. Lists store the positions of the ones, starting at 1.
  Marker indices in the proof start at 0.
-/
import Std

namespace Split

abbrev Word := List Nat
def cut (t : Nat) (l : Word) := l.filter (fun p => decide (p < t))

def Increasing : Word → Prop
  | [] => True
  | p::l => (∀ q ∈ l, p < q) ∧ Increasing l

/-- Read the first t-1 bits. This is the X coordinate for marker r. -/
def scan (t : Nat) : Word → Nat → Nat
  | [], _ => t
  | p :: l, 0 => p + l.length
  | _ :: l, r+1 => scan t l r

def X (l : Word) (r t : Nat) := scan t (cut t l) r
def Y (l : Word) (r t : Nat) := t - X l r t

theorem cut_zero {l : Word} {t : Nat} (h : ∀ p ∈ l, t ≤ p) : cut t l = [] := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have he : ¬ p < t := by have := h p (by simp); omega
    have hi := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    unfold cut at *
    simp [he, hi]

theorem cut_nest {t t' : Nat} (l : Word) (h : t ≤ t') :
    cut t (cut t' l) = cut t l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    unfold cut at *
    by_cases u : p < t
    · simp [u, Nat.lt_of_lt_of_le u h, ih]
    · by_cases v : p < t' <;> simp [u,v,ih]

theorem cut_len (t : Nat) (l : Word) : (cut t l).length ≤ l.length := by
  exact List.length_filter_le _ _

theorem cut_step {l : Word} (h : Increasing l) (t : Nat) :
    cut (t+1) l = cut t l ∨ cut (t+1) l = cut t l ++ [t] := by
  induction l with
  | nil => exact Or.inl rfl
  | cons p l ih =>
    by_cases u : p < t
    · have e := ih h.2
      have r : p < t+1 := by omega
      unfold cut at *
      rcases e with a | a
      · exact .inl (by simp [r,u,a])
      · exact .inr (by simp [r,u,a])
    · by_cases v : p < t+1
      · have ep : p = t := by omega
        have a := cut_zero (l:=l) (t:=t+1) (fun q hq => by have := h.1 q hq; omega)
        have b := cut_zero (l:=l) (t:=t) (fun q hq => by have := h.1 q hq; omega)
        right
        unfold cut at *
        simp [a,b,ep]
      · have a := cut_zero (l:=p::l) (t:=t+1) (by
          intro q hq
          rcases List.mem_cons.mp hq with e | e
          · omega
          · have := h.1 q e; omega)
        left
        rw [← cut_nest (p::l) (show t ≤ t+1 by omega), a]
        rfl

theorem scan_step {t : Nat} {l g : Word} (r : Nat) (h : g = l ∨ g = l ++ [t]) :
    scan t l r ≤ scan (t+1) g r ∧ scan (t+1) g r ≤ scan t l r + 1 := by
  induction l generalizing r g with
  | nil =>
    rcases h with h | h <;> subst g <;> cases r <;> simp [scan]
  | cons p l ih =>
    cases r with
    | zero =>
      rcases h with h | h <;> subst g <;> simp [scan] <;> omega
    | succ r =>
      rcases h with h | h
      · subst g; exact ih r (.inl rfl)
      · subst g; exact ih r (.inr rfl)

theorem move {l : Word} (h : Increasing l) (r : Nat) {t u : Nat} (ht : t ≤ u) :
    X l r t ≤ X l r u ∧ Y l r t ≤ Y l r u := by
  induction ht with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | @step u _ ih =>
    have inc : X l r u ≤ X l r (u+1) ∧ X l r (u+1) ≤ X l r u + 1 :=
      scan_step r (cut_step h u)
    unfold Y at *
    simp only [Nat.add_one] at inc
    omega

theorem cut_grow {l : Word} (h : Increasing l) (u t : Nat) :
    (cut u l).length ≤ (cut t l).length + (u - t) := by
  by_cases w : t ≤ u
  · induction w with
    | refl => simp
    | @step u le ih =>
      change t ≤ u at le
      rcases cut_step h u with e | e
      · rw [e]; omega
      · rw [e, List.length_append]; simp only [List.length_cons,List.length_nil]; omega
  · have q := cut_len u (cut t l)
    rw [cut_nest l (by omega : u ≤ t)] at q
    omega

structure Marks (a b : Nat) (f h : Nat → Nat) : Prop where
  len : a < b
  base : ∀ r, r < a → a ≤ f r
  high : ∀ r, r < a → 0 < h r
  span : ∀ r, r < a → f r + h r ≤ b
  xdir : ∀ r, r+1 < a → f r ≤ f (r+1)
  ydir : ∀ r, r+1 < a → h (r+1) ≤ h r

structure Fits (a b : Nat) (f h : Nat → Nat) (l : Word) : Prop where
  len : l.length = a
  valid : ∀ p ∈ l, 0 < p ∧ p < b
  inc : Increasing l
  visit : ∀ r, r < a → X l r (f r + h r) = f r

theorem read_head {t p : Nat} {l : Word} (ok : Increasing (p::l)) :
    X (p::l) 0 t = if p < t then p + (cut t l).length else t := by
  by_cases u : p < t
  · simp [X, cut, u, scan]
  · have q : ∀ z ∈ p :: l, t ≤ z := by
      intro z hz
      rcases List.mem_cons.mp hz with e | e
      · omega
      · have := ok.1 z e; omega
    unfold X
    rw [cut_zero q, if_neg u]
    rfl

theorem read_tail {t p : Nat} {l : Word} (ok : Increasing (p::l)) (r : Nat) :
    X (p::l) (r+1) t = X l r t := by
  by_cases u : p < t
  · simp [X, cut, u, scan]
  · have b := cut_zero (l:=l) (t:=t) (by
      intro q hq
      have := ok.1 q hq; omega)
    unfold X cut at *
    simp [u, b, scan]

theorem first_formula {a b f h l p} (ok : Fits a b f h (p::l))
    (u : 0 < a) (v : 0 < h 0) :
    p < f 0 + h 0 ∧ p + (cut (f 0 + h 0) l).length = f 0 := by
  have h0 := ok.visit 0 u
  rw [read_head ok.inc] at h0
  split at h0 <;> omega

theorem build (a b : Nat) (f h : Nat → Nat) (m : Marks a b f h) :
    ∃ l, Fits a b f h l := by
  induction a generalizing f h with
  | zero =>
    exact ⟨[], rfl, by simp, trivial, by simp⟩
  | succ a ih =>
    let g (r : Nat) := f (r+1)
    let k (r : Nat) := h (r+1)
    have tail : Marks a b g k := by
      refine ⟨Nat.lt_trans (Nat.lt_succ_self a) m.len, ?_, ?_, ?_, ?_, ?_⟩
      · exact fun r hr => Nat.le_trans (Nat.le_succ a) (m.base (r+1) (by omega))
      · exact fun r hr => m.high (r+1) (by omega)
      · exact fun r hr => m.span (r+1) (by omega)
      · exact fun r hr => m.xdir (r+1) (by omega)
      · exact fun r hr => m.ydir (r+1) (by omega)
    obtain ⟨l, z⟩ := ih g k tail
    let t := f 0 + h 0
    let p := f 0 - (cut t l).length
    have lb := m.base 0 (by omega)
    have hb := m.high 0 (by omega)
    have len := z.len
    have ct := cut_len t l
    have pp : 0 < p ∧ p < t ∧ p + (cut t l).length = f 0 := by
      dsimp only [p,t] at *
      omega
    have ordered : Increasing (p :: l) := by
      refine ⟨?_, z.inc⟩
      cases l with
      | nil => simp
      | cons q l =>
        have lt : p < q := by
          have be : 0 < a := by simp at len; omega
          have first := first_formula z be (tail.high 0 be)
          change q < f 1 + h 1 ∧ q + (cut (f 1 + h 1) l).length = f 1 at first
          by_cases u : q < t
          · have eq : (cut t (q::l)).length = (cut t l).length + 1 := by simp [cut,u]
            have delta := cut_grow z.inc.2 (f 1+h 1) t
            have u1 : f 0 ≤ f 1 := m.xdir 0 (by omega)
            have u2 : h 1 ≤ h 0 := m.ydir 0 (by omega)
            have te : t = f 0 + h 0 := rfl
            omega
          · omega
        intro r hr
        rcases List.mem_cons.mp hr with e | e
        · omega
        · exact Nat.lt_trans lt (z.inc.1 r e)
    refine ⟨p::l, by simp [len], ?_, ordered, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with e | e
      · rw [e]; exact ⟨pp.1, Nat.lt_of_lt_of_le pp.2.1 (m.span 0 (by omega))⟩
      · exact z.valid q e
    · intro r hr
      cases r with
      | zero =>
        rw [read_head ordered, if_pos pp.2.1]
        exact pp.2.2
      | succ r =>
        rw [read_tail ordered]
        exact z.visit r (by omega)

theorem last_mark {a b f h l} (ok : Fits a b f h l) : X l a b = b := by
  have aux (z : Word) (r : Nat) (ge : z.length ≤ r) : scan b z r = b := by
    induction z generalizing r with
    | nil => rfl
    | cons p g ih =>
      cases r with
      | zero => simp at ge
      | succ r =>
        exact ih r (by simp at ge; omega)
  exact aux _ _ (Nat.le_trans (cut_len b l) (Nat.le_of_eq ok.len))

/-- This definition includes equal words as prefixes of each other. -/
def Compatible (n m : Nat) (l k : Word) : Prop :=
  cut (min n m) l = cut (min n m) k

theorem clash {n m : Nat} {l k : Word} (li : Increasing l) (ki : Increasing k)
    {r t u : Nat} (h1 : t ≤ n) (h2 : u ≤ m)
    (strictX : X l r t > X k r u) (strictY : Y l r t < Y k r u) :
    ¬Compatible n m l k := by
  intro e
  unfold Compatible at e
  by_cases b : t ≤ u
  · have p : t ≤ min n m := by omega
    have same : cut t l = cut t k := by
      rw [← cut_nest l p, ← cut_nest k p, e]
    have eq : X l r t = X k r t := by simp only [X,same]
    have := (move ki r b).1
    omega
  · have p : u ≤ min n m := by omega
    have same : cut u l = cut u k := by
      rw [← cut_nest l p, ← cut_nest k p, e]
    have eq : Y l r u = Y k r u := by simp only [Y,X,same]
    have := (move li r (by omega : u ≤ t)).2
    omega

/-- The sentinel is appended at index a. -/
def FX (a b : Nat) (f : Nat → Nat) (r : Nat) := if r = a then b else f r
def HY (a : Nat) (h : Nat → Nat) (r : Nat) := if r = a then 0 else h r

theorem realization {a b f h l} (ok : Fits a b f h l) (mh : Marks a b f h)
    (r : Nat) (u : r ≤ a) :
    ∃ t, t ≤ b ∧ X l r t = FX a b f r ∧ Y l r t = HY a h r := by
  by_cases e : r = a
  · subst r
    exact ⟨b, Nat.le_refl _, by simp [FX,last_mark ok], by simp [Y, HY,last_mark ok]⟩
  · have lt : r < a := by omega
    exact ⟨_, mh.span r lt, by simp [FX, e, ok.visit r lt],
           by simp [Y, HY, e, ok.visit r lt]⟩

theorem separation {a b c d f h g z l k} (p : Fits a b f h l) (q : Fits c d g z k)
    (mp : Marks a b f h) (mq : Marks c d g z)
    (r : Nat) (u : r ≤ a) (v : r ≤ c)
    (ex : FX a b f r > FX c d g r) (ey : HY a h r < HY c z r) :
    ¬Compatible b d l k := by
  obtain ⟨t,ht,xt,yt⟩ := realization p mp r u
  obtain ⟨w,hw,xw,yw⟩ := realization q mq r v
  exact clash p.inc q.inc (r:=r) ht hw (by omega) (by omega)

/- From ordered triples to the prescribed marks.
   Vertices are the natural numbers 0,...,n-1. True is red, false is blue.
   The list for the part preceding a marked vertex is in reverse order. -/

abbrev Col := Nat → Nat → Nat → Bool

def joinOK (z : Col) (c : Bool) (v : Nat) : List Nat → List Nat → Prop
  | [], _ => True
  | _, [] => True
  | u::_, w::_ => z u v w = c

def Past (z : Col) (c : Bool) (v : Nat) : List Nat → Prop
  | [] => True
  | u::l => u < v ∧ Past z c u l ∧ joinOK z c u l [v]

def Future (n : Nat) (z : Col) (c : Bool) (v : Nat) : List Nat → Prop
  | [] => True
  | w::l => v < w ∧ w < n ∧ Future n z c w l ∧ joinOK z c w [v] l

def terminal (v : Nat) : List Nat → Nat
  | [] => v
  | w::l => terminal w l

theorem pastBound {z c v l} (p : Past z c v l) : l.length ≤ v := by
  induction l generalizing v with
  | nil => simp
  | cons u l ih =>
    have d := ih p.2.1
    have e := p.1
    rw [List.length_cons]
    omega

open Classical in
noncomputable def peak (p : Nat → Prop) : Nat → Nat
  | 0 => 0
  | m+1 => if p (m+1) then m+1 else peak p m

theorem peak_mem {p : Nat → Prop} {m : Nat} (e : ∃ x, x ≤ m ∧ p x) :
    p (peak p m) := by
  induction m with
  | zero =>
    obtain ⟨x,u,h⟩ := e
    rw [show x=0 by omega] at h
    exact h
  | succ m ih =>
    rw [peak]
    split
    · assumption
    · apply ih
      obtain ⟨x,u,h⟩ := e
      refine ⟨x,?_,h⟩
      by_cases z : x = m+1
      · subst x; contradiction
      · omega

theorem peak_ge {p : Nat → Prop} {x m : Nat} (h : p x) (le : x ≤ m) :
    x ≤ peak p m := by
  induction m with
  | zero => exact le
  | succ m ih =>
    rw [peak]
    split
    · exact le
    · apply ih
      by_cases z : x = m+1
      · subst x; contradiction
      · omega

/-- Number of edges in a longest red path ending at v. -/
noncomputable def a (z : Col) (v : Nat) :=
  peak (fun k => ∃ l, Past z true v l ∧ l.length = k) v

theorem red_max {z v l} (ok : Past z true v l) : l.length ≤ a z v :=
  peak_ge (p:=fun k => ∃ l, Past z true v l ∧ l.length = k) ⟨l, ok, rfl⟩ (pastBound ok)

theorem red_attain (z : Col) (v : Nat) :
    ∃ l, Past z true v l ∧ l.length = a z v := by
  unfold a
  apply peak_mem (p:=fun k => ∃ l, Past z true v l ∧ l.length = k)
  exact ⟨0,Nat.zero_le _,[],trivial,rfl⟩

noncomputable def I (z : Col) (u v : Nat) :=
  peak (fun k => ∃ l, Past z true v (u::l) ∧ l.length+1 = k) v

theorem I_ge {z u v l} (ok : Past z true v (u::l)) : l.length+1 ≤ I z u v :=
  peak_ge (p:=fun k => ∃ l, Past z true v (u::l) ∧ l.length+1 = k)
    ⟨l,ok,rfl⟩ (pastBound ok)

theorem I_attain {u v : Nat} (z : Col) (uv : u < v) :
    ∃ l, Past z true v (u::l) ∧ l.length+1 = I z u v := by
  unfold I
  apply peak_mem (p:=fun k => ∃ l, Past z true v (u::l) ∧ l.length+1 = k)
  exact ⟨1,by omega,[],⟨uv,trivial,trivial⟩,rfl⟩

theorem I_range {u v : Nat} (z : Col) (uv : u < v) :
    1 ≤ I z u v ∧ I z u v ≤ a z v ∧ I z u v ≤ a z u + 1 := by
  obtain ⟨l,ok,eq⟩ := I_attain z uv
  have x := red_max ok
  have y := red_max ok.2.1
  rw [List.length_cons] at x
  omega

theorem stitch {z : Col} {u v w : Nat} (uv : u < v) (vw : v < w)
    (h : I z v w ≤ I z u v) : z u v w = false := by
  cases e : z u v w with
  | false => rfl
  | true =>
    obtain ⟨l,ok,eq⟩ := I_attain z uv
    have hh := I_ge (v:=w) (u:=v) (z:=z) (l:=u::l) ⟨vw,ok,e⟩
    rw [List.length_cons] at hh
    omega

/-- b v bounds the total size when the blue constituent passes through v.
   l and g contain the blue vertices before and after v, with v omitted.
   Any larger upper bounds also work, in particular those for either path. -/
def SizeBound (n : Nat) (z : Col) (b : Nat → Nat) : Prop :=
  ∀ v, v < n → ∀ l g, Past z false v l → Future n z false v g →
    joinOK z false v l g →
    l.length + g.length + a z (terminal v g) ≤ b v

theorem size_pos {n z b v} (ok : SizeBound n z b) (vn : v < n) (h : 1 ≤ b v) :
    a z v < b v := by
  obtain ⟨l,r,e⟩ := red_attain z v
  cases l with
  | nil => simp at e; omega
  | cons u l =>
    have q := ok v vn [u] [] ⟨r.1,trivial,trivial⟩ trivial trivial
    simp only [terminal, List.length_cons, List.length_nil] at q
    omega

def Back (z : Col) (v r : Nat) : List Nat → Prop
  | [] => False
  | u::l => Past z false v (u::l) ∧ r < I z u v

def Next (n : Nat) (z : Col) (v r : Nat) : List Nat → Prop
  | [] => True
  | w::l => Future n z false v (w::l) ∧ I z v w ≤ r+1

noncomputable def Ht (z : Col) (v r : Nat) :=
  peak (fun k => ∃ l, Back z v r l ∧ l.length = k) v

noncomputable def Ft (n : Nat) (z : Col) (b : Nat → Nat) (v r : Nat) :=
  peak (fun k => ∃ l, Next n z v r l ∧ l.length + a z (terminal v l) = k) (b v)

theorem Ht_ge {z v r l} (ok : Back z v r l) : l.length ≤ Ht z v r := by
  apply peak_ge (p:=fun k => ∃ l, Back z v r l ∧ l.length = k) ⟨l,ok,rfl⟩
  cases l with
  | nil => simp
  | cons u l => exact pastBound ok.1

theorem Ht_attain {z v r} (lt : r < a z v) :
    ∃ l, Back z v r l ∧ l.length = Ht z v r := by
  unfold Ht
  apply peak_mem (p:=fun k => ∃ l, Back z v r l ∧ l.length = k)
  obtain ⟨l,ok,eq⟩ := red_attain z v
  cases l with
  | nil => simp at eq; omega
  | cons u l =>
    have e := I_ge ok
    rw [List.length_cons] at eq
    exact ⟨1,by have := ok.1; omega, [u], ⟨⟨ok.1,trivial,trivial⟩, by omega⟩, rfl⟩

theorem Next_future {n z v r g} (ok : Next n z v r g) : Future n z false v g := by
  cases g with
  | nil => trivial
  | cons w g => exact ok.1

theorem Ft_ge {n z b v r g} (ctl : SizeBound n z b)
    (vn : v < n) (ok : Next n z v r g) :
    g.length + a z (terminal v g) ≤ Ft n z b v r := by
  apply peak_ge (p:=fun k => ∃ l, Next n z v r l ∧ l.length + a z (terminal v l) = k)
      ⟨g, ok,rfl⟩
  have m := ctl v vn [] g trivial (Next_future ok) (by cases g <;> trivial)
  simpa using m

theorem Ft_attain {n z b v} (ctl : SizeBound n z b) (vn : v < n) (r : Nat) :
    ∃ g, Next n z v r g ∧ g.length + a z (terminal v g) = Ft n z b v r := by
  unfold Ft
  apply peak_mem (p:=fun k => ∃ l, Next n z v r l ∧ l.length + a z (terminal v l) = k)
  have le := ctl v vn [] [] trivial trivial trivial
  exact ⟨a z v, by simpa [terminal] using le, [],trivial,by simp [terminal]⟩

theorem make_marks {n z b v} (ctl : SizeBound n z b) (vn : v < n) (pos : 1 ≤ b v) :
    Marks (a z v) (b v) (Ft n z b v) (Ht z v) where
  len := size_pos ctl vn pos
  base := by
    intro r _
    have h := Ft_ge (r:=r) (g:=[]) ctl vn trivial
    simpa [terminal] using h
  high := by
    intro r hr
    obtain ⟨l,h,e⟩ := Ht_attain hr
    cases l with
    | nil => exact False.elim h
    | cons u l => rw [← e]; simp
  span := by
    intro r hr
    obtain ⟨l,h,e⟩ := Ht_attain hr
    obtain ⟨g,t,m⟩ := Ft_attain ctl vn r
    cases l with
    | nil => exact False.elim h
    | cons u l =>
      have join : joinOK z false v (u::l) g := by
        cases g with
        | nil => trivial
        | cons w g =>
          exact stitch h.1.1 t.1.1 (Nat.le_trans t.2 h.2)
      have q := ctl v vn _ _ h.1 (Next_future t) join
      omega
  xdir := by
    intro r _
    obtain ⟨g,t,m⟩ := Ft_attain ctl vn r
    rw [← m]
    apply Ft_ge ctl vn
    cases g with
    | nil => trivial
    | cons w g => exact ⟨t.1,Nat.le_succ_of_le t.2⟩
  ydir := by
    intro r hr
    obtain ⟨l,h,e⟩ := Ht_attain hr
    rw [← e]
    apply Ht_ge
    cases l with
    | nil => exact False.elim h
    | cons u l => exact ⟨h.1,Nat.lt_of_succ_lt h.2⟩

theorem Ht_move {z b n u v r} (ctl : SizeBound n z b) (vn : v < n)
    (pos : 1 ≤ b v) (lt : u < v) (eq : I z u v = r+1) :
    HY (a z u) (Ht z u) r < HY (a z v) (Ht z v) r := by
  have ⟨_,av,au⟩ := I_range z lt
  unfold HY
  rw [if_neg (by omega : r ≠ a z v)]
  by_cases e : r = a z u
  · rw [if_pos e]
    exact (make_marks ctl vn pos).high r (by omega)
  · rw [if_neg e]
    obtain ⟨l,ok,len⟩ := Ht_attain (by omega : r < a z u)
    have h : Back z v r (u::l) := by
      cases l with
      | nil => exact False.elim ok
      | cons t l =>
        have col := stitch ok.1.1 lt (show I z u v ≤ I z t u by have := ok.2; omega)
        exact ⟨⟨lt,ok.1,col⟩,by omega⟩
    have m := Ht_ge h
    rw [List.length_cons] at m
    omega

theorem Ft_move {z b n u v r} (ctl : SizeBound n z b) (vn : v < n)
    (lt : u < v) (eq : I z u v = r+1) :
    FX (a z u) (b u) (Ft n z b u) r > FX (a z v) (b v) (Ft n z b v) r := by
  have ⟨_,av,_⟩ := I_range z lt
  obtain ⟨g,ok,len⟩ := Ft_attain ctl vn r
  have h : Next n z u r (v::g) := by
    have cc : joinOK z false v [u] g := by
      cases g with
      | nil => trivial
      | cons w g => exact stitch lt ok.1.1 (show I z v w ≤ I z u v by have := ok.2; omega)
    exact ⟨⟨lt,vn,Next_future ok,cc⟩,Nat.le_of_eq eq⟩
  have un := Nat.lt_trans lt vn
  unfold FX
  rw [if_neg (by omega : r ≠ a z v)]
  split
  · have m := ctl u un [] _ trivial (Next_future h) trivial
    simp only [List.length_nil, List.length_cons, terminal] at m
    omega
  · have m := Ft_ge ctl un h
    simp only [List.length_cons, terminal] at m
    omega

/-- The b v - 1 bits are represented by a list of strictly increasing
positions in [1,b v). There are exactly a v positions in the list. -/
def IsCode (n : Nat) (z : Col) (b : Nat → Nat) (P : Nat → Word) : Prop :=
  (∀ v, v < n → (P v).length = a z v ∧ Increasing (P v) ∧
     ∀ p ∈ P v, 0 < p ∧ p < b v) ∧
  (∀ u v, u < v → v < n → ¬Compatible (b u) (b v) (P u) (P v))

theorem split_prefix (n : Nat) (z : Col) (b : Nat → Nat)
    (ctl : SizeBound n z b) (pos : ∀ v, v < n → 1 ≤ b v) :
    ∃ P, IsCode n z b P := by
  have each (v : Nat) (hv : v < n) :
      ∃ l, Fits (a z v) (b v) (Ft n z b v) (Ht z v) l :=
    build _ _ _ _ (make_marks ctl hv (pos v hv))
  let P (v : Nat) := if hv : v < n then Classical.choose (each v hv) else []
  have use (v : Nat) (hv : v < n) :
      Fits (a z v) (b v) (Ft n z b v) (Ht z v) (P v) := by
    simp only [P,dif_pos hv]
    exact Classical.choose_spec (each v hv)
  refine ⟨P, ?_, ?_⟩
  · intro v hv
    exact ⟨(use v hv).len, (use v hv).inc, (use v hv).valid⟩
  · intro u v uv vn
    have un := Nat.lt_trans uv vn
    have ⟨e,av,au⟩ := I_range z uv
    let r := I z u v - 1
    have eq : I z u v = r+1 := by dsimp [r]; omega
    exact separation (use u un) (use v vn) (make_marks ctl un (pos u un))
      (make_marks ctl vn (pos v vn)) r (by omega) (by omega)
      (Ft_move ctl vn uv eq) (Ht_move ctl vn (pos v vn) uv eq)

#print axioms split_prefix

/- Counting all completions of a prescribed Hamming weight, using Pascal's rule.
   choices m k w enumerates increasing w-tuples drawn from [m,m+k). -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | k+1, w+1 => binom k (w+1) + binom k w

def choices (m : Nat) : Nat → Nat → List Word
  | _, 0 => [[]]
  | 0, _+1 => []
  | k+1, w+1 => choices (m+1) k (w+1) ++
      (choices (m+1) k w).map (fun l => m::l)

theorem count_choices (m k w : Nat) : (choices m k w).length = binom k w := by
  induction k generalizing m w with
  | zero => cases w <;> rfl
  | succ k ih =>
    cases w with
    | zero => rfl
    | succ w => simp only [choices,List.length_append,List.length_map,ih,binom]

def Allowed (m k w : Nat) (l : Word) : Prop :=
  l.length = w ∧ Increasing l ∧ ∀ p ∈ l, m ≤ p ∧ p < m+k

theorem mem_choices {m k w : Nat} {l : Word} :
    l ∈ choices m k w ↔ Allowed m k w l := by
  induction k generalizing m w l with
  | zero =>
    cases w <;> cases l <;> simp [choices, Allowed, Increasing] <;> omega
  | succ k ih =>
    cases w with
    | zero => cases l <;> simp [choices,Allowed,Increasing]
    | succ w =>
      rw [choices, List.mem_append, List.mem_map, ih]
      constructor
      · rintro (q | ⟨g,mem,eq⟩)
        · refine ⟨q.1, q.2.1,?_⟩
          intro p hp
          have := q.2.2 p hp; omega
        · subst l
          have u := ih.mp mem
          refine ⟨by rw [List.length_cons,u.1],⟨?_,u.2.1⟩,?_⟩
          · intro p hp; have := u.2.2 p hp; omega
          · intro p hp
            rcases List.mem_cons.mp hp with e|e
            · omega
            · have := u.2.2 p e; omega
      · rintro ⟨len,inc,range⟩
        cases l with
        | nil => simp at len
        | cons p l =>
          have lb := range p (by simp)
          have tail (v : Nat) (hv : v ∈ l) : m+1 ≤ v ∧ v < m+1+k := by
            have e := inc.1 v hv
            have r := range v (List.mem_cons_of_mem p hv)
            omega
          by_cases h : p=m
          · subst p
            exact Or.inr ⟨l,ih.mpr ⟨by simpa using len,inc.2,tail⟩,rfl⟩
          · left
            refine ⟨len,inc,?_⟩
            intro v hv
            rcases List.mem_cons.mp hv with e|e
            · omega
            · exact tail v e

theorem map_unique (l : List Word) (f : Word → Word)
    (inj : ∀ x y, f x = f y → x = y) (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have u := List.nodup_cons.mp h
    rw [List.map_cons,List.nodup_cons,List.mem_map]
    exact ⟨fun ⟨x,hx,e⟩ => u.1 ((inj x p e) ▸ hx), ih u.2⟩

theorem unique_choices (m k w : Nat) : (choices m k w).Nodup := by
  induction k generalizing m w with
  | zero => cases w <;> simp [choices]
  | succ k ih =>
    cases w with
    | zero => simp [choices]
    | succ w =>
      rw [choices,List.nodup_append]
      refine ⟨ih _ _, map_unique _ _ ?_ (ih _ _),?_⟩
      · intro x y eq; simpa using eq
      · intro x hx y hy e
        obtain ⟨g,_,rfl⟩ := List.mem_map.mp hy
        subst x
        have := (mem_choices.mp hx).2.2 m (by simp)
        omega

theorem inc_append {l g : Word} (pl : Increasing l) (pg : Increasing g)
    (far : ∀ i ∈ l, ∀ j ∈ g, i < j) : Increasing (l++g) := by
  induction l with
  | nil => exact pg
  | cons p l ih =>
    refine ⟨?_, ih pl.2 (fun i hi => far i (List.mem_cons_of_mem _ hi))⟩
    intro j hj
    rcases List.mem_append.mp hj with e|e
    · exact pl.1 j e
    · exact far p (by simp) j e

def fill (K L b : Nat) (P : Word) : List Word :=
  if P.length ≤ L then
    (choices b (K-b) (L-P.length)).map (fun l => P++l)
  else []

def term (K L a b : Nat) :=
  if a ≤ L then binom (K-b) (L-a) else 0

theorem fill_size (K L b : Nat) (P : Word) :
    (fill K L b P).length = term K L P.length b := by
  unfold fill term
  split <;> simp [count_choices]

theorem fill_unique (K L b : Nat) (P : Word) : (fill K L b P).Nodup := by
  unfold fill
  split
  · exact map_unique _ _ (fun _ _ => List.append_cancel_left) (unique_choices _ _ _)
  · simp

theorem fill_mem {P W : Word} {b K L : Nat}
    (lo : 1 ≤ b) (hi : b ≤ K)
    (ip : Increasing P) (valid : ∀ x ∈ P, 0 < x ∧ x < b)
    (mem : W ∈ fill K L b P) :
    W ∈ choices 1 (K-1) L ∧ cut b W = P := by
  unfold fill at mem
  split at mem
  case isFalse => simp at mem
  case isTrue h =>
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp mem
    obtain ⟨len,inc,ran⟩ := mem_choices.mp hg
    constructor
    · apply mem_choices.mpr
      refine ⟨by rw [List.length_append,len]; omega,inc_append ip inc ?_, ?_⟩
      · intro i p j q
        have := valid i p
        have := ran j q
        omega
      · intro i p
        rcases List.mem_append.mp p with e | e
        · have := valid i e; omega
        · have := ran i e; omega
    · have ca : cut b P = P := List.filter_eq_self.mpr
        (fun i h => decide_eq_true (valid i h).2)
      have cb : cut b g = [] := cut_zero (fun i h => (ran i h).1)
      unfold cut at *
      rw [List.filter_append, ca, cb, List.append_nil]

theorem sub_length {x y : List Word} (h : x.Nodup) (sub : ∀ v ∈ x, v ∈ y) :
    x.length ≤ y.length := by
  induction x generalizing y with
  | nil => simp
  | cons p x ih =>
    have e := sub p (by simp)
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    have q : ∀ v ∈ x, v ∈ y.erase p := by
      intro v hv
      have t : v ≠ p := fun a => ne (a ▸ hv)
      exact (List.mem_erase_of_ne t).mpr (sub v (List.mem_cons_of_mem _ hv))
    have r := ih nd q
    rw [List.length_erase_of_mem e] at r
    rw [List.length_cons]
    cases y with
    | nil => simp at e
    | cons w y => simp at r; simp; omega

def gather (f : Nat → List Word) : Nat → List Word
  | 0 => []
  | n+1 => gather f n ++ f n

def summation (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => summation f n + f n

theorem len_gather (f : Nat → List Word) (n : Nat) :
    (gather f n).length = summation (fun i => (f i).length) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gather, List.length_append, ih, summation]

theorem mem_gather {f : Nat → List Word} {n : Nat} {W : Word} (h : W ∈ gather f n) :
    ∃ i, i < n ∧ W ∈ f i := by
  induction n with
  | zero => simp [gather] at h
  | succ n ih =>
    rw [gather, List.mem_append] at h
    rcases h with e | e
    · obtain ⟨i,t,u⟩ := ih e
      exact ⟨i,by omega,u⟩
    · exact ⟨n, Nat.lt_succ_self n,e⟩

theorem nd_gather {f : Nat → List Word} {n : Nat}
    (nd : ∀ i, i < n → (f i).Nodup)
    (disjoint : ∀ i j, i < j → j < n → ∀ W ∈ f i, W ∉ f j) :
    (gather f n).Nodup := by
  induction n with
  | zero => simp [gather]
  | succ n ih =>
    rw [gather,List.nodup_append]
    refine ⟨ih (fun i hi => nd i (by omega))
       (fun i j u w => disjoint i j u (by omega)),nd n (by omega),?_⟩
    intro x hx y hy e
    obtain ⟨i,hi,he⟩ := mem_gather hx
    exact disjoint i n hi (by omega) x he (e.symm ▸ hy)

theorem sum_eq {f g : Nat → Nat} {n : Nat} (e : ∀ i, i<n → f i = g i) :
    summation f n = summation g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [summation,summation, e n (by omega), ih (fun i u => e i (by omega))]

/-- L is the number of ones (so it is the level minus one).
The summand is binom (K - b v) (L - a z v), with negative lower indices worth zero. -/
theorem level (n : Nat) (z : Col) (b : Nat → Nat) (K L : Nat)
    (ctl : SizeBound n z b) (valid : ∀ v, v < n → 1 ≤ b v ∧ b v ≤ K) :
    summation (fun v => term K L (a z v) (b v)) n ≤ binom (K-1) L := by
  obtain ⟨P,h,m⟩ := split_prefix n z b ctl (fun i hi => (valid i hi).1)
  let f := fun i => fill K L (b i) (P i)
  have how (i : Nat) (hi : i<n) (W : Word) (w : W ∈ f i) :
      W ∈ choices 1 (K-1) L ∧ cut (b i) W = P i :=
    fill_mem (valid i hi).1 (valid i hi).2 (h i hi).2.1 (h i hi).2.2 w
  have nd : (gather f n).Nodup := by
    apply nd_gather (fun i _ => fill_unique _ _ _ _)
    intro i j u w W iw jw
    have ri := (how i (Nat.lt_trans u w) W iw).2
    have rj := (how j w W jw).2
    apply m i j u w
    unfold Compatible
    rw [← ri, ← rj, cut_nest W (Nat.min_le_left _ _), cut_nest W (Nat.min_le_right _ _)]
  have sub : ∀ W ∈ gather f n, W ∈ choices 1 (K-1) L := by
    intro W hw
    obtain ⟨i,hi,r⟩ := mem_gather hw
    exact (how i hi W r).1
  have cap := sub_length nd sub
  rw [count_choices, len_gather] at cap
  have e : summation (fun v => term K L (a z v) (b v)) n =
      summation (fun v => (f v).length) n := by
    apply sum_eq
    intro i hi
    dsimp only [f]
    rw [fill_size, (h i hi).1]
  rwa [e]

#print axioms level

/-! A simultaneous partition at all terminal vertices.
    This proves a drop for each terminal sum. The split containing
    a given vertex away from its terminal is a different parameter. -/

def swapColours (z : Col) : Col := fun i j k => !(z i j k)

theorem swapped {z v l} : Past (swapColours z) true v l ↔ Past z false v l := by
  induction l generalizing v with
  | nil => simp [Past]
  | cons a l ih =>
    rw [Past, Past, ih]
    cases l <;> simp [joinOK, swapColours]

noncomputable def checkpoint (z : Col) (u v : Nat) :=
  min (2 * I z u v - 1) (2 * I (swapColours z) u v)

noncomputable def pivot (z : Col) (v : Nat) :=
  peak (fun k => k=0 ∨ ∃ u, u < v ∧ k = checkpoint z u v) (2*v)

theorem pivot_mem (z : Col) (v : Nat) :
    pivot z v = 0 ∨ ∃ u, u < v ∧ pivot z v = checkpoint z u v :=
  peak_mem (p:=fun k => k=0 ∨ ∃ u, u < v ∧ k = checkpoint z u v)
    ⟨0,Nat.zero_le _,Or.inl rfl⟩

theorem in_pivot {u v : Nat} (z : Col) (uv : u < v) :
    min (2*I z u v-1) (2*I (swapColours z) u v) ≤ pivot z v := by
  obtain ⟨l,h,e⟩ := I_attain z uv
  have d := pastBound h
  rw [List.length_cons] at d
  apply peak_ge (p:=fun k => k=0 ∨ ∃ u, u < v ∧ k = checkpoint z u v)
  · exact Or.inr ⟨u,uv,rfl⟩
  · omega

theorem out_pivot {u v : Nat} (z : Col) (uv : u < v) :
    pivot z u + 2 < 2 * I z u v ∨ pivot z u + 1 < 2 * I (swapColours z) u v := by
  have r := (I_range (swapColours z) uv).1
  rcases pivot_mem z u with e | ⟨g,gu,e⟩
  · omega
  unfold checkpoint at e
  by_cases h : I z g u < I z u v
  · omega
  have t := stitch (z:=z) gu uv (by omega)
  by_cases h' : I (swapColours z) g u < I (swapColours z) u v
  · omega
  have t' := stitch (z:=swapColours z) gu uv (by omega)
  simp [swapColours,t] at t'

theorem top_pivot {v : Nat} (z : Col) (pos : 0 < v) :
    pivot z v < 2*a z v ∧ pivot z v ≤ 2*a (swapColours z) v := by
  have h := I_range z (show 0 < v from pos)
  rcases pivot_mem z v with e | ⟨u,uv,e⟩
  · omega
  have x := I_range z uv
  have y := I_range (swapColours z) uv
  unfold checkpoint at e
  omega

theorem even_path {z : Col} {v u l}
    (p : Past z true v (u::l))
    (same : ∀ x ∈ v::u::l, pivot z x % 2 = 0) :
    l.length+1 < I z u v ∨ 2*(l.length+1) ≤ pivot z v := by
  induction l generalizing v u with
  | nil =>
    have h := in_pivot z p.1
    have x := I_range z p.1
    have y := I_range (swapColours z) p.1
    have e := same v (by simp)
    simp only [List.length_nil]
    omega
  | cons g l ih =>
    have e := same v (by simp)
    have h := in_pivot z p.1
    have k := out_pivot z p.1
    have r : I z g u < I z u v := by
      apply Classical.byContradiction
      intro r'
      have f := stitch (z:=z) p.2.1.1 p.1 (by omega)
      have g' : z g u v = true := p.2.2
      simp [f] at g'
    have m := ih p.2.1 (fun x hx => same x (List.mem_cons_of_mem _ hx))
    have low := I_ge p
    rw [List.length_cons] at low
    rw [List.length_cons]
    omega

theorem odd_path {z : Col} {v u l}
    (p : Past (swapColours z) true v (u::l))
    (same : ∀ x ∈ v::u::l, pivot z x % 2 = 1) :
    l.length+1 < I (swapColours z) u v ∨ 2*(l.length+1)+1 ≤ pivot z v := by
  induction l generalizing v u with
  | nil =>
    have h := in_pivot z p.1
    have k := out_pivot z p.1
    have x := I_range (swapColours z) p.1
    have e := same v (by simp)
    have f := same u (by simp)
    simp only [List.length_nil]
    omega
  | cons g l ih =>
    have e := same v (by simp)
    have h := in_pivot z p.1
    have k := out_pivot z p.1
    have r : I (swapColours z) g u < I (swapColours z) u v := by
      apply Classical.byContradiction
      intro r'
      have f := stitch (z:=swapColours z) p.2.1.1 p.1 (by omega)
      have g' : swapColours z g u v = true := p.2.2
      simp [f] at g'
    have m := ih p.2.1 (fun x hx => same x (List.mem_cons_of_mem _ hx))
    have low := I_ge p
    rw [List.length_cons] at low
    rw [List.length_cons]
    omega

/-- At every terminal v after the very first vertex, one of the two
    endpoint ranks drops on restriction to the part of v.
    There is no condition on the start of either path. -/
theorem endpoint_partition (z : Col) (v : Nat) (pos : 0 < v) (r b : List Nat)
    (pr : Past z true v r) (pb : Past z false v b)
    (sr : ∀ x ∈ r, pivot z x % 2 = pivot z v % 2)
    (sb : ∀ x ∈ b, pivot z x % 2 = pivot z v % 2) :
    r.length + b.length < a z v + a (swapColours z) v := by
  have p := top_pivot z pos
  have fr := red_max pr
  have pb' := (swapped (z:=z)).mpr pb
  have fb := red_max pb'
  by_cases e : pivot z v % 2 = 0
  · cases r with
    | nil => simp only [List.length_nil] at *; omega
    | cons u r =>
      have m := even_path pr (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hm
        · exact e
        · exact (sr x hm).trans e)
      have i := I_range z pr.1
      rw [List.length_cons]
      omega
  · have f : pivot z v % 2 = 1 := by omega
    cases b with
    | nil => simp only [List.length_nil] at *; omega
    | cons u b =>
      have m := odd_path (z:=z) pb' (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hm
        · exact f
        · exact (sb x hm).trans f)
      have i := I_range (swapColours z) pb'.1
      rw [List.length_cons]
      omega

#print axioms endpoint_partition

end Split









