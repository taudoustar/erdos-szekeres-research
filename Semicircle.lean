import Std
/-!
# Increasing subsequences in a half turn

The input is an integer sequence with w (i+N) = -w i and no repetitions
at distance less than N. Arguments to 'score' are start, length and a
bound on the values of the chosen letters. Lean 4.24 with Std only.
-/
namespace HalfTurn

abbrev Word := Nat → Int

def score (w : Word) (i : Nat) : Nat → Int → Nat
  | 0, _ => 0
  | n+1, y =>
    if w (i+n) ≤ y then
      max (score w i n y) (score w i n (w (i+n)-1) + 1)
    else score w i n y

variable {w : Word} {i j n r : Nat} {a b x y m : Int}

def Found (w : Word) (i n : Nat) (y : Int) (r : Nat) : Prop :=
  ∃ f : Nat → Nat,
    (∀ t, t < r → i ≤ f t ∧ f t < i+n ∧ w (f t) ≤ y) ∧
    (∀ t u, t < u → u < r → f t < f u ∧ w (f t) < w (f u))

theorem found_widen (h : Found w i n y r) : Found w i (n+1) y r := by
  obtain ⟨f,hf,hg⟩ := h
  refine ⟨f,?_,hg⟩
  intro t ht
  have := hf t ht
  omega

theorem found_append (h : Found w i n (w (i+n)-1) r) (le : w (i+n) ≤ y) :
    Found w i (n+1) y (r+1) := by
  obtain ⟨f,hf,hg⟩ := h
  refine ⟨fun t => if t = r then i+n else f t,?_,?_⟩
  · intro t lt
    by_cases te : t=r
    · simp [te, le]
    · have := hf t (by omega)
      simp only [if_neg te]
      omega
  · intro t u tu ur
    have ne : t ≠ r := by omega
    simp only [if_neg ne]
    by_cases ue : u=r
    · simp only [if_pos ue]
      have := hf t (by omega)
      omega
    · simp only [if_neg ue]
      exact hg t u tu (by omega)

theorem found_score (w : Word) (i n : Nat) (y : Int) :
    Found w i n y (score w i n y) := by
  induction n generalizing y with
  | zero =>
    refine ⟨fun _ => 0,?_,?_⟩ <;> simp [score]
  | succ n ih =>
    rw [score]
    split
    next hx =>
      by_cases h : score w i n (w (i+n)-1) + 1 ≤ score w i n y
      · rw [Nat.max_eq_left h]
        exact found_widen (ih _)
      · rw [Nat.max_eq_right (by omega)]
        exact found_append (ih _) hx
    next => exact found_widen (ih _)

theorem score_mono (w : Word) (i n : Nat) (ab : a ≤ b) :
    score w i n a ≤ score w i n b := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    rw [score,score]
    split <;> split <;> omega

theorem score_add (w : Word) (i n : Nat) (y : Int) :
    score w i n y ≤ score w i (n+1) y ∧ score w i (n+1) y ≤ score w i n y+1 := by
  rw [score]
  split
  next h =>
    have := score_mono w i n (show w (i+n)-1 ≤ y by omega)
    omega
  next => omega

theorem score_no (h : ∀ t, i ≤ t → t < i+n → w t ≠ x) :
    score w i n x = score w i n (x-1) := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    have hn := h (i+n) (by omega) (by omega)
    have hp := ih (fun t t0 t1 => h t t0 (by omega))
    rw [score,score,hp]
    split <;> split <;> omega

theorem score_at (h : ∀ t, i ≤ t → t < i+n → w t ≠ w (i+n)) :
    score w i (n+1) (w (i+n)) = score w i n (w (i+n)) + 1 := by
  have e := score_no h
  rw [score,if_pos (Int.le_refl _)]
  omega

theorem score_congr (h : ∀ t, t < n → w (i+t) = w (j+t)) (y : Int) :
    score w i n y = score w j n y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    have sub := ih (fun t ht => h t (by omega))
    rw [score,score,h n (by omega),sub,sub]

theorem found_bound (h : Found w i n y r) : r ≤ score w i n y := by
  induction n generalizing r y with
  | zero =>
    obtain ⟨f,hf,_⟩ := h
    by_cases z : r=0
    · omega
    · have := hf 0 (by omega)
      omega
  | succ n ih =>
    obtain ⟨f,hf,hg⟩ := h
    cases r with
    | zero => omega
    | succ r =>
      have hl := hf r (by omega)
      by_cases hit : f r=i+n
      · have prev : Found w i n (w (i+n)-1) r := by
          refine ⟨f,?_,fun t u tu ur => hg t u tu (by omega)⟩
          intro t tr
          have a := hf t (by omega)
          have b := hg t r tr (by omega)
          rw [hit] at b
          omega
        have := ih prev
        rw [hit] at hl
        rw [score,if_pos hl.2.2]
        omega
      · have prev : Found w i n y (r+1) := by
          refine ⟨f,?_,hg⟩
          intro t tr
          have a := hf t tr
          by_cases eq : t=r
          · subst t
            omega
          · have := hg t r (by omega) (by omega)
            omega
        exact Nat.le_trans (ih prev) (score_add w i n y).1

theorem score_low (w : Word) (i n : Nat) (y : Int) (h : y < w i) :
    score w i (n+1) y = score w (i+1) n y := by
  induction n generalizing y with
  | zero => simp [score,show ¬w i ≤ y by omega]
  | succ n ih =>
    conv => rhs; rw [score]
    rw [score,show i+(n+1)=i+1+n by omega,ih _ h]
    split
    next hxy => rw [ih _ (by omega)]
    next => rfl

theorem score_ceiling (bound : ∀ t, w t ≤ m) (i n : Nat) (my : m ≤ y) :
    score w i n y = score w i n m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [score,score,if_pos (bound _),if_pos (Int.le_trans (bound _) my),ih]

end HalfTurn

namespace HalfTurn

variable {w : Word} {i j l n : Nat} {a b x y m : Int}

def inc (w : Word) (i n : Nat) (y : Int) : Nat :=
  score w i (n+1) y - score w (i+1) n y

theorem score_pair (w : Word) (i n : Nat) (y : Int) :
    score w (i+1) n y ≤ score w i (n+1) y ∧
    score w i (n+1) y ≤ score w (i+1) n y + 1 := by
  induction n generalizing y with
  | zero => simp [score]; split <;> omega
  | succ n ih =>
    have v := ih y
    have u := ih (w (i+1+n)-1)
    have eq (z : Int) :
        score w i (n+1+1) z =
          if w (i+1+n) ≤ z then
            max (score w i (n+1) z) (score w i (n+1) (w (i+1+n)-1)+1)
          else score w i (n+1) z := by
      rw [score,show i+(n+1)=i+1+n by omega]
    rw [eq,score]
    split <;> omega

theorem score_inc (w : Word) (i n : Nat) (y : Int) :
    score w i (n+1) y = score w (i+1) n y + inc w i n y := by
  have := score_pair w i n y
  unfold inc
  omega

theorem inc_one (w : Word) (i n : Nat) (y : Int) : inc w i n y ≤ 1 := by
  have := score_pair w i n y
  unfold inc
  omega

theorem inc_step (h : ∀ {a b : Int}, a ≤ b → inc w i n a ≤ inc w i n b) (y : Int) :
    inc w i (n+1) y =
    if w (i+1+n) ≤ y ∧ score w (i+1) n y = score w (i+1) n (w (i+1+n)-1)
    then inc w i n (w (i+1+n)-1) else inc w i n y := by
  have p := score_pair w i n y
  have q := score_pair w i n (w (i+1+n)-1)
  have e : inc w i (n+1) y = score w i (n+1+1) y - score w (i+1) (n+1) y := rfl
  rw [e]
  conv => lhs; rhs; rw [score]
  rw [score,show i+(n+1)=i+1+n by omega]
  by_cases hy : w (i+1+n) ≤ y
  · have lt : w (i+1+n)-1 ≤ y := by omega
    have v := h lt
    have u := score_mono w (i+1) n lt
    unfold inc at *
    rw [if_pos hy,if_pos hy]
    split <;> omega
  · simp [hy,inc]

theorem inc_mono (w : Word) (i n : Nat) (ab : a ≤ b) : inc w i n a ≤ inc w i n b := by
  induction n generalizing a b with
  | zero =>
    simp only [inc,score]
    split <;> split <;> omega
  | succ n ih =>
    rw [inc_step ih,inc_step ih]
    by_cases ha : w (i+1+n) ≤ a
    · have hb : w (i+1+n) ≤ b := by omega
      have p := score_mono w (i+1) n (show w (i+1+n)-1 ≤ a by omega)
      have q := score_mono w (i+1) n ab
      have r := ih ab
      have s := ih (show w (i+1+n)-1 ≤ b by omega)
      split <;> split <;> omega
    · have r := ih ab
      have t := ih (show a ≤ w (i+1+n)-1 by omega)
      split <;> split <;> omega

theorem inc_down (w : Word) (i n : Nat) (y : Int) :
    inc w i (n+1) y ≤ inc w i n y := by
  rw [inc_step (fun le => inc_mono w i n le)]
  split
  next h => exact inc_mono w i n (by omega)
  next => omega

theorem inc_shrink (w : Word) (i : Nat) (y : Int) (ln : l ≤ n) :
    inc w i n y ≤ inc w i l y := by
  induction n with
  | zero => have : l=0 := by omega
            subst l; omega
  | succ n ih =>
    by_cases eq : l=n+1
    · subst l; omega
    · exact Nat.le_trans (inc_down w i n y) (ih (by omega))

def low : List Int → Int → Nat
  | [], _ => 0
  | x::xs, y => (if x ≤ y then 1 else 0) + low xs y

theorem low_le (a : List Int) (y : Int) : low a y ≤ a.length := by
  induction a with
  | nil => simp [low]
  | cons x xs ih => simp only [low,List.length_cons]; split <;> omega

theorem low_app (a b : List Int) (y : Int) :
    low (a ++ b) y = low a y + low b y := by
  induction a with
  | nil => simp [low]
  | cons x xs ih => simp [low,ih,Nat.add_assoc]

theorem cut_int {d : Int → Nat} (mono : ∀ {a b : Int}, a ≤ b → d a ≤ d b)
    {z : Int} (hz : d z = 0) (hm : d m = 1) (one : ∀ y, d y ≤ 1) :
    ∃ x, ∀ y, d y = if x ≤ y then 1 else 0 := by
  suffices ∀ k : Nat, ∀ l : Int, z ≤ l → l ≤ z+k → d l = 1 →
      ∃ x, ∀ y, d y = if x ≤ y then 1 else 0 by
    have zm : z ≤ m := by
      apply Classical.byContradiction
      intro no
      have := mono (show m ≤ z by omega)
      omega
    exact this (m-z).toNat m zm (by omega) hm
  intro k
  induction k with
  | zero =>
    intro l _ _ _
    have eq : z=l := by omega
    subst l
    omega
  | succ k ih =>
    intro l lz lk dl
    have step : z ≤ l-1 := by
      by_cases eq : z=l
      · subst l; omega
      · omega
    by_cases h : d (l-1)=1
    · exact ih (l-1) step (by omega) h
    · refine ⟨l,fun y => ?_⟩
      split
      next e =>
        have := mono e
        have := one y
        omega
      next e =>
        have := mono (show y ≤ l-1 by omega)
        have := one (l-1)
        omega

noncomputable def tag (m : Int) (d : Int → Nat) : List Int := by
  classical
  exact if h : ∃ u : List Int, u.length=d m ∧ ∀ y, low u y = d y
    then Classical.choose h else []

theorem tag_ok (bound : ∀ t, w t ≤ m) (i n : Nat) :
    (tag m (inc w i n)).length=inc w i n m ∧
      ∀ y, low (tag m (inc w i n)) y = inc w i n y := by
  have ex : ∃ u : List Int, u.length=inc w i n m ∧ ∀ y, low u y = inc w i n y := by
    by_cases h : inc w i n m = 1
    · have hz : inc w i n (w i - 1) = 0 := by
        unfold inc
        rw [score_low w i n _ (by omega)]
        omega
      obtain ⟨v,hv⟩ := cut_int (fun le => inc_mono w i n le) hz h (inc_one w i n)
      refine ⟨[v],by simp [h],?_⟩
      intro y
      simp [low,hv]
    · have hm := inc_one w i n m
      refine ⟨[],by simp; omega,?_⟩
      intro y
      by_cases hy : y ≤ m
      · have := inc_mono w i n hy
        simp [low]; omega
      · have e : inc w i n y = inc w i n m := by
          unfold inc
          rw [score_ceiling bound i _ (by omega : m ≤ y),
            score_ceiling bound (i+1) _ (by omega : m ≤ y)]
        simp [low,e]
        omega
  unfold tag
  rw [dif_pos ex]
  exact Classical.choose_spec ex

end HalfTurn

namespace HalfTurn

variable {w : Word} {i j l n : Nat} {x y m : Int}

def mass (f : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f i + mass f (i+1) n

def rise (w : Word) (m : Int) (n i : Nat) :=
  score w (i+1) (n+1) m - score w (i+1) n m

def drop (w : Word) (m : Int) (n i : Nat) := inc w i n m

def height (w : Word) (m : Int) (n i : Nat) := score w i (n+1) m

theorem rise_small (w : Word) (m : Int) (n i : Nat) : rise w m n i ≤ 1 := by
  have := score_add w (i+1) n m
  unfold rise
  omega

theorem exchange (w : Word) (m : Int) (n i : Nat) :
    height w m n (i+1) + drop w m n i = height w m n i + rise w m n i := by
  have := score_inc w i n m
  have := score_add w (i+1) n m
  unfold height drop rise
  omega

theorem exchange_many (w : Word) (m : Int) (n i l : Nat) :
    height w m n (i+l) + mass (drop w m n) i l =
      height w m n i + mass (rise w m n) i l := by
  induction l generalizing i with
  | zero => simp [mass]
  | succ l ih =>
    have := ih (i+1)
    have := exchange w m n i
    rw [mass,mass,show i+(l+1)=i+1+l by omega]
    omega

noncomputable def keep (w : Word) (m : Int) (n i l : Nat) :=
  if drop w m n i = 1 then [] else tag m (inc w i l)

noncomputable def active (w : Word) (m : Int) (n i : Nat) : Nat → List Int
  | 0 => []
  | l+1 => keep w m n i l ++ active w m n (i+1) l

noncomputable def extra (w : Word) (m : Int) (n i : Nat) : Nat → List Int
  | 0 => [w i]
  | l+1 => keep w m n i (l+1) ++ extra w m n (i+1) l

theorem keep_len (bound : ∀ t, w t ≤ m) (ln : l ≤ n) :
    (keep w m n i l).length + drop w m n i = inc w i l m := by
  have hl := (tag_ok bound i l).1
  have v : drop w m n i ≤ inc w i l m := inc_shrink w i m ln
  have u := inc_one w i l m
  unfold keep
  split
  · simp; omega
  · omega

theorem len_active (bound : ∀ t, w t ≤ m) (ln : l ≤ n+1) :
    (active w m n i l).length + mass (drop w m n) i l = score w i l m := by
  induction l generalizing i with
  | zero => simp [active,mass,score]
  | succ l ih =>
    have hp := ih (i:=i+1) (by omega)
    have hk := keep_len (i:=i) bound (by omega : l ≤ n)
    rw [active,mass,List.length_append,score_inc w i l m]
    omega

theorem len_extra (bound : ∀ t, w t ≤ m) (ln : l ≤ n) :
    (extra w m n i l).length + mass (drop w m n) i l = score w i (l+1) m := by
  induction l generalizing i with
  | zero => simp [extra,mass,score,bound]
  | succ l ih =>
    have hp := ih (i:=i+1) (by omega)
    have hk := keep_len (i:=i) bound ln
    rw [extra,mass,List.length_append,score_inc w i (l+1) m]
    omega

theorem len_turn (bound : ∀ t, w t ≤ m) (n i : Nat) :
    (active w m n i (n+1)).length + mass (rise w m n) i (n+1) =
      height w m n (i+(n+1)) := by
  have h := len_active (i:=i) bound (Nat.le_refl (n+1))
  have e := exchange_many w m n i (n+1)
  unfold height at *
  omega

theorem trim (bound : ∀ t, w t ≤ m) (n i : Nat) :
    active w m n i (n+1) = active w m n (i+1) n := by
  have := keep_len (i:=i) bound (Nat.le_refl n)
  unfold drop at this
  have nil : keep w m n i n = [] := List.length_eq_zero_iff.mp (by omega)
  rw [active,nil,List.nil_append]

theorem keep_gain (bound : ∀ t, w t ≤ m) (n i l : Nat) (y : Int) :
    inc w i (l+1) y + low (keep w m n i l) y ≤
    inc w i l y + low (keep w m n i (l+1)) y := by
  unfold keep
  split
  · simp only [low]
    exact Nat.add_le_add_right (inc_down w i l y) _
  · rw [(tag_ok bound i l).2, (tag_ok bound i (l+1)).2]
    omega

theorem low_gain (bound : ∀ t, w t ≤ m) (n i l : Nat) (y : Int) :
    score w i (l+1) y + low (active w m n i l) y ≤
    score w i l y + low (extra w m n i l) y := by
  induction l generalizing i with
  | zero => simp [score,low,active,extra]
  | succ l ih =>
    have hp := ih (i+1)
    have hk := keep_gain bound n i l y
    rw [active,extra,low_app,low_app,score_inc w i (l+1) y,score_inc w i l y]
    omega

theorem extra_mem (w : Word) (m : Int) (n i l : Nat) :
    w (i+l) ∈ extra w m n i l := by
  induction l generalizing i with
  | zero => simp [extra]
  | succ l ih =>
    rw [extra,show i+(l+1)=i+1+l by omega]
    exact List.mem_append_right _ (ih (i+1))

def high (a : List Int) (y : Int) := a.length - low a y

theorem high_app (a b : List Int) (y : Int) :
    high (a ++ b) y = high a y + high b y := by
  unfold high
  rw [List.length_append,low_app]
  have := low_le a y
  have := low_le b y
  omega

theorem high_cons (a : List Int) (x y : Int) :
    high (x::a) y = high a y + (if y < x then 1 else 0) := by
  unfold high
  rw [List.length_cons,low]
  have := low_le a y
  split <;> split <;> omega

theorem active_le (bound : ∀ t, w t ≤ m) (n i l : Nat) (y : Int) :
    high (active w m n i (l+1)) y ≤ high (extra w m n i l) y := by
  induction l generalizing i with
  | zero =>
    have h := tag_ok bound i 0
    have q := h.2 y
    simp only [inc,score,Nat.add_zero, Nat.zero_add, Nat.sub_zero, Nat.max_eq_right (by decide : 0 ≤ 1)] at q
    have hl := h.1
    have u := inc_one w i 0 m
    rw [active,extra,active,List.append_nil]
    unfold keep
    split
    · simp [high,low]
    · unfold high
      rw [q]
      simp only [List.length_cons,List.length_nil,low,Nat.add_zero]
      split <;> omega
  | succ l ih =>
    rw [active,extra,high_app,high_app]
    exact Nat.add_le_add_left (ih _) _

theorem len_difference (bound : ∀ t, w t ≤ m) (n i : Nat) :
    (extra w m n (i+1) n).length = (active w m n i (n+1)).length + rise w m n i := by
  rw [trim bound]
  have ha := len_active (n:=n) (i:=i+1) bound (by omega : n ≤ n+1)
  have hb := len_extra (i:=i+1) bound (Nat.le_refl n)
  have := score_add w (i+1) n m
  unfold rise
  omega

def Fresh (w : Word) (n : Nat) : Prop :=
  ∀ i j, i < j → j ≤ i+n → w i ≠ w j

theorem high_update (bound : ∀ t, w t ≤ m) (fresh : Fresh w n) (i : Nat) (y : Int) :
    high (extra w m n (i+1) n) y + (if y = w (i+(n+1)) then 1 else 0) ≤
    high (active w m n i (n+1)) y + rise w m n i := by
  have d := len_difference bound n i
  rw [trim bound] at d ⊢
  have h := low_gain bound n (i+1) n y
  have a := low_le (active w m n (i+1) n) y
  have b := low_le (extra w m n (i+1) n) y
  unfold high
  split
  next hy =>
    have t : y = w (i+1+n) := by rw [hy,show i+(n+1)=i+1+n by omega]
    have p : score w (i+1) (n+1) y = score w (i+1) n y + 1 := by
      rw [t]
      exact score_at (fun j h1 h2 => fresh j (i+1+n) h2 (by omega))
    omega
  next =>
    have := score_add w (i+1) n y
    omega

end HalfTurn

namespace HalfTurn

variable {w : Word} {n i j p : Nat} {x y m : Int}

def pairs (a : List Int) : List Int → Nat
  | [] => 0
  | x::b => high a (-x) + pairs a b

theorem pairs_cons (a b : List Int) (x : Int) :
    pairs (x::a) b = high b (-x) + pairs a b := by
  induction b with
  | nil => simp [pairs,high,low]
  | cons y b ih =>
    rw [pairs,high_cons,ih,high_cons,pairs]
    split <;> split <;> omega

theorem pairs_comm (a b : List Int) : pairs a b = pairs b a := by
  induction b with
  | nil =>
    induction a with
    | nil => rfl
    | cons x a ih => rw [pairs_cons]; simp [high,low,pairs] at ih ⊢; omega
  | cons y b ih => rw [pairs,pairs_cons,ih,Nat.add_comm]

theorem pairs_mono {a a' : List Int} (h : ∀ y, high a' y ≤ high a y) (b : List Int) :
    pairs a' b ≤ pairs a b := by
  induction b with
  | nil => simp [pairs]
  | cons x b ih =>
    rw [pairs,pairs]
    exact Nat.add_le_add (h _) ih

theorem pairs_gain {a a' b : List Int} {u : Nat}
    (h : ∀ y, high a' y + (if y=x then 1 else 0) ≤ high a y + u) :
    pairs a' b ≤ pairs a b + u * b.length := by
  induction b with
  | nil => simp [pairs]
  | cons y b ih =>
    rw [pairs,pairs,List.length_cons,Nat.mul_succ]
    have := h (-y)
    omega

theorem pairs_strict {a a' b : List Int} {u : Nat}
    (h : ∀ y, high a' y + (if y=x then 1 else 0) ≤ high a y + u)
    (mem : -x ∈ b) : pairs a' b + 1 ≤ pairs a b + u * b.length := by
  induction b with
  | nil => simp at mem
  | cons y b ih =>
    rw [pairs,pairs,List.length_cons,Nat.mul_succ]
    rcases List.mem_cons.mp mem with eq | left
    · have h1 := h (-y)
      have h2 := pairs_gain (b:=b) h
      rw [if_pos (by omega : -y = x)] at h1
      omega
    · have := h (-y)
      have := ih left
      omega

def Twist (w : Word) (n : Nat) : Prop := ∀ i, w (i+(n+1)) = -w i

theorem twist_period (h : Twist w n) (i : Nat) : w (i+2*(n+1)) = w i := by
  rw [show i+2*(n+1)=i+(n+1)+(n+1) by omega,h,h,Int.neg_neg]

theorem periodic_score (h : Twist w n) (i l : Nat) (y : Int) :
    score w (i+2*(n+1)) l y = score w i l y := by
  apply score_congr
  intro t _
  rw [show i+2*(n+1)+t = i+t+2*(n+1) by omega,twist_period h]

theorem periodic_inc (h : Twist w n) (i l : Nat) :
    inc w (i+2*(n+1)) l = inc w i l := by
  funext y
  unfold inc
  rw [show i+2*(n+1)+1=i+1+2*(n+1) by omega,periodic_score h,periodic_score h]

theorem periodic_active (h : Twist w n) (m : Int) (i l : Nat) :
    active w m n (i+2*(n+1)) l = active w m n i l := by
  induction l generalizing i with
  | zero => rfl
  | succ l ih =>
    rw [active,active,show i+2*(n+1)+1=i+1+2*(n+1) by omega,ih]
    simp only [keep,drop,periodic_inc h]

noncomputable def overlap (w : Word) (m : Int) (n i : Nat) :=
  pairs (active w m n i (n+1)) (active w m n (i+(n+1)) (n+1))

theorem periodic_overlap (h : Twist w n) (m : Int) (i : Nat) :
    overlap w m n (i+(n+1)) = overlap w m n i := by
  unfold overlap
  rw [show i+(n+1)+(n+1)=i+2*(n+1) by omega,periodic_active h,pairs_comm]

theorem one_step (bound : ∀ t, w t ≤ m) (fresh : Fresh w n) (h : Twist w n) (i : Nat) :
    overlap w m n (i+1) + 1 ≤ overlap w m n i +
      rise w m n i * (active w m n (i+(n+1)) (n+1)).length +
      rise w m n (i+(n+1)) * (active w m n i (n+1)).length +
      rise w m n i * rise w m n (i+(n+1)) := by
  let j := i+(n+1)
  let a := active w m n i (n+1)
  let b := active w m n j (n+1)
  let s := extra w m n (i+1) n
  let t := extra w m n (j+1) n
  have mem : -w (i+(n+1)) ∈ t := by
    have p := extra_mem w m n (j+1) n
    rw [show j+1+n = j+(n+1) by omega,h] at p
    exact p
  have cmp : overlap w m n (i+1) ≤ pairs s t := by
    unfold overlap
    rw [show i+1+(n+1)=j+1 by omega]
    apply Nat.le_trans (pairs_mono (active_le bound n (i+1) n) _)
    rw [pairs_comm,pairs_comm s t]
    exact pairs_mono (active_le bound n (j+1) n) _
  have s1 : pairs s t + 1 ≤ pairs a t + rise w m n i * t.length :=
    pairs_strict (high_update bound fresh i) mem
  have s2 : pairs a t ≤ overlap w m n i + rise w m n j * a.length := by
    change pairs a t ≤ pairs a b + _
    rw [pairs_comm,pairs_comm a b]
    exact pairs_gain (high_update bound fresh j)
  rw [show t.length=b.length+rise w m n j from len_difference bound n j,
    Nat.mul_add] at s1
  change _ ≤ _ + rise w m n i*b.length + rise w m n j*a.length + rise w m n i*rise w m n j
  omega

end HalfTurn

namespace HalfTurn
variable {w : Word} {n k i p r : Nat} {x y m : Int}

theorem mass_add (f : Nat → Nat) (i a b : Nat) :
    mass f i (a+b) = mass f i a + mass f (i+a) b := by
  induction a generalizing i with
  | zero => simp [mass]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega,mass,mass,ih,
      show i+(a+1)=i+1+a by omega]
    omega

theorem mass_shift (f : Nat → Nat) (i l : Nat) :
    mass f (i+1) l + f i = mass f i l + f (i+l) := by
  have h := mass_add f i l 1
  rw [mass] at h
  rw [show mass f (i+l) 1 = f (i+l) by simp [mass]] at h
  omega

theorem mass_repeat {f : Nat → Nat} (rep : ∀ i, f (i+p) = f i) (i l : Nat) :
    mass f (i+p) l = mass f i l := by
  induction l generalizing i with
  | zero => rfl
  | succ l ih =>
    rw [mass,mass,rep,show i+p+1=i+1+p by omega,ih]

theorem mass_period {f : Nat → Nat} (rep : ∀ i, f (i+p) = f i) (i : Nat) :
    mass f i p = mass f 0 p := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := mass_shift f i p
    rw [rep] at h
    omega

theorem repeated (tw : Twist w n) (m : Int) (i : Nat) :
    rise w m n (i+2*(n+1)) = rise w m n i := by
  unfold rise
  rw [show i+2*(n+1)+1=i+1+2*(n+1) by omega,periodic_score tw,periodic_score tw]

def block (w : Word) (m : Int) (n i : Nat) := mass (rise w m n) i (n+1)

def amount (w : Word) (m : Int) (n : Nat) := mass (rise w m n) 0 (2*(n+1))

def weighted (w : Word) (m : Int) (n i : Nat) :=
  rise w m n i * height w m n i

def correction (w : Word) (m : Int) (n i : Nat) :=
  block w m n i * block w m n (i+(n+1))

theorem block_sum (tw : Twist w n) (m : Int) (i : Nat) :
    block w m n i + block w m n (i+(n+1)) = amount w m n := by
  unfold block amount
  rw [← mass_add, show n+1+(n+1)=2*(n+1) by omega]
  exact mass_period (repeated tw m) i

theorem corr_period (tw : Twist w n) (m : Int) (i : Nat) :
    correction w m n (i+(n+1)) = correction w m n i := by
  unfold correction block
  rw [show i+(n+1)+(n+1)=i+2*(n+1) by omega,mass_repeat (repeated tw m),Nat.mul_comm]

theorem product_update {a b c d u v k : Nat}
    (ab : a+b=k) (cd : c+d=k) (step : c+u=a+v) (hu : u ≤ 1) (hv : v ≤ 1) :
    c*d + 2*(u*b + v*a) + (u+v) = a*b + k*(u+v) + 2*(u*v) := by
  rcases (by omega : u=0 ∨ u=1) with q|q <;>
    rcases (by omega : v=0 ∨ v=1) with z|z <;> subst u <;> subst v
  · rw [show c=a by omega, show d=b by omega]
    simp
  · rw [show c=a+1 by omega, show b=d+1 by omega]
    simp only [Nat.succ_mul,Nat.mul_succ,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
    omega
  · rw [show d=b+1 by omega,show a=c+1 by omega]
    simp only [Nat.succ_mul,Nat.mul_succ,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
    omega
  · rw [show c=a by omega,show d=b by omega]
    simp only [Nat.one_mul,Nat.mul_succ]
    omega

theorem pair_count (tw : Twist w n) (m : Int) (i : Nat) :
    correction w m n (i+1) +
      2*(rise w m n i * block w m n (i+(n+1)) + rise w m n (i+(n+1)) * block w m n i) +
      (rise w m n i + rise w m n (i+(n+1))) =
    correction w m n i + amount w m n * (rise w m n i + rise w m n (i+(n+1))) +
      2*(rise w m n i * rise w m n (i+(n+1))) :=
  product_update (block_sum tw m i) (block_sum tw m (i+1))
    (mass_shift (rise w m n) i (n+1)) (rise_small ..) (rise_small ..)

theorem step_total (bound : ∀ t, w t ≤ m) (fresh : Fresh w n) (tw : Twist w n) (i : Nat) :
    2 * (overlap w m n (i+1) + 1) +
      amount w m n * (rise w m n i + rise w m n (i+(n+1))) + correction w m n i ≤
    2 * (overlap w m n i + weighted w m n i + weighted w m n (i+(n+1))) +
      (rise w m n i + rise w m n (i+(n+1))) + correction w m n (i+1) := by
  have p := one_step bound fresh tw i
  have q := pair_count tw m i
  have e : rise w m n i * (active w m n (i+(n+1)) (n+1)).length +
      rise w m n i * block w m n (i+(n+1)) = weighted w m n i := by
    unfold block weighted
    rw [←Nat.mul_add,len_turn bound n,show i+(n+1)+(n+1)=i+2*(n+1) by omega]
    unfold height
    rw [periodic_score tw]
  have d : rise w m n (i+(n+1)) * (active w m n i (n+1)).length +
      rise w m n (i+(n+1)) * block w m n i = weighted w m n (i+(n+1)) := by
    unfold block weighted
    rw [←Nat.mul_add,len_turn bound n]
  omega

theorem integrate (bound : ∀ t, w t ≤ m) (fresh : Fresh w n)
    (tw : Twist w n) (i l : Nat) :
    2 * (overlap w m n (i+l) + l) +
      amount w m n * (mass (rise w m n) i l + mass (rise w m n) (i+(n+1)) l) +
      correction w m n i ≤
    2 * (overlap w m n i + mass (weighted w m n) i l +
      mass (weighted w m n) (i+(n+1)) l) +
      (mass (rise w m n) i l + mass (rise w m n) (i+(n+1)) l) +
      correction w m n (i+l) := by
  induction l generalizing i with
  | zero => simp [mass]
  | succ l ih =>
    have a := ih (i+1)
    have b := step_total bound fresh tw i
    simp only [mass,show i+(n+1)+1=i+1+(n+1) by omega,
      show i+(l+1)=i+1+l by omega,Nat.mul_add] at a b ⊢
    omega

/-- The lower bound in (3), multiplied by two. -/
theorem weighted_bound (bound : ∀ t, w t ≤ m) (fresh : Fresh w n) (tw : Twist w n) :
    2*(n+1) + amount w m n * amount w m n ≤
    2 * mass (weighted w m n) 0 (2*(n+1)) + amount w m n := by
  have s := integrate bound fresh tw 0 (n+1)
  have e : mass (rise w m n) 0 (n+1) + mass (rise w m n) (0+(n+1)) (n+1) =
      amount w m n := block_sum tw m 0
  have d : mass (weighted w m n) 0 (n+1) +
      mass (weighted w m n) (0+(n+1)) (n+1) = mass (weighted w m n) 0 (2*(n+1)) := by
    rw [←mass_add,show n+1+(n+1)=2*(n+1) by omega]
  rw [periodic_overlap tw, corr_period tw,e] at s
  omega

theorem weighted_upper (ceiling : ∀ i, height w m n i ≤ r) (i l : Nat) :
    mass (weighted w m n) i l ≤ mass (rise w m n) i l * r := by
  induction l generalizing i with
  | zero => simp [mass]
  | succ l ih =>
    rw [mass,mass,Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ceiling _)) (ih _)

theorem squares (k r : Nat) :
    2 * (k*r) + k ≤ k*k + r*(r+1) := by
  by_cases kr : k ≤ r
  · obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le kr
    subst r
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_comm d k]
    omega
  · obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le (show r+1 ≤ k by omega)
    subst k
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_comm d r]
    omega

/-- A signed periodic word with half-period n+1 has at most the triangular
number of positions in a half-period when every such LIS has length ≤ r. -/
theorem triangle (bound : ∀ t, w t ≤ m) (fresh : Fresh w n)
    (tw : Twist w n) (ceiling : ∀ i, height w m n i ≤ r) :
    2*(n+1) ≤ r*(r+1) := by
  have a := weighted_bound bound fresh tw
  have b : mass (weighted w m n) 0 (2*(n+1)) ≤ amount w m n * r :=
    weighted_upper ceiling _ _
  have c := squares (amount w m n) r
  omega

/-- Version stated directly for increasing subsequences.
Within each consecutive N letters, the entries must be distinct. -/
theorem semicircle {N : Nat} (pn : 0 < N) (bound : ∀ i, w i ≤ m)
    (distinct : ∀ i j, i < j → j < i+N → w i ≠ w j)
    (flip : ∀ i, w (i+N) = -w i)
    (limit : ∀ i l, Found w i N m l → l ≤ r) : 2*N ≤ r*(r+1) := by
  cases N with
  | zero => omega
  | succ n =>
    apply triangle bound (fun i j hi hj => distinct i j hi (by omega)) flip
    intro i
    exact limit i _ (found_score w i _ _)

end HalfTurn

namespace HalfTurn

variable {w : Word} {n i j u v p q r : Nat} {m : Int}

/-- Number of pairs 0 ≤ a < p, 0 ≤ b < q, a + b < r. -/
def rect (r : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | p+1, q => rect r p q + min q (r-p)

theorem rect_zero (r p : Nat) : rect r p 0 = 0 := by
  induction p with
  | zero => rfl
  | succ p ih => simp [rect,ih]

theorem rect_step (r p q : Nat) :
    rect r p (q+1) = rect r p q + min p (r-q) := by
  induction p with
  | zero => simp [rect]
  | succ p ih =>
    rw [rect,rect,ih]
    omega

theorem rect_comm (r p q : Nat) : rect r p q = rect r q p := by
  induction q with
  | zero => rw [rect_zero,rect]
  | succ q ih =>
    rw [rect_step,rect,ih]

theorem rect_bound (r p q : Nat) : rect r p q ≤ p*q := by
  induction p with
  | zero => simp [rect]
  | succ p ih =>
    rw [rect,Nat.succ_mul]
    omega

theorem rect_extend (r : Nat) (vp : v ≤ p) (uq : u ≤ q) :
    rect r u p + rect r q v ≤ rect r q p + u*v := by
  induction q with
  | zero =>
    have : u=0 := by omega
    subst u
    simp [rect]
  | succ q ih =>
    by_cases su : u=q+1
    · rw [su]
      exact Nat.add_le_add_left (rect_bound ..) _
    · have h := ih (by omega)
      rw [rect,rect]
      omega

theorem rect_union (r : Nat) (vp : v ≤ p) (uq : u ≤ q) :
    rect r u p + rect r v q ≤ rect r p q + u*v := by
  rw [rect_comm r v,rect_comm r p]
  exact rect_extend r vp uq

theorem mass_last (f : Nat → Nat) (i l : Nat) :
    mass f i (l+1) = mass f i l + f (i+l) := by
  rw [mass]
  have := mass_shift f i l
  omega

theorem area_half (lim : ∀ t, height w m n t ≤ r)
    (start : height w m n i ≤ p) (l : Nat) :
    2 * mass (weighted w m n) i l + mass (rise w m n) i l ≤
      2 * rect r (mass (rise w m n) i l) p +
        mass (rise w m n) i l * mass (rise w m n) i l := by
  induction l with
  | zero => simp [mass,rect]
  | succ l ih =>
    have a := lim (i+l)
    have b := exchange_many w m n i l
    have c := rise_small w m n (i+l)
    rw [mass_last,mass_last]
    unfold weighted at ih ⊢
    by_cases one : rise w m n (i+l) = 1
    · have sq (u : Nat) : (u+1)*(u+1) = u*u + u + (u+1) := by
        rw [Nat.succ_mul,Nat.mul_succ]
      rw [one,Nat.one_mul,rect,sq]
      omega
    · rw [show rise w m n (i+l) = 0 by omega,Nat.zero_mul,Nat.add_zero,Nat.add_zero]
      exact ih

/-- The number of positions also fits into the rectangle determined by
the two diametrically opposite windows, clipped by the diagonal a+b<r. -/
theorem bounded_box (bound : ∀ t, w t ≤ m) (fresh : Fresh w n)
    (tw : Twist w n) (lim : ∀ i, height w m n i ≤ r)
    (first : height w m n 0 ≤ p) (second : height w m n (n+1) ≤ q) :
    n+1 ≤ rect r p q := by
  let u := mass (rise w m n) 0 (n+1)
  let v := mass (rise w m n) (n+1) (n+1)
  have uk : amount w m n = u+v := by
    have h := block_sum tw m 0
    rw [Nat.zero_add] at h
    exact h.symm
  have uq : u ≤ q := by
    have h := len_turn bound n 0
    rw [Nat.zero_add] at h
    unfold u
    omega
  have vp : v ≤ p := by
    have h := len_turn bound n (n+1)
    rw [show n+1+(n+1)=0+2*(n+1) by omega] at h
    have hh : height w m n (0+2*(n+1))=height w m n 0 := periodic_score tw _ _ _
    rw [hh] at h
    unfold v
    omega
  have ax : 2*mass (weighted w m n) 0 (n+1) + u ≤ 2*rect r u p + u*u :=
    area_half lim first (n+1)
  have ay : 2*mass (weighted w m n) (n+1) (n+1) + v ≤ 2*rect r v q + v*v :=
    area_half lim second (n+1)
  have h := weighted_bound bound fresh tw
  have hq := rect_union r vp uq
  have sq : (u+v)*(u+v) = u*u + v*v + 2*(u*v) := by
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm v u]
    omega
  have total : mass (weighted w m n) 0 (2*(n+1)) =
      mass (weighted w m n) 0 (n+1) + mass (weighted w m n) (n+1) (n+1) := by
    rw [show 2*(n+1)=n+1+(n+1) by omega,mass_add,Nat.zero_add]
  rw [uk,sq,total] at h
  omega

theorem two_halves {N : Nat} (pn : 0 < N) (bound : ∀ i, w i ≤ m)
    (distinct : ∀ i j, i < j → j < i+N → w i ≠ w j)
    (flip : ∀ i, w (i+N) = -w i)
    (limit : ∀ i l, Found w i N m l → l ≤ r)
    (first : ∀ l, Found w 0 N m l → l ≤ p)
    (second : ∀ l, Found w N N m l → l ≤ q) : N ≤ rect r p q := by
  cases N with
  | zero => omega
  | succ n =>
    exact bounded_box bound (fun i j lt h => distinct i j lt (by omega)) flip
      (fun t => limit t _ (found_score w t _ _))
      (first _ (found_score w 0 _ _)) (second _ (found_score w _ _ _))

end HalfTurn
