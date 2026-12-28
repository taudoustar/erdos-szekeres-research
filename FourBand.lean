import Std

/-! Integer part of `` 4–5 of 四点杯与三组内点.md.
The hypotheses about common slope ranks and paths in the plane are external.
Indices are one-based. All differences and lengths are integers. -/
namespace FourBand

theorem within (A B U r d h t : Int)
    (H : A + (r-d-1-h-t) + B + U ≤ r+2) : A+B+U ≤ d+3+h+t := by
  omega

theorem crossing (A B U i j r d h t : Int)
    (H : A + (i-h-1) + 1 + (r-d-t-j) + B + U ≤ r+2) :
    A+B+U-2-d-h-t ≤ j-i := by omega

theorem bridge (x y : Int) (z : Int → Int)
    (i j s₀ s₁ yz zx : Int)
    (hseg : s₀ ≤ s₁) (hleft : s₀ ≤ j+yz-1) (hright : i-zx+1 ≤ s₁)
    (hband : 2-yz-zx ≤ j-i)
    (hyz : ∀ s, s₀ ≤ s → s ≤ s₁ → y ≤ z s → yz ≤ s-j)
    (hzx : ∀ s, s₀ ≤ s → s ≤ s₁ → z s ≤ x → zx ≤ i-s) : x < y := by
  let s := max s₀ (i-zx+1)
  have h₀ : s₀ ≤ s := by omega
  have h₁ : s ≤ s₁ := by omega
  have h₂ := hyz s h₀ h₁
  have h₃ := hzx s h₀ h₁
  omega

/-- Conditions on offsets, valid for every r ≥ 7. -/
theorem offsets (a b c f dX dY dZ m n r yz zx : Int)
    (hm : m ≤ 1) (hn : n ≤ 1) (hz : dZ ≤ 3) (hr : 7 ≤ r)
    (h₁ : dZ+n+1 ≤ dX+c+zx) (h₂ : m+1 ≤ b+yz) :
    m+1 ≤ r-dZ-n ∧
    (r-dY-f)-(r-dX-c) = dX-dY+c-f ∧ (b+1)-(a+1) = b-a ∧
    (∀ i j : Int, i ≤ r-dX-c → b+1 ≤ j →
      m+1 ≤ j+yz-1 ∧ i-zx+1 ≤ r-dZ-n) := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro i j hi hj
  omega

def band (a b c d l u i j : Int) :=
  a ≤ i ∧ i ≤ c ∧ b ≤ j ∧ j ≤ d ∧ l ≤ j-i ∧ j-i ≤ u

/-- Any local invariant propagates along a band containing two diagonals. -/
theorem pass (a b c d l u : Int) (F : Int → Int → Prop)
    (hl : l < u)
    (initial : band a b c d l u a b) (start : F a b)
    (stepX : ∀ i j, band a b c d l u i j → band a b c d l u (i+1) j →
        F i j → F (i+1) j)
    (stepY : ∀ i j, band a b c d l u i j → band a b c d l u i (j+1) →
        F i j → F i (j+1)) :
    ∀ i j, band a b c d l u i j → F i j := by
  suffices ∀ n : Nat, ∀ i j, band a b c d l u i j →
      i-a+(j-b) ≤ (n : Int) → F i j by
    exact fun i j h => this (i-a+(j-b)).toNat i j h (by omega)
  intro n
  induction n with
  | zero =>
    intro i j h hn
    unfold band at h
    have hi : i = a := by omega
    have hj : j = b := by omega
    exact hi.symm ▸ hj.symm ▸ start
  | succ n ih =>
    intro i j h hn
    by_cases done : i=a ∧ j=b
    · obtain ⟨rfl,rfl⟩ := done
      exact start
    have dec : band a b c d l u (i-1) j ∨ band a b c d l u i (j-1) := by
      unfold band at *
      omega
    rcases dec with hx | hy
    · have eq : i-1+1 = i := by omega
      have z := stepX (i-1) j hx (by rw [eq]; exact h) (ih _ _ hx (by omega))
      exact eq ▸ z
    · have eq : j-1+1 = j := by omega
      have z := stepY i (j-1) hy (by rw [eq]; exact h) (ih _ _ hy (by omega))
      exact eq ▸ z

/-- Rank slopes at a common earlier and later anchor by integers, preserving
    their order. A nonzero edge either rises at the early anchor (red) or
    at the late one (blue). The two alternatives are incompatible. -/
theorem noSwitch (a b c d l u : Int) (X Y T₁ T₂ R₁ R₂ : Int → Int)
    (hl : l < u)
    (initial : band a b c d l u a b) (final : band a b c d l u c d)
    (order : ∀ i j, band a b c d l u i j → X i < Y j)
    (zeroGap : ∀ i j, band a b c d l u i j → X i < Y j →
      T₂ j ≤ T₁ i → R₂ j ≤ R₁ i → u+1 ≤ j-i)
    (excl : ∀ i j, band a b c d l u i j → X i < Y j →
      R₁ i < R₂ j → T₂ j ≤ T₁ i)
    (decX : ∀ i, a ≤ i → i < c → R₁ (i+1) < R₁ i)
    (decY : ∀ j, b ≤ j → j < d → T₂ (j+1) < T₂ j)
    (blue : R₁ a < R₂ b) : ¬ T₁ c < T₂ d := by
  have h : ∀ i j, band a b c d l u i j → R₁ i < R₂ j := by
    apply pass a b c d l u (fun i j => R₁ i < R₂ j) hl initial blue
    · intro i j prev post z
      have v := decX i prev.1 (by unfold band at post; omega)
      exact Int.lt_trans v z
    · intro i j prev post z
      have v := decY j prev.2.2.1 (by unfold band at post; omega)
      have t := excl i j prev (order i j prev) z
      have w := zeroGap i (j+1) post (order i (j+1) post) (by omega)
      unfold band at post
      omega
  have hh := excl c d final (order c d final) (h c d final)
  omega

end FourBand

