import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The kernel in the phase equation of Theorem 3. In a spin frame, the
symmetric four-spinor has five entries, without binomial multiplicities.
Fixing the primed index leaves a pair (s,t) of complex numbers.
-/

namespace GravitonReconstruction.Spinor

structure Quartic where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  e : ℂ

/-- Components of the contraction with a single spinor. -/
def Kills (q : Quartic) (s t : ℂ) : Prop :=
  s * q.a + t * q.b = 0 ∧ s * q.b + t * q.c = 0 ∧
  s * q.c + t * q.d = 0 ∧ s * q.d + t * q.e = 0

/-- A pure fourth power times a scalar. This cone includes the zero field.
Its nonzero part is the Petrov type N locus. -/
def Pure (q : Quartic) : Prop :=
  ∃ k x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧
    q = ⟨k * x^4, k * x^3 * y, k * x^2 * y^2, k * x * y^3, k * y^4⟩

lemma nextEntry {s t a b : ℂ} (ht : t ≠ 0) (h : s * a + t * b = 0) :
    b = a * (-s / t) := by
  field_simp
  linear_combination h

/-- Both directions, including the spin-frame chart in which t vanishes. -/
theorem kernel_iff (q : Quartic) :
    (∃ s t, (s ≠ 0 ∨ t ≠ 0) ∧ Kills q s t) ↔ Pure q := by
  rcases q with ⟨a, b, c, d, e⟩
  constructor
  · rintro ⟨s, t, hst, h⟩
    change s * a + t * b = 0 ∧ s * b + t * c = 0 ∧
      s * c + t * d = 0 ∧ s * d + t * e = 0 at h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    by_cases ht : t = 0
    · have hs : s ≠ 0 := hst.resolve_right (not_not.mpr ht)
      simp only [ht, zero_mul, add_zero, mul_eq_zero, hs, false_or] at h₁ h₂ h₃ h₄
      refine ⟨e, 0, 1, Or.inr one_ne_zero, ?_⟩
      simp [h₁, h₂, h₃, h₄]
    · refine ⟨a, 1, -s / t, Or.inl one_ne_zero, ?_⟩
      rw [nextEntry ht h₄, nextEntry ht h₃, nextEntry ht h₂, nextEntry ht h₁]
      congr 1 <;> ring
  · rintro ⟨k, x, y, h, hq⟩
    refine ⟨y, -x, h.symm.imp_right (fun hx => neg_ne_zero.mpr hx), ?_⟩
    rw [hq]
    unfold Kills
    dsimp
    exact ⟨by ring, by ring, by ring, by ring⟩

/-- Each column of the phase gradient vanishes off the pure-power cone. -/
theorem column_zero {q : Quartic} (ordinary : ¬ Pure q) {s t : ℂ}
    (h : Kills q s t) : s = 0 ∧ t = 0 := by
  have hn : ¬ (s ≠ 0 ∨ t ≠ 0) := fun hst =>
    ordinary ((kernel_iff q).mp ⟨s, t, hst, h⟩)
  simpa only [not_or, not_ne_iff] using hn

/-- Any two annihilators of a nonzero spinor lie on the same line. -/
theorem kernel_line {q : Quartic} (nz : q ≠ ⟨0, 0, 0, 0, 0⟩) {s t u v : ℂ}
    (h : Kills q s t) (h' : Kills q u v) : s * v - t * u = 0 := by
  by_contra det
  have pair : ∀ a b : ℂ, s * a + t * b = 0 → u * a + v * b = 0 → a = 0 ∧ b = 0 := by
    intro a b hab hab'
    constructor
    · apply mul_left_cancel₀ det
      linear_combination v * hab - t * hab'
    · apply mul_left_cancel₀ det
      linear_combination s * hab' - u * hab
  obtain ⟨ha, hb⟩ := pair _ _ h.1 h'.1
  obtain ⟨hc, hd⟩ := pair _ _ h.2.2.1 h'.2.2.1
  have he := (pair _ _ h.2.2.2 h'.2.2.2).2
  apply nz
  calc
    q = ⟨q.a, q.b, q.c, q.d, q.e⟩ := rfl
    _ = _ := by rw [ha, hb, hc, hd, he]

end GravitonReconstruction.Spinor
