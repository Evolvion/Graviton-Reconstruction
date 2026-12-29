import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
The four-dimensional comparison in Theorem 3, after extracting the
Bel–Robinson tensor. A spin frame identifies the product with the matrix
below. No choice of a global argument for a complex function is needed.
-/

open scoped ComplexConjugate Topology
namespace GravitonReconstruction.Phase

variable {ι X : Type*}

/-- Equality of rank-one Hermitian products, including the zero matrix. -/
def SameProduct (v w : ι → ℂ) : Prop :=
  ∀ i j, v i * conj (v j) = w i * conj (w j)

theorem diagonal {v w : ι → ℂ} (h : SameProduct v w) (i : ι) :
    Complex.normSq (v i) = Complex.normSq (w i) := by
  apply Complex.ofReal_injective
  simpa only [Complex.mul_conj] using h i i

/-- A nonzero pivot gives a unit multiplier. Zero data also force zero. -/
theorem rankOne_iff (v w : ι → ℂ) :
    SameProduct v w ↔ ∃ z : ℂ, Complex.normSq z = 1 ∧ ∀ i, w i = z * v i := by
  constructor
  · intro h
    by_cases hz : ∀ i, v i = 0
    · refine ⟨1, Complex.normSq_one, fun i => ?_⟩
      have hw : w i = 0 := Complex.normSq_eq_zero.mp
        ((diagonal h i).symm.trans (Complex.normSq_eq_zero.mpr (hz i)))
      rw [hw, hz, mul_zero]
    obtain ⟨k, hk⟩ := not_forall.mp hz
    have hn : Complex.normSq (w k) ≠ 0 := by
      rw [← diagonal h k, Ne, Complex.normSq_eq_zero]
      exact hk
    have hc : conj (w k) ≠ 0 :=
      (map_ne_zero _).mpr (fun e => hn (Complex.normSq_eq_zero.mpr e))
    refine ⟨conj (v k) / conj (w k), ?_, fun i => ?_⟩
    · rw [Complex.normSq_div, Complex.normSq_conj, Complex.normSq_conj,
          diagonal h k, div_self hn]
    · apply mul_right_cancel₀ hc
      rw [← h i k]
      field_simp
  · rintro ⟨z, unit, hw⟩ i j
    rw [hw, hw, map_mul]
    calc
      _ = (z * conj z) * (v i * conj (v j)) := by
        rw [Complex.mul_conj, unit, Complex.ofReal_one, one_mul]
      _ = _ := by ring

/-- A change of local representative is unique wherever the field is nonzero. -/
theorem uniqueMultiplier {v w : ι → ℂ} {a b : ℂ} (hv : ∃ i, v i ≠ 0)
    (ha : ∀ i, w i = a * v i) (hb : ∀ i, w i = b * v i) : a = b := by
  obtain ⟨k, hk⟩ := hv
  exact mul_right_cancel₀ hk ((ha k).symm.trans (hb k))

/-- The locally constant comparison on the connected nonzero locus
extends across zeros by continuity. Local proportionality with a *fixed*
multiplier on each neighborhood is the differential input to this lemma. -/
theorem globalPhase [TopologicalSpace X] (v w : X → ι → ℂ)
    (hv : ∀ i, Continuous fun x => v x i) (hw : ∀ i, Continuous fun x => w x i)
    (s : Set X) [ConnectedSpace s] (dense : Dense s)
    (nz : ∀ x : s, ∃ i, v x i ≠ 0)
    (data : ∀ x : s, SameProduct (v x) (w x))
    (patch : ∀ x : s, ∃ c : ℂ, ∀ᶠ y : s in 𝓝 x, ∀ i, w y i = c * v y i) :
    ∃ c : ℂ, Complex.normSq c = 1 ∧ ∀ x i, w x i = c * v x i := by
  have point := fun x : s => (rankOne_iff _ _).mp (data x)
  let z := fun x : s => (point x).choose
  have hz : ∀ x : s, Complex.normSq (z x) = 1 ∧ ∀ i, w x i = z x * v x i :=
    fun x => (point x).choose_spec
  have flat : IsLocallyConstant z := by
    refine (IsLocallyConstant.iff_eventually_eq z).mpr fun x => ?_
    obtain ⟨c, hc⟩ := patch x
    have hx : z x = c := uniqueMultiplier (nz x) (hz x).2 hc.self_of_nhds
    exact hc.mono fun y hy => (uniqueMultiplier (nz y) (hz y).2 hy).trans hx.symm
  obtain ⟨p⟩ := ‹ConnectedSpace s›.toNonempty
  refine ⟨z p, (hz p).1, fun x i => ?_⟩
  have eq : Set.EqOn (fun y => w y i) (fun y => z p * v y i) s := by
    intro y hy
    rw [← flat.apply_eq_of_preconnectedSpace ⟨y, hy⟩ p]
    exact (hz ⟨y, hy⟩).2 i
  exact eq.closure (hw i) (continuous_const.mul (hv i)) (dense x)

/-- Two real-linearly independent values of ζ force a global multiplier
preserving the real part of ζ to be a sign. -/
theorem phase_is_sign {z a b : ℂ}
    (indep : a.re * b.im - a.im * b.re ≠ 0)
    (ha : (z ^ 2 * a).re = a.re) (hb : (z ^ 2 * b).re = b.re) :
    z = 1 ∨ z = -1 := by
  rw [Complex.mul_re] at ha hb
  apply sq_eq_one_iff.mp
  apply Complex.ext
  · rw [Complex.one_re]
    apply mul_right_cancel₀ indep
    linear_combination b.im * ha - a.im * hb
  · rw [Complex.one_im]
    apply mul_right_cancel₀ indep
    linear_combination b.re * ha - a.re * hb

/-- The three terms of the scalar/vector doublet density after including
the radial weights. The last coefficient includes the field-square term. -/
noncomputable def density (a b : ℝ) (dt dr u : ℂ) : ℝ :=
  a * (Complex.normSq dt + Complex.normSq dr) + b * Complex.normSq u

theorem density_invariant {z : ℂ} (unit : Complex.normSq z = 1)
    (a b : ℝ) (dt dr u : ℂ) :
    density a b (z * dt) (z * dr) (z * u) = density a b dt dr u := by
  simp only [density, Complex.normSq_mul, unit, one_mul]

end GravitonReconstruction.Phase
