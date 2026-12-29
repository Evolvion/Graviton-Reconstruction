import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Analytic plane waves in Proposition 4. We take the leading intensity
and the second area coefficient *as functions* on an open interval.
Complex-valued expressions for real quantities simplify the product
rules. The input coefficient comes from the gravity calculation.
-/

open Filter Set
open scoped Topology
namespace GravitonReconstruction.PlaneWave
noncomputable section

variable {U : Set ℝ} {f g : ℝ → ℂ} {x : ℝ}

def intensity (f : ℝ → ℂ) (x : ℝ) : ℂ := star (f x) * f x

def current (f : ℝ → ℂ) (x : ℝ) : ℂ := star (f x) * deriv f x

def slope (f : ℝ → ℂ) (x : ℝ) : ℂ := current f x + star (current f x)

/-- In the notation of the paper, 630 times the next area coefficient.
The symmetric pair in parentheses equals twice Re(conj f · f''). -/
def areaJet (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  276 * intensity (deriv f) x +
    245 * (star (f x) * deriv (deriv f) x + star (deriv (deriv f) x) * f x)

theorem reflect_analytic (hf : AnalyticOnNhd ℝ f U) :
    AnalyticOnNhd ℝ (fun y => star (f y)) U := by
  intro y hy
  exact (Complex.conjCLE.toContinuousLinearMap.analyticAt (f y)).comp (hf y hy)

theorem current_analytic (hf : AnalyticOnNhd ℝ f U) :
    AnalyticOnNhd ℝ (current f) U :=
  (reflect_analytic hf).mul hf.deriv

theorem deriv_equal (ho : IsOpen U) (same : EqOn f g U) :
    EqOn (deriv f) (deriv g) U := by
  intro y hy
  have he : f =ᶠ[𝓝 y] g := (ho.eventually_mem hy).mono fun _ hz => same hz
  exact he.deriv_eq

theorem intensity_deriv (hf : AnalyticOnNhd ℝ f U) :
    EqOn (deriv (intensity f)) (slope f) U := by
  intro y hy
  have h := (hf y hy).differentiableAt.hasDerivAt
  unfold intensity slope current
  change deriv ((fun t => star (f t)) * f) y = _
  rw [(h.star.mul h).deriv, star_mul, star_star]
  ring

/-- Two differentiations of the leading data remove the second derivative
of the profile from the next coefficient. -/
theorem jet_identity (ho : IsOpen U) (hf : AnalyticOnNhd ℝ f U) (hx : x ∈ U) :
    areaJet f x = 245 * deriv (deriv (intensity f)) x - 214 * intensity (deriv f) x := by
  have h := (hf x hx).differentiableAt.hasDerivAt
  have h' := (hf.deriv x hx).differentiableAt.hasDerivAt
  have hc : HasDerivAt (current f)
      (star (deriv f x) * deriv f x + star (f x) * deriv (deriv f) x) x :=
    h.star.mul h'
  rw [deriv_equal ho (intensity_deriv hf) hx]
  unfold slope
  change _ = 245 * deriv (current f + fun t => star (current f t)) x - _
  rw [(hc.add hc.star).deriv]
  simp only [areaJet, intensity, star_add, star_mul, star_star]
  ring

theorem speed_equal (ho : IsOpen U) (hf : AnalyticOnNhd ℝ f U) (hg : AnalyticOnNhd ℝ g U)
    (hi : EqOn (intensity f) (intensity g) U) (ha : EqOn (areaJet f) (areaJet g) U) :
    EqOn (intensity (deriv f)) (intensity (deriv g)) U := by
  intro y hy
  have h := ha hy
  rw [jet_identity ho hf hy, jet_identity ho hg hy, deriv_equal ho (deriv_equal ho hi) hy] at h
  linear_combination (-1 / 214 : ℂ) * h

theorem current_norm (f : ℝ → ℂ) (x : ℝ) :
    current f x * star (current f x) = intensity f x * intensity (deriv f) x := by
  simp only [current, intensity, star_mul, star_star]
  ring

/-- The two current branches cannot be switched at an isolated zero. -/
theorem current_branches (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℝ f U) (hg : AnalyticOnNhd ℝ g U)
    (hi : EqOn (intensity f) (intensity g) U) (ha : EqOn (areaJet f) (areaJet g) U) :
    EqOn (current f) (current g) U ∨ EqOn (fun y => star (current f y)) (current g) U := by
  have hv := speed_equal ho hf hg hi ha
  have pf := current_analytic hf
  have pg := current_analytic hg
  have fact : ∀ y ∈ U, (current g y - current f y) * (current g y - star (current f y)) = 0 := by
    intro y hy
    have hs : slope f y = slope g y :=
      ((intensity_deriv hf hy).symm.trans (deriv_equal ho hi hy)).trans (intensity_deriv hg hy)
    have hn : current f y * star (current f y) = current g y * star (current g y) := by
      rw [current_norm, current_norm, hi hy, hv hy]
    unfold slope at hs
    linear_combination hn - current g y * hs
  rcases (pg.sub pf).eq_zero_or_eq_zero_of_mul_eq_zero
      (pg.sub (reflect_analytic pf)) fact hc with h | h
  · exact Or.inl fun y hy => (sub_eq_zero.mp (h y hy)).symm
  · exact Or.inr fun y hy => (sub_eq_zero.mp (h y hy)).symm

/-- Equality of intensity and current kills the numerator of (g/f)'. -/
lemma ratio_numerator (nz : f x ≠ 0) (hi : intensity f x = intensity g x)
    (hj : current f x = current g x) :
    deriv g x * f x - g x * deriv f x = 0 := by
  apply mul_left_cancel₀ (star_ne_zero.mpr nz)
  unfold intensity at hi
  unfold current at hj
  linear_combination deriv g x * hi - g x * hj

/-- It suffices to divide on one nonzero neighborhood. The real-analytic
identity theorem then extends equality even through zeros of the profile. -/
theorem equal_current (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℝ f U) (hg : AnalyticOnNhd ℝ g U)
    (hi : EqOn (intensity f) (intensity g) U) (hj : EqOn (current f) (current g) U) :
    ∃ c : ℂ, Complex.normSq c = 1 ∧ EqOn g (fun y => c * f y) U := by
  by_cases zero : ∀ x ∈ U, f x = 0
  · refine ⟨1, Complex.normSq_one, fun y hy => ?_⟩
    have h := hi hy
    simp only [intensity, zero y hy, star_zero, mul_zero] at h
    have gz : g y = 0 := by
      by_contra ng
      exact mul_ne_zero (star_ne_zero.mpr ng) ng h.symm
    simp [gz, zero y hy]
  obtain ⟨p, hp, hn⟩ : ∃ p ∈ U, f p ≠ 0 := by simpa only [not_forall, exists_prop] using zero
  have nb : ∀ᶠ y in 𝓝 p, y ∈ U ∧ f y ≠ 0 :=
    (ho.eventually_mem hp).and ((hf p hp).continuousAt.eventually_ne hn)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp nb
  have loc : ∀ y ∈ Metric.ball p r, y ∈ U ∧ f y ≠ 0 := fun _ hy => hball hy
  have diff : DifferentiableOn ℝ (g / f) (Metric.ball p r) := by
    intro y hy
    obtain ⟨hu, nz⟩ := loc y hy
    exact ((hg y hu).differentiableAt.div (hf y hu).differentiableAt nz).differentiableWithinAt
  have flat : EqOn (deriv (g / f)) 0 (Metric.ball p r) := by
    intro y hy
    obtain ⟨hu, nz⟩ := loc y hy
    rw [deriv_div (hg y hu).differentiableAt (hf y hu).differentiableAt nz,
        ratio_numerator nz (hi hu) (hj hu), zero_div]
    rfl
  refine ⟨g p / f p, ?_, ?_⟩
  · have eq : Complex.normSq (f p) = Complex.normSq (g p) := by
      apply Complex.ofReal_injective
      rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
      exact hi hp
    rw [Complex.normSq_div, ← eq, div_self (mt Complex.normSq_eq_zero.mp hn)]
  · have analytic : AnalyticOnNhd ℝ (fun y => g p / f p * f y) U :=
      fun _ hy => analyticAt_const.mul (hf _ hy)
    refine hg.eqOn_of_preconnected_of_eventuallyEq analytic hc hp ?_
    refine Filter.mem_of_superset (Metric.ball_mem_nhds p hr) ?_
    intro y hy
    have he := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball p r).isPreconnected diff flat hy (Metric.mem_ball_self hr)
    exact (div_eq_iff (loc y hy).2).mp he

/-- Rigidity from the two measured functions. The alternatives correspond
to a constant polarization rotation and an optional transverse reflection. -/
theorem rigidity (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℝ f U) (hg : AnalyticOnNhd ℝ g U)
    (hi : EqOn (intensity f) (intensity g) U) (ha : EqOn (areaJet f) (areaJet g) U) :
    ∃ c : ℂ, Complex.normSq c = 1 ∧
      (EqOn g (fun y => c * f y) U ∨ EqOn g (fun y => c * star (f y)) U) := by
  rcases current_branches ho hc hf hg hi ha with same | flip
  · obtain ⟨c, norm, he⟩ := equal_current ho hc hf hg hi same
    exact ⟨c, norm, Or.inl he⟩
  · have hi' : EqOn (intensity (fun y => star (f y))) (intensity g) U := by
      intro y hy
      rw [← hi hy]
      simp only [intensity, star_star, mul_comm]
    have hj' : EqOn (current (fun y => star (f y))) (current g) U := by
      intro y hy
      rw [← flip hy]
      simp only [current, deriv.star, star_star, star_mul, mul_comm]
    obtain ⟨c, norm, he⟩ := equal_current ho hc (reflect_analytic hf) hg hi' hj'
    exact ⟨c, norm, Or.inr he⟩

end
end GravitonReconstruction.PlaneWave
