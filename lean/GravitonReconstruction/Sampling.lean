import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Selected estimates of Section 5. The PDE, interpolation, geometry and
the existence of the divergence inverse are analytic inputs in the article.
-/

namespace GravitonReconstruction.Sampling

open scoped RealInnerProductSpace

/-- Dual phase integration. X is the mean-zero L² space, V the test
space, lift a bounded right inverse of divergence, and err the residual
in the recovered gradient. The pairing encodes integration by parts. -/
theorem weak_phase {X V : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Norm V] (phaseError : X) (lift : X → V) (err : V → ℝ)
    {C δ : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ δ)
    (bound : ∀ f, ‖lift f‖ ≤ C * ‖f‖)
    (dual : ∀ v, |err v| ≤ δ * ‖v‖)
    (pairing : ∀ f, ⟪phaseError, f⟫ = -err (lift f)) :
    ‖phaseError‖ ≤ C * δ := by
  by_cases hz : phaseError = 0
  · rw [hz, norm_zero]
    exact mul_nonneg hc hd
  have h := (dual (lift phaseError)).trans (mul_le_mul_of_nonneg_left (bound phaseError) hd)
  have he := pairing phaseError
  rw [real_inner_self_eq_norm_sq] at he
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  nlinarith only [h, he, neg_le_abs (err (lift phaseError))]

/-- Every algorithm sees one admissible midpoint array for both states.
The index can range over an arbitrary set of events and velocities. -/
theorem noisy_pair {ι : Type*} (a b : ι → ℝ) (s t ε : ℝ)
    (close : ∀ i, |a i - b i| ≤ 2 * ε) (rule : (ι → ℝ) → ℝ) :
    ∃ y : ι → ℝ, (∀ i, |y i - a i| ≤ ε) ∧ (∀ i, |y i - b i| ≤ ε) ∧
      |s - t| / 2 ≤ max |rule y - s| |rule y - t| := by
  let y := fun i => (a i + b i) / 2
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i
    have h := abs_le.mp (close i)
    dsimp [y]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro i
    have h := abs_le.mp (close i)
    dsimp [y]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hs := abs_le.mp (le_max_left |rule y - s| |rule y - t|)
    have ht := abs_le.mp (le_max_right |rule y - s| |rule y - t|)
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), abs_le]
    constructor <;> linarith

/-- On J intervals a rescaled nonnegative pulse has total integral
proportional to the sum of the cubed lengths. -/
theorem interval_cubes {J : ℕ} (hJ : 0 < J) (l : Fin J → ℝ)
    (nonneg : ∀ i, 0 ≤ l i) :
    (∑ i, l i) ^ 3 / (J : ℝ) ^ 2 ≤ ∑ i, (l i) ^ 3 := by
  have hp : (0 : ℝ) < J := by exact_mod_cast hJ
  let t := (∑ i, l i) / (J : ℝ)
  have ht : 0 ≤ t := div_nonneg (Finset.sum_nonneg fun i _ => nonneg i) hp.le
  have aux : ∀ i, 3 * t^2 * l i - 2 * t^3 ≤ (l i)^3 := by
    intro i
    have h := mul_nonneg (sq_nonneg (l i - t))
      (add_nonneg (nonneg i) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht))
    linarith
  have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => aux i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  refine le_trans (le_of_eq ?_) sum
  dsimp [t]
  field_simp
  ring

/-- Two states separated by an adjustable parameter. The output changes
at least at rate c, but every input changes at most at rate g. The
frequency construction supplies these hypotheses with g proportional to
the strength of the reference for leading coefficients. -/
theorem noisy_family {ι : Type*} (obs : ℝ → ι → ℝ) (S : ℝ → ℝ)
    {c g ε : ℝ} (hg : 0 < g) (he : 0 ≤ ε)
    (input : ∀ d ∈ Set.Icc (0:ℝ) 1, ∀ i, |obs 0 i - obs d i| ≤ g * d)
    (output : ∀ d ∈ Set.Icc (0:ℝ) 1, c * d ≤ |S 0 - S d|)
    (rule : (ι → ℝ) → ℝ) :
    ∃ d ∈ Set.Icc (0:ℝ) 1, ∃ y : ι → ℝ, (∀ i, |y i - obs d i| ≤ ε) ∧
      c * min 1 (2 * ε / g) / 2 ≤ |rule y - S d| := by
  let d := min 1 (2 * ε / g)
  have hd : d ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_min (by norm_num) (by positivity), min_le_left _ _⟩
  have hu : g*d ≤ 2*ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hg).mp (min_le_right _ _)
  obtain ⟨y,h₀,h₁,h⟩ := noisy_pair (obs 0) (obs d) (S 0) (S d) ε
    (fun i => (input d hd i).trans hu) rule
  have h' := (div_le_div_of_nonneg_right (output d hd) (by norm_num : (0:ℝ) ≤ 2)).trans h
  rcases le_max_iff.mp h' with ha | hb
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, y, h₀, ha⟩
  · exact ⟨d, hd, y, h₁, hb⟩

/-- One of the two differences of readings. The absolute noise can have
opposite signs at the two angles. The gain includes the factor ρ⁶
when the input is a finite probe rather than a leading coefficient. -/
theorem difference_error {A B x a b ε g : ℝ} (hg : 0 < g)
    (model : B - A = g * x) (na : |a - A| ≤ ε) (nb : |b - B| ≤ ε) :
    |(b - a) / g - x| ≤ 2 * ε / g := by
  rw [div_sub' hg.ne', abs_div, abs_of_pos hg, div_le_div_iff_of_pos_right hg, abs_le]
  have h := abs_le.mp na
  have k := abs_le.mp nb
  constructor <;> linarith

/-- Two probe radii. The normalized reading has quadratic term t at ρ
and 4t at 2ρ. The fourth-order remainder grows by 16 and the absolute
deficit noise in a normalized reading falls by 64 at the larger radius. -/
theorem two_radii {A t a b β ν : ℝ}
    (inner : |a - (A + t)| ≤ β + ν)
    (outer : |b - (A + 4*t)| ≤ 16*β + ν/64) :
    |(4*a - b)/3 - A| ≤ 20/3*β + 257/192*ν := by
  rw [abs_le]
  have h := abs_le.mp inner
  have k := abs_le.mp outer
  constructor <;> linarith

/-- Single-radius correction for a known axis. S, G and H are the
energies at f, its average g and the interpolant, respectively.
The real cross term x and the three derivative pairings u,v,w obey
the analytic bounds of Section 5.4. This checks cancellation and
propagation of the interpolation error, given those kernel estimates. -/
theorem corrected_profile {S G H x u v w τ M D : ℝ}
    (weak : |x - τ^2/18*u| ≤ τ^4/(24*33)*M*(168*M))
    (remainder : |G - S - 2*x| ≤ 6*(M*τ^2/18)^2)
    (drift : |v - u| ≤ 336*M*(M*τ^2/18))
    (energy : |H - G| ≤ 6*D*(2*M+D))
    (kernel : |w - v| ≤ 168*D*(2*M+D)) :
    |H - τ^2/9*w - S| ≤ 3*M^2*τ^4 + (6+56/3*τ^2)*D*(2*M+D) := by
  have scale : ∀ a b : ℝ, |a| ≤ b → -(τ^2*b) ≤ τ^2*a ∧ τ^2*a ≤ τ^2*b := by
    intro a b h
    apply abs_le.mp
    rw [abs_mul, abs_of_nonneg (sq_nonneg τ)]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg τ)
  have h₁ := abs_le.mp weak
  have h₂ := abs_le.mp remainder
  have h₃ := scale _ _ drift
  have h₄ := abs_le.mp energy
  have h₅ := scale _ _ kernel
  have slack : 0 ≤ M^2*τ^4 := by positivity
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂, h₃, h₄, h₅, slack]

/-- The second correction uses one radius and the same samples. G, H are
the energies of the true average and the spline. Here E bounds the
sixth-order energy remainder, K the fourth-order remainder in L, J the
change of A and B from f to the average, and D the spline errors in all
four forms. The analytic input gives E = O(τ⁶), K = O(τ⁴), J = O(τ²). -/
theorem twice_corrected_profile {S G H l m n A B U V τ E K J D : ℝ}
    (energy : |G - S - τ^2/9*l - τ^4*(A/396 + B/324)| ≤ E)
    (drift : |m - l - τ^2/18*(A+B)| ≤ K)
    (spline : |H - G| ≤ D) (linear : |n - m| ≤ D)
    (mixed : |U - A| ≤ J+D) (square : |V - B| ≤ J+D) :
    |H - τ^2/9*n - τ^4*((2/792 - 2/18^2)*U - V/18^2) - S| ≤
      E + D + τ^2/9*(K+D) + τ^4*(3/18^2 - 2/792)*(J+D) := by
  have scale : ∀ a b t : ℝ, |a| ≤ b → 0 ≤ t → -(t*b) ≤ t*a ∧ t*a ≤ t*b := by
    intro a b t h ht
    apply abs_le.mp
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left h ht
  have h₁ := abs_le.mp energy
  have h₂ := scale _ _ (τ^2) drift (by positivity)
  have h₃ := abs_le.mp spline
  have h₄ := scale _ _ (τ^2) linear (by positivity)
  have h₅ := scale _ _ (τ^4) mixed (by positivity)
  have h₆ := scale _ _ (τ^4) square (by positivity)
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂, h₃, h₄, h₅, h₆]

/-- A compact range of probe radii needs only finitely many frequencies.
The input is pointwise separation by continuous response ratios. The
frequencies that separate a given radius may depend on that radius. -/
theorem finite_separation {ι : Type*} (W : ι → ℝ → ℝ) (K : Set ℝ)
    (compact : IsCompact K) (cont : ∀ i, ContinuousOn (W i) K)
    (sep : ∀ x ∈ K, ∃ i j, W i x ≠ W j x) :
    ∃ S : Finset ι, ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ K, ∃ i ∈ S, ∃ j ∈ S, c ≤ |W i x - W j x| := by
  classical
  let P := fun A : Set ℝ => ∃ S : Finset ι, ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ A, ∃ i ∈ S, ∃ j ∈ S, c ≤ |W i x - W j x|
  refine compact.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact ⟨∅, 1, zero_lt_one, fun _ h => False.elim h⟩
  · intro A B sub h
    obtain ⟨S, c, hc, hS⟩ := h
    exact ⟨S, c, hc, fun x hx => hS x (sub hx)⟩
  · intro A B h k
    obtain ⟨S, c, hc, hS⟩ := h
    obtain ⟨T, d, hd, hT⟩ := k
    refine ⟨S ∪ T, min c d, lt_min hc hd, ?_⟩
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨i, hi, j, hj, hgap⟩ := hS x hx
      exact ⟨i, Finset.mem_union_left _ hi, j, Finset.mem_union_left _ hj,
        (min_le_left _ _).trans hgap⟩
    · obtain ⟨i, hi, j, hj, hgap⟩ := hT x hx
      exact ⟨i, Finset.mem_union_right _ hi, j, Finset.mem_union_right _ hj,
        (min_le_right _ _).trans hgap⟩
  · intro x hx
    obtain ⟨i, j, h⟩ := sep x hx
    obtain ⟨c, hc, hgap⟩ := exists_between (abs_pos.mpr (sub_ne_zero.mpr h))
    have ev := ((cont i x hx).sub (cont j x hx)).abs.eventually (lt_mem_nhds hgap)
    refine ⟨{y | c < |W i y - W j y|}, ev, {i,j}, c, hc, ?_⟩
    intro y hy
    exact ⟨i, by simp, j, by simp, le_of_lt hy⟩

/-- At multiplier zeros the area contains only the reference and the
pure wave. Matching the latter leaves a sixth-power entropy separation.
D is the area response and F the target response for each frequency. -/
theorem matched_modes {D₁ D₂ : ℝ} (h₁ : 0 < D₁) (h₂ : 0 < D₂)
    {τ : ℝ} (ht : 0 < τ) (a F₁ F₂ : ℝ) :
    let b₁ := a * τ^2 / Real.sqrt D₁
    let b₂ := a * τ^2 / Real.sqrt D₂
    b₁^2 * D₁ = b₂^2 * D₂ ∧
      |b₁^2 * F₁ - b₂^2 * F₂| =
        a^2 * τ^6 * |F₁ / (τ^2 * D₁) - F₂ / (τ^2 * D₂)| := by
  dsimp only
  rw [div_pow, div_pow, Real.sq_sqrt h₁.le, Real.sq_sqrt h₂.le]
  constructor
  · field_simp
  · rw [← abs_of_nonneg (show 0 ≤ a^2 * τ^6 by positivity), ← abs_mul]
    congr 1
    field_simp

/-- For any common radius, the larger of the two lower bounds is at
least the square root of the relative noise. Here t is the sixth power
of the radius and the noise term saturates at one. -/
theorem radius_floor {ν t : ℝ} (hν : 0 ≤ ν) (hs : ν ≤ 1) (ht : 0 < t) :
    Real.sqrt ν ≤ max t (min 1 (ν / t)) := by
  rcases le_total (Real.sqrt ν) t with h | h
  · exact h.trans (le_max_left _ _)
  · refine le_trans (le_min ?_ ?_) (le_max_right _ _)
    · simpa using Real.sqrt_le_sqrt hs
    · rw [le_div_iff₀ ht]
      exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt hν)

/-- Sharp linear response to one bounded offset per observer. This is
a fact about the derivative weights, independent of how they are computed. -/
theorem constant_gain {n : ℕ} (w : Fin n → ℝ) :
    (∀ v : Fin n → ℝ, (∀ i, |v i| ≤ 1) →
      |∑ i, w i * v i| ≤ ∑ i, |w i|) ∧
    ∃ v : Fin n → ℝ, (∀ i, |v i| ≤ 1) ∧ (∑ i, w i * v i) = ∑ i, |w i| := by
  constructor
  · intro v h
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (h i)
  · refine ⟨fun i => if w i < 0 then -1 else 1, ?_, ?_⟩
    · intro i
      by_cases h : w i < 0 <;> simp [h]
    · apply Finset.sum_congr rfl
      intro i _
      by_cases h : w i < 0
      · simp [h, abs_of_neg h]
      · simp [h, abs_of_nonneg (le_of_not_gt h)]

end GravitonReconstruction.Sampling
