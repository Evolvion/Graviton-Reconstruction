import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Theorem 1 after the two radial square completions. Here n = D − 2.
In the scalar sector Q denotes the time-graph square. For the other
sectors take Q = 0 and put all kinetic energy into the remainder.
Energies are in common units G_D ℏ.
-/

namespace GravitonReconstruction.Modes
noncomputable section

inductive Sector where
  | scalar
  | vector
  | tensor

structure Mode (n : ℝ) where
  sector : Sector
  ell : ℝ
  B : ℝ
  Q : ℝ
  rest : ℝ
  degree : 2 ≤ ell
  bpos : 0 ≤ B
  qpos : 0 ≤ Q
  rpos : 0 ≤ rest
  admissible : sector = .tensor → 2 < n
  primitive : sector ≠ .scalar → Q = 0

variable {n : ℝ}

def energy (m : Mode n) : ℝ :=
  (m.ell + n / 2) * m.B + (2 * m.ell + n + 1) * m.Q + m.rest

def gap (m : Mode n) : ℝ :=
  match m.sector with
  | .scalar => (n - 2) / 2 * m.B + (n - 1) * m.Q
  | .vector => n / 2 * m.B
  | .tensor => -(n / 2 * m.B)

def area (m : Mode n) : ℝ := energy m + gap m

def lower (n : ℝ) : ℝ := if n = 2 then 1 else 4 / (n + 4)

def upper (n : ℝ) : ℝ := 2 * (n + 2) / (n + 4)

theorem energy_nonneg (hn : 2 ≤ n) (m : Mode n) : 0 ≤ energy m := by
  have he := m.degree
  have hb := m.bpos
  have hq := m.qpos
  have hr := m.rpos
  unfold energy
  positivity

/-- The sharper scalar estimate, with the velocity extremum at fixed degree. -/
theorem scalar_gap (hn : 2 ≤ n) (m : Mode n) (hs : m.sector = .scalar) :
    0 ≤ gap m ∧ (2 * m.ell + n + 1) * gap m ≤ (n - 1) * energy m := by
  have h₁ : 0 ≤ n - 1 := by linarith
  have h₂ : 0 ≤ n - 2 := by linarith
  have hb := m.bpos
  have hq := m.qpos
  have he := m.degree
  unfold gap energy
  rw [hs]
  constructor
  · change 0 ≤ (n - 2) / 2 * m.B + (n - 1) * m.Q
    positivity
  · dsimp
    nlinarith only [mul_nonneg (show 0 ≤ m.ell + 1 by linarith) hb, mul_nonneg h₁ m.rpos]

/-- At fixed degree, |D − S| ≤ n S/(2ℓ+n). -/
theorem degree_bound (hn : 2 ≤ n) (m : Mode n) :
    (2 * m.ell + n) * |gap m| ≤ n * energy m := by
  have hl := m.degree
  have hb := m.bpos
  have hq := m.qpos
  have hn' : 0 ≤ n := by linarith
  have est : |gap m| ≤ n / 2 * m.B + (n - 1) * m.Q := by
    have hB : 0 ≤ n / 2 * m.B := by positivity
    have hQ := mul_nonneg (show 0 ≤ n - 1 by linarith) hq
    cases hs : m.sector with
    | scalar =>
      rw [abs_of_nonneg (scalar_gap hn m hs).1]
      unfold gap
      rw [hs]
      dsimp
      linarith
    | vector =>
      unfold gap
      rw [hs]
      exact (abs_of_nonneg hB).le.trans (le_add_of_nonneg_right hQ)
    | tensor =>
      unfold gap
      rw [hs]
      dsimp
      rw [abs_neg, abs_of_nonneg hB]
      exact le_add_of_nonneg_right hQ
  refine (mul_le_mul_of_nonneg_left est (by linarith : 0 ≤ 2 * m.ell + n)).trans ?_
  unfold energy
  nlinarith only [mul_nonneg (show 0 ≤ 2 * m.ell + 2 * n by linarith) hq,
    mul_nonneg hn' m.rpos]

/-- The exclusion of tensor harmonics is used precisely here. -/
theorem four_nonneg (m : Mode 2) : 0 ≤ gap m := by
  cases hs : m.sector with
  | scalar => exact (scalar_gap le_rfl m hs).1
  | vector =>
    unfold gap
    rw [hs]
    have := m.bpos
    dsimp
    positivity
  | tensor => exact (lt_irrefl _ (m.admissible hs)).elim

theorem interval (hn : 2 ≤ n) (m : Mode n) :
    lower n * energy m ≤ area m ∧ area m ≤ upper n * energy m := by
  have h : (n + 4) * |gap m| ≤ n * energy m :=
    (mul_le_mul_of_nonneg_right (by linarith [m.degree] : n + 4 ≤ 2 * m.ell + n)
      (abs_nonneg _)).trans (degree_bound hn m)
  have hp : 0 < n + 4 := by linarith
  constructor
  · by_cases h4 : n = 2
    · subst n
      simp only [lower, ite_true, one_mul, area, le_add_iff_nonneg_right]
      exact four_nonneg m
    · rw [lower, ite_eq_right h4, div_mul_eq_mul_div, div_le_iff₀ hp, area]
      linarith [(mul_le_mul_of_nonneg_left (neg_le_abs (gap m)) hp.le).trans h]
  · rw [upper, div_mul_eq_mul_div, le_div_iff₀ hp, area]
    linarith [(mul_le_mul_of_nonneg_left (le_abs_self (gap m)) hp.le).trans h]

/-- Summability of entropy suffices. The area sum converges by comparison. -/
theorem full_comparison {ι : Type*} (hn : 2 ≤ n) (m : ι → Mode n)
    (hs : Summable fun i => energy (m i)) :
    Summable (fun i => area (m i)) ∧
    lower n * (∑' i, energy (m i)) ≤ ∑' i, area (m i) ∧
    (∑' i, area (m i)) ≤ upper n * (∑' i, energy (m i)) := by
  have hl : 0 ≤ lower n := by
    unfold lower
    split <;> positivity
  have hd : Summable fun i => area (m i) :=
    .of_nonneg_of_le (fun i => (mul_nonneg hl (energy_nonneg hn (m i))).trans
      (interval hn (m i)).1) (fun i => (interval hn (m i)).2) (hs.mul_left (upper n))
  refine ⟨hd, ?_, ?_⟩
  · rw [← hs.tsum_mul_left]
    exact (hs.mul_left _).tsum_le_tsum (fun i => (interval hn (m i)).1) hd
  · rw [← hs.tsum_mul_left]
    exact hd.tsum_le_tsum (fun i => (interval hn (m i)).2) (hs.mul_left _)

/-- Both endpoints occur in the reduced cone at ℓ = 2. Analytic packet
realization of these data is a separate step in Appendix C. -/
theorem attained (hn : 2 ≤ n) :
    (∃ m : Mode n, 0 < energy m ∧ area m = lower n * energy m) ∧
    (∃ m : Mode n, 0 < energy m ∧ area m = upper n * energy m) := by
  have hp : 0 < n + 4 := by linarith
  constructor
  · by_cases h : n = 2
    · subst n
      refine ⟨⟨.scalar, 2, 1, 0, 0, le_rfl, zero_le_one, le_rfl, le_rfl,
        (by intro hx; cases hx), fun _ => rfl⟩, ?_⟩
      norm_num [area, gap, energy, lower]
    · refine ⟨⟨.tensor, 2, 1, 0, 0, le_rfl, zero_le_one, le_rfl, le_rfl,
        fun _ => lt_of_le_of_ne hn (Ne.symm h), fun _ => rfl⟩, ?_⟩
      simp only [area, gap, energy, lower, ite_eq_right h]
      constructor
      · linarith
      · field_simp
        ring
  · refine ⟨⟨.vector, 2, 1, 0, 0, le_rfl, zero_le_one, le_rfl, le_rfl,
      (by intro hx; cases hx), fun _ => rfl⟩, ?_⟩
    simp only [area, gap, energy, upper]
    constructor
    · linarith
    · field_simp
      ring

end
end GravitonReconstruction.Modes
