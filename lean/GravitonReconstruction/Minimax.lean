import GravitonReconstruction.Modes

/-!
Theorem 2 as a decision problem. The observation can be an entire function
of centers and radii. Its evaluation on the target ball is just one number.
-/

namespace GravitonReconstruction.Minimax
noncomputable section

def risk (a b : ℝ) : ℝ := (b - a) / (b + a)

def estimate (a b d : ℝ) : ℝ := 2 * d / (b + a)

variable {a b d s : ℝ}

theorem upper_bound (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s)
    (lo : a * s ≤ d) (hi : d ≤ b * s) :
    |estimate a b d / s - 1| ≤ risk a b := by
  have hp : 0 < b + a := by linarith
  unfold estimate risk
  rw [abs_le]
  constructor <;> field_simp <;> linarith

/-- The two indistinguishable endpoint states alone enforce the bound.
The output q is the estimator's value divided by the common deficit. -/
theorem two_point (ha : 0 < a) (hab : a ≤ b) (q : ℝ) :
    risk a b ≤ max |q * a - 1| |q * b - 1| := by
  have hp : 0 < b + a := by linarith
  let r := max |q * a - 1| |q * b - 1|
  have left : -(q * a - 1) ≤ r := (neg_le_abs _).trans (le_max_left _ _)
  have right : q * b - 1 ≤ r := (le_abs_self _).trans (le_max_right _ _)
  change (b - a) / (b + a) ≤ r
  rw [div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left left (ha.le.trans hab),
    mul_le_mul_of_nonneg_left right ha.le]

/-- Optimality against *all* rules on the full observation space. The
hypotheses isolate the two packet realizations from the minimax algebra. -/
theorem minimax {State Data : Type*} (obs : State → Data) (target : Data → ℝ)
    (entropy : State → ℝ) (ha : 0 < a) (hab : a ≤ b)
    (positive : ∀ h, 0 < entropy h)
    (interval : ∀ h, a * entropy h ≤ target (obs h) ∧ target (obs h) ≤ b * entropy h)
    (pair : ∃ h k, obs h = obs k ∧ target (obs h) = a * entropy h ∧
      target (obs k) = b * entropy k) :
    (∀ h, |estimate a b (target (obs h)) / entropy h - 1| ≤ risk a b) ∧
    ∀ rule : Data → ℝ, ∃ h, risk a b ≤ |rule (obs h) / entropy h - 1| := by
  refine ⟨fun h => upper_bound ha hab (positive h) (interval h).1 (interval h).2, ?_⟩
  intro rule
  obtain ⟨h, k, same, lo, hi⟩ := pair
  have hh := positive h
  have hk := positive k
  have hb : 0 < b := ha.trans_le hab
  have low : (rule (obs h) / target (obs h)) * a = rule (obs h) / entropy h := by
    rw [lo]
    field_simp
  have high : (rule (obs h) / target (obs h)) * b = rule (obs k) / entropy k := by
    rw [same, hi]
    field_simp
  have bound := two_point ha hab (rule (obs h) / target (obs h))
  rw [low, high, le_max_iff] at bound
  exact bound.elim (fun h₀ => ⟨h, h₀⟩) (fun h₁ => ⟨k, h₁⟩)

open GravitonReconstruction.Modes

theorem four (d : ℝ) :
    risk (lower 2) (upper 2) = 1 / 7 ∧ estimate (lower 2) (upper 2) d = 6 * d / 7 := by
  norm_num [lower, upper, risk, estimate]
  ring

/-- With n = D − 2 this is (D − 2)/(D + 2). -/
theorem higher {n : ℝ} (hn : 2 < n) (d : ℝ) :
    risk (lower n) (upper n) = n / (n + 4) ∧ estimate (lower n) (upper n) d = d := by
  have hn' : 0 < n + 4 := by linarith
  have two : upper n + lower n = 2 := by
    rw [upper, lower, ite_eq_right (ne_of_gt hn)]
    field_simp
    ring
  unfold risk estimate
  rw [two]
  constructor
  · rw [upper, lower, ite_eq_right (ne_of_gt hn)]
    field_simp
    ring
  · ring

end
end GravitonReconstruction.Minimax
