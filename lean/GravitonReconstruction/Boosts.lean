import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Theorem 14 after spherical averaging. The three coordinates are the W,
H and E contributions to the leading rest area. The variable d in this
file denotes the full spacetime dimension D of the paper.
-/

namespace GravitonReconstruction.Boosts
noncomputable section

structure Weights where
  w : ℝ
  h : ℝ
  e : ℝ

def rest (p : Weights) := p.w + p.h + p.e

def gH (d : ℝ) := 4 * d + 2 + 12 / d
def gE (d : ℝ) := 4 * (d - 1) * (d + 3) / 3
def kH (d : ℝ) := 6 * d
def kE (d : ℝ) := 2 * d^2 * (d - 1) / 3

def first (d : ℝ) (p : Weights) := 16 * p.w + gH d * p.h + gE d * p.e
def second (d : ℝ) (p : Weights) := 12 * p.w + kH d * p.h + kE d * p.e

def a (d : ℝ) := 1 / (2 * (d - 1))
def b (d : ℝ) := (4 * (3 * d + 2) / d) / (8 * (d - 1) * (d + 1))

def average (d x : ℝ) (p : Weights) :=
  rest p + x * (a d * first d p) + x^2 * (b d * second d p)

def entropy (d : ℝ) (p : Weights) :=
  (d + 2) / 4 * p.w + (d + 2) / (2 * d) * p.h + (d + 2) / (2 * (d - 1)) * p.e

theorem one_boost_four {x : ℝ} (hx : 0 < x) (p : Weights) (hw : p.w = 0) :
    15 * (average 4 x p - rest p) / (14 * x * (5 + 4 * x)) = entropy 4 p := by
  unfold average rest first second a b entropy gH gE kH kE
  rw [hw]
  field_simp
  ring

/-- Two distinct nonzero speeds give both coefficients after rest subtraction. -/
theorem interpolate {x y l q : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y)
    (h₁ : x * l + x^2 * q = 0) (h₂ : y * l + y^2 * q = 0) : l = 0 ∧ q = 0 := by
  have hq : q = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hx.ne' hy.ne') (sub_ne_zero.mpr hne))
    linear_combination y * h₁ - x * h₂
  rw [hq, mul_zero, add_zero] at h₁
  exact ⟨(mul_eq_zero.mp h₁).resolve_left hx.ne', hq⟩

def det (d : ℝ) :=
  (gH d - 16) * (kE d - 12) - (gE d - 16) * (kH d - 12)

theorem determinant {d : ℝ} (hd : 0 < d) :
    det d = 4 * (d - 2) * (d - 3) * (2 * d + 3) * (d^2 - 4 * d - 6) / (3 * d) := by
  unfold det gH gE kH kE
  field_simp
  ring

/-- D = 5 is on the other side of a real zero from every integer D ≥ 6. -/
theorem determinant_ne {d : ℕ} (hd : 5 ≤ d) : det d ≠ 0 := by
  have h5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
  rw [determinant (by linarith)]
  by_cases h : d = 5
  · subst d
    norm_num
  have h6 : (6 : ℝ) ≤ d := by
    exact_mod_cast (show 6 ≤ d by omega)
  have hc : 0 < (d : ℝ)^2 - 4 * d - 6 := by nlinarith
  have h₂ : (0 : ℝ) < d - 2 := by linarith
  have h₃ : (0 : ℝ) < d - 3 := by linarith
  positivity

theorem moments_injective {d : ℝ} (hd : det d ≠ 0) {p q : Weights}
    (hr : rest p = rest q) (hg : first d p = first d q)
    (hk : second d p = second d q) : p = q := by
  unfold rest at hr
  unfold first at hg
  unfold second at hk
  unfold det at hd
  have h : p.h = q.h := by
    apply mul_left_cancel₀ hd
    linear_combination (kE d - 12) * (hg - 16 * hr) - (gE d - 16) * (hk - 12 * hr)
  have e : p.e = q.e := by
    apply mul_left_cancel₀ hd
    linear_combination (gH d - 16) * (hk - 12 * hr) - (kH d - 12) * (hg - 16 * hr)
  have w : p.w = q.w := by linarith
  calc
    p = ⟨p.w, p.h, p.e⟩ := rfl
    _ = q := by rw [w, h, e]

/-- Equality of the three observable numbers forces equality of the weights. -/
theorem two_boosts {d : ℕ} (hd : 5 ≤ d) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) {p q : Weights}
    (hr : rest p = rest q) (h₁ : average d x p = average d x q)
    (h₂ : average d y p = average d y q) : p = q := by
  have h5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hm : (0 : ℝ) < d - 1 := by linarith
  have ha : 0 < a d := by unfold a; positivity
  have hb : 0 < b d := by unfold b; positivity
  unfold average at h₁ h₂
  obtain ⟨hg, hk⟩ := interpolate (l := a d * first d p - a d * first d q)
    (q := b d * second d p - b d * second d q) hx hy hne
    (by linear_combination h₁ - hr) (by linear_combination h₂ - hr)
  exact moments_injective (determinant_ne hd) hr
    (mul_left_cancel₀ ha.ne' (sub_eq_zero.mp hg)) (mul_left_cancel₀ hb.ne' (sub_eq_zero.mp hk))

def tensor : Weights := ⟨1, 0, 0⟩
def mixed : Weights := ⟨0, 1, 0⟩
def electric : Weights := ⟨0, 0, 1⟩

theorem response_order {d x : ℝ} (hd : 5 ≤ d) (hx : 0 < x) :
    average d x tensor < average d x mixed ∧ average d x mixed < average d x electric := by
  have hp : 0 < d := by linarith
  have hm : 0 < d - 1 := by linarith
  have ha : 0 < a d := by unfold a; positivity
  have hb : 0 < b d := by unfold b; positivity
  have hp' : 0 < 12 / d := by positivity
  have ht : 12 / d < 3 := (div_lt_iff₀ hp).mpr (by linarith)
  have hg : 16 < gH d := by unfold gH; linarith
  have hg' : gH d < gE d := by unfold gH gE; nlinarith
  have hk : 12 < kH d := by unfold kH; linarith
  have hk' : kH d < kE d := by
    have hu : 9 < d * (d - 1) := by nlinarith
    unfold kH kE
    linarith only [mul_lt_mul_of_pos_left hu hp]
  simp only [average, rest, first, second, tensor, mixed, electric, mul_zero,
    mul_one, add_zero, zero_add]
  exact ⟨add_lt_add (add_lt_add_right (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hg ha) hx) _)
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hk hb) (pow_pos hx 2)),
    add_lt_add (add_lt_add_right (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hg' ha) hx) _)
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hk' hb) (pow_pos hx 2))⟩

/-- At each positive speed a strictly positive W/E mixture imitates pure H
at rest and under that boost, yet has strictly larger entropy. -/
theorem one_boost_ambiguous {d x : ℝ} (hd : 5 ≤ d) (hx : 0 < x) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      rest ⟨1 - t, 0, t⟩ = rest mixed ∧
      average d x ⟨1 - t, 0, t⟩ = average d x mixed ∧
      entropy d mixed < entropy d ⟨1 - t, 0, t⟩ := by
  obtain ⟨lo, hi⟩ := response_order hd hx
  have hp : 0 < d := by linarith
  have hm : 0 < d - 1 := by linarith
  have denom := sub_pos.mpr (lo.trans hi)
  let t := (average d x mixed - average d x tensor) /
    (average d x electric - average d x tensor)
  have ht : 0 < t := div_pos (sub_pos.mpr lo) denom
  have ht' : t < 1 := (div_lt_one denom).mpr (by linarith)
  refine ⟨t, ht, ht', ?_, ?_, ?_⟩
  · simp [rest, mixed]
  · calc
      _ = average d x tensor + t * (average d x electric - average d x tensor) := by
        unfold average rest first second tensor electric
        dsimp
        ring
      _ = _ := by
        unfold t
        rw [div_mul_cancel₀ _ denom.ne']
        ring
  · have hw : (d + 2) / (2 * d) < (d + 2) / 4 := by field_simp; nlinarith
    have he : (d + 2) / (2 * d) < (d + 2) / (2 * (d - 1)) := by field_simp; linarith
    simp only [entropy, mixed, mul_zero, mul_one, zero_add, add_zero]
    linarith only [mul_lt_mul_of_pos_right hw (sub_pos.mpr ht'),
      mul_lt_mul_of_pos_right he ht]

end
end GravitonReconstruction.Boosts
