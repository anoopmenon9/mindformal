import MindFormal.Chapters.Ch20.OmissionTests.L84.SelfFeedback
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option linter.style.header false

/-! Closed full-II rows for the single-question exposure used in the
04.18 nonemptiness construction. These are deterministic reference rows;
their actual noisy continuation still requires the paired event certificate. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set
open scoped BigOperators

def exposureLink (k w0 t : ℝ) : ℝ := w0 * Real.exp (-k * t)

/-- Response of the self-coordinate to the decaying answer prediction. -/
def twoRateKernel (A k t : ℝ) : ℝ :=
  (Real.exp (-k * t) - Real.exp (-A * t)) / (A - k)

def exposureSelf (A k F G w0 W0 t : ℝ) : ℝ :=
  F / A + (W0 - F / A) * Real.exp (-A * t) + G * w0 * twoRateKernel A k t

theorem exposureLink_zero (k w0 : ℝ) : exposureLink k w0 0 = w0 := by
  simp [exposureLink]

theorem exposureLink_derivative (k w0 t : ℝ) :
    HasDerivAt (exposureLink k w0) (-k * exposureLink k w0 t) t := by
  convert (((hasDerivAt_id t).const_mul (-k)).exp.const_mul w0) using 1
  · rfl
  · dsimp only [exposureLink, id_eq]
    ring

theorem twoRateKernel_zero (A k : ℝ) : twoRateKernel A k 0 = 0 := by
  simp [twoRateKernel]

theorem twoRateKernel_derivative {A k : ℝ} (hAk : A ≠ k) (t : ℝ) :
    HasDerivAt (twoRateKernel A k)
      (Real.exp (-k * t) - A * twoRateKernel A k t) t := by
  have h := ((((hasDerivAt_id t).const_mul (-k)).exp).sub
    (((hasDerivAt_id t).const_mul (-A)).exp)).div_const (A - k)
  convert h using 1
  · rfl
  · dsimp only [twoRateKernel, id_eq]
    field_simp [sub_ne_zero.mpr hAk]
    ring

theorem twoRateKernel_nonneg {A k t : ℝ} (hAk : k < A) (ht : 0 ≤ t) :
    0 ≤ twoRateKernel A k t := by
  apply div_nonneg _ (sub_pos.mpr hAk).le
  exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))

theorem twoRateKernel_upper {A k t : ℝ} (hAk : k < A) (ht : 0 ≤ t)
    (hk : 0 ≤ k) : twoRateKernel A k t ≤ 1 / (A - k) := by
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr hAk).le
  have he := Real.exp_le_one_iff.mpr (show -k * t ≤ 0 by nlinarith)
  linarith [Real.exp_pos (-A * t)]

theorem exposureSelf_zero (A k F G w0 W0 : ℝ) :
    exposureSelf A k F G w0 W0 0 = W0 := by
  simp [exposureSelf, twoRateKernel_zero]

/-- This derivative keeps the forcing from the answer's entire current
prediction; the self-coordinate has an additional prediction loss. -/
theorem exposureSelf_derivative {A k F G w0 W0 : ℝ}
    (hA : A ≠ 0) (hAk : A ≠ k) (t : ℝ) :
    HasDerivAt (exposureSelf A k F G w0 W0)
      (F + G * exposureLink k w0 t - A * exposureSelf A k F G w0 W0 t) t := by
  have h := (((((hasDerivAt_id t).const_mul (-A)).exp.const_mul
    (W0 - F / A)).const_add (F / A)).add
      ((twoRateKernel_derivative hAk t).const_mul (G * w0)))
  convert h using 1
  · rfl
  · dsimp only [exposureSelf, exposureLink, id_eq]
    field_simp [hA]
    ring

theorem exposureSelf_nonneg {A k F G w0 W0 t : ℝ}
    (hA : 0 < A) (hAk : k < A)
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hw0 : 0 ≤ w0) (hW0 : 0 ≤ W0) (ht : 0 ≤ t) :
    0 ≤ exposureSelf A k F G w0 W0 t := by
  have he : Real.exp (-A * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hbase : 0 ≤ F / A * (1 - Real.exp (-A * t)) + W0 * Real.exp (-A * t) :=
    add_nonneg (mul_nonneg (div_nonneg hF hA.le) (sub_nonneg.mpr he))
      (mul_nonneg hW0 (Real.exp_pos _).le)
  have htail := mul_nonneg (mul_nonneg hG hw0) (twoRateKernel_nonneg hAk ht)
  unfold exposureSelf
  nlinarith

/-- A uniform self-link cap independent of the length of examination.
This is the bounded self-feedback alternative to freezing the source row. -/
theorem exposureSelf_upper {A k F G w0 W0 t : ℝ}
    (hA : 0 < A) (hk : 0 ≤ k) (hAk : k < A)
    (hG : 0 ≤ G) (hw0 : 0 ≤ w0) (ht : 0 ≤ t) :
    exposureSelf A k F G w0 W0 t ≤ max W0 (F / A) + G * w0 / (A - k) := by
  have he0 := (Real.exp_pos (-A * t)).le
  have he1 : Real.exp (-A * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hl := mul_le_mul_of_nonneg_right (le_max_left W0 (F / A)) he0
  have hr := mul_le_mul_of_nonneg_right (le_max_right W0 (F / A))
    (sub_nonneg.mpr he1)
  have htail := mul_le_mul_of_nonneg_left (twoRateKernel_upper hAk ht hk)
    (mul_nonneg hG hw0)
  unfold exposureSelf
  rw [mul_one_div] at htail
  linarith

def exposureRate (m β a : ℝ) : ℝ := m * (1 - β) * a ^ 2
def selfRate (m β a : ℝ) : ℝ := m * (2 * (1 - β) * a ^ 2 + β * a)
def selfConstant (m β a κ σ residue : ℝ) : ℝ :=
  m * a * ((1 - β) * (κ * σ - residue * a) + β * a)
def selfCoupling (m β a κ : ℝ) : ℝ := κ * exposureRate m β a

/-- The two rates remain distinct with both II writers present. -/
theorem exposure_rates {m β a : ℝ} (hm : 0 < m) (hβ : 0 < β)
    (hβ1 : β < 1) (ha : 0 < a) :
    0 < exposureRate m β a ∧ exposureRate m β a < selfRate m β a := by
  unfold exposureRate selfRate
  have h0 := mul_pos (mul_pos hm (sub_pos.mpr hβ1)) (sq_pos_of_pos ha)
  have h1 := mul_pos (mul_pos hm hβ) ha
  constructor
  · exact h0
  · nlinarith

/-- Full self writer for a cue held active by its known received input.
The compensation pays both the self prediction and the answer prediction. -/
theorem self_writer_identity (m β a κ σ residue w W : ℝ) :
    ((1 - β) * a * (κ * (σ + w * a) - W * a - residue * a - W * a) +
      β * a * (a - W)) * m =
    selfConstant m β a κ σ residue + selfCoupling m β a κ * w - selfRate m β a * W := by
  unfold selfConstant selfCoupling exposureRate selfRate
  ring

/-- An inactive answer with zero external drive weakens exactly, while
the binding term is evaluated at zero receiver activity rather than removed. -/
theorem answer_writer_identity (m β a w : ℝ) :
    ((1 - β) * a * (0 - w * a) + β * 0 * (a - w)) * m =
      -exposureRate m β a * w := by
  unfold exposureRate
  ring

end
end MindFormal.OmissionTests.L84
