import MindFormal.Tools.A617Choice.TrainingDoses
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false

namespace MindFormal.A617Choice.Training
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {I : Type*} [Fintype I] [Nonempty I]

def valueReference (τ A C G μ : ℝ) (dose : I → ℝ) (t : ℝ) (i : I) : ℝ :=
  τ / A * (mean dose * (1 - Real.exp (-μ * t)) +
    C * (dose i - mean dose) * (1 - Real.exp (-G * μ * t)))

omit [Nonempty I] in
theorem valueReference_zero (τ A C G μ : ℝ) (dose : I → ℝ) :
    valueReference τ A C G μ dose 0 = 0 := by
  funext i
  simp [valueReference]

theorem valueReference_mean (τ A C G μ t : ℝ) (dose : I → ℝ) :
    mean (valueReference τ A C G μ dose t) = τ / A * mean dose * (1 - Real.exp (-μ * t)) := by
  have hc : mean (fun i ↦ dose i - mean dose) = 0 := by
    rw [mean_sub, mean_const]
    ring
  unfold valueReference
  have hm (a : ℝ) (v : I → ℝ) : mean (fun i ↦ a * v i) = a * mean v := by
    unfold mean
    rw [ ← Finset.mul_sum]
    ring
  simp_rw [mul_add]
  have hh : mean (fun i ↦ C * (dose i - mean dose) * (1 - Real.exp (-G * μ * t))) = 0 := by
    have he : (fun i ↦ C * (dose i - mean dose) * (1 - Real.exp (-G * μ * t))) =
        fun i ↦ (C * (1 - Real.exp (-G * μ * t))) * (dose i - mean dose) := by funext i; ring
    rw [he, hm, hc, mul_zero]
  simp only [mean_add, hm, mean_const, hh, mul_zero, add_zero]
  ring

omit [Nonempty I] in
/-- Exact constant/contrast reference ODE. The mean is an algebraic
projection, not an expectation of the actual nonlinear learning mind. -/
theorem valueReference_derivative (τ A C G μ : ℝ) (dose : I → ℝ) (t : ℝ) (i : I) :
    HasDerivAt (fun s ↦ valueReference τ A C G μ dose s i)
      (τ / A * (mean dose * μ * Real.exp (-μ * t) +
        C * (dose i - mean dose) * (G * μ) * Real.exp (-G * μ * t))) t := by
  have h₁ := (hasDerivAt_id t).const_mul (-μ) |>.exp
  have h₂ := (hasDerivAt_id t).const_mul (-G * μ) |>.exp
  convert (((hasDerivAt_const t (1 : ℝ)).sub h₁).const_mul (mean dose)).add
    (((hasDerivAt_const t (1 : ℝ)).sub h₂).const_mul (C * (dose i - mean dose))) |>.const_mul
      (τ / A)
    using 1 <;> dsimp [valueReference]
  all_goals ring

theorem valueReference_ode {τ A C G μ : ℝ}
    (dose : I → ℝ) (t : ℝ) (i : I) :
    HasDerivAt (fun s ↦ valueReference τ A C G μ dose s i)
      (μ * (τ / A * (mean dose + C * G * (dose i - mean dose)) -
        (mean (valueReference τ A C G μ dose t) +
          G * (valueReference τ A C G μ dose t i -
            mean (valueReference τ A C G μ dose t))))) t := by
  convert valueReference_derivative τ A C G μ dose t i using 1
  rw [valueReference_mean]
  dsimp [valueReference]
  ring

theorem valueReference_bounds {τ A C G μ t D : ℝ} (hτ : 0 ≤ τ) (hA : 0 < A)
    (hC : C ∈ Icc (0 : ℝ) 1) (hG : G ∈ Icc (0 : ℝ) 1) (hμ : 0 ≤ μ) (ht : 0 ≤ t)
    (dose : I → ℝ) (h0 : ∀ i, 0 ≤ dose i) (hD : ∀ i, dose i ≤ D) (i : I) :
    0 ≤ valueReference τ A C G μ dose t i ∧ valueReference τ A C G μ dose t i ≤ τ / A * D := by
  have hDp : 0 ≤ D := (h0 i).trans (hD i)
  have hm0 : 0 ≤ mean dose := div_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)
    (Nat.cast_nonneg _)
  have hmD : mean dose ≤ D := by
    apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card I)).2
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hD i)
    simpa [mul_comm] using hh
  let a := 1 - Real.exp (-μ * t)
  let c := C * (1 - Real.exp (-G * μ * t))
  have ha : a ∈ Icc (0 : ℝ) 1 := by
    dsimp [a]
    constructor
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    · linarith [Real.exp_pos (-μ * t)]
  have hc0 : 0 ≤ c := mul_nonneg hC.1
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hG.1 hμ])))
  have hGprod := mul_nonneg (mul_nonneg hG.1 hμ) ht
  have hGle := mul_le_mul_of_nonneg_right hG.2 (mul_nonneg hμ ht)
  have hca : c ≤ a := by
    have he : Real.exp (-μ * t) ≤ Real.exp (-G * μ * t) :=
      Real.exp_le_exp.mpr (by nlinarith [hGle])
    have hnon : 0 ≤ 1 - Real.exp (-G * μ * t) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hGprod]))
    have hh := mul_le_mul_of_nonneg_right hC.2 hnon
    dsimp [a, c]
    linarith
  have hid : valueReference τ A C G μ dose t i =
      τ / A * ((a - c) * mean dose + c * dose i) := by dsimp [valueReference, a, c]; ring
  rw [hid]
  have hp : 0 ≤ τ / A := div_nonneg hτ hA.le
  constructor
  · exact mul_nonneg hp (add_nonneg (mul_nonneg (sub_nonneg.mpr hca) hm0)
      (mul_nonneg hc0 (h0 i)))
  · apply mul_le_mul_of_nonneg_left _ hp
    have hh := add_le_add (mul_le_mul_of_nonneg_left hmD (sub_nonneg.mpr hca))
      (mul_le_mul_of_nonneg_left (hD i) hc0)
    nlinarith [mul_le_mul_of_nonneg_right ha.2 hDp]

end
end MindFormal.A617Choice.Training
