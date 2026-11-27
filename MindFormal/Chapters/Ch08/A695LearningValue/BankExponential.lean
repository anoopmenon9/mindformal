import MindFormal.Chapters.Ch08.A695LearningValue.BankAssembly

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

theorem forcing_convolution_exponential {chi chi0 : ℝ} (hne : chi ≠ chi0) (B t : ℝ) :
    (∫ s in (0 : ℝ)..t, Real.exp (-chi * (t - s)) * (B * Real.exp (-chi0 * s))) =
      B * (Real.exp (-chi0 * t) - Real.exp (-chi * t)) / (chi - chi0) := by
  have he (s : ℝ) : Real.exp (-chi * (t - s)) * (B * Real.exp (-chi0 * s)) =
      (B * Real.exp (-chi * t)) * Real.exp ((chi - chi0) * s) := by
    calc
      _ = B * (Real.exp (-chi * (t - s)) * Real.exp (-chi0 * s)) := by ring
      _ = B * Real.exp (-chi * t + (chi - chi0) * s) := by
        rw [← Real.exp_add]
        congr 2
        ring
      _ = _ := by rw [Real.exp_add]; ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_eq_expQuotient]
  simp only [expQuotient, sub_eq_zero, hne, ↓reduceIte]
  have he : Real.exp (-chi * t) * Real.exp ((chi - chi0) * t) = Real.exp (-chi0 * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  field_simp [sub_ne_zero.mpr hne]
  simp only [neg_mul, mul_comm t] at he ⊢
  linear_combination B * he

theorem forcing_exponential_tail {chi0 : ℝ} (hc : 0 < chi0) (B t : ℝ) :
    (∫ s in Ioi t, B * Real.exp (-chi0 * s)) = B * Real.exp (-chi0 * t) / chi0 := by
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hc)]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ExponentialBankRate (eta tau Kinf : ℝ) (v C D : ℝ → E) (F : E) (K : ℝ → ℝ) : Prop :=
  ∀ chi0 B0 : ℝ, 0 < chi0 →
    (∀ s ∈ Ici (0 : ℝ), ‖endogenousWriterDefect eta tau Kinf v C D F K s‖ ≤
      B0 * Real.exp (-chi0 * s)) →
    ∀ t ∈ Ici (0 : ℝ), ‖v t - selectedBank eta tau Kinf v C D F K‖ ≤
      Real.exp (-(eta * ‖F‖ ^ 2 / tau) * t) *
        ‖bankParallel F (v 0 - endogenousCalibrated tau Kinf F)‖ +
      (if eta * ‖F‖ ^ 2 / tau = chi0 then B0 * t * Real.exp (-chi0 * t)
       else B0 * (Real.exp (-chi0 * t) - Real.exp (-(eta * ‖F‖ ^ 2 / tau) * t)) /
         (eta * ‖F‖ ^ 2 / tau - chi0)) + B0 * Real.exp (-chi0 * t) / chi0

theorem selected_bank_exponential_rate {eta tau Kinf chi0 B0 : ℝ}
    (v C D : ℝ → E) (F : E) (K : ℝ → ℝ)
    (S : BankSettlement eta tau Kinf v C D F K) (hc : 0 < chi0)
    (hbudget : ∀ s ∈ Ici (0 : ℝ), ‖endogenousWriterDefect eta tau Kinf v C D F K s‖ ≤
      B0 * Real.exp (-chi0 * s)) :
    ∀ t ∈ Ici (0 : ℝ), ‖v t - selectedBank eta tau Kinf v C D F K‖ ≤
      Real.exp (-(eta * ‖F‖ ^ 2 / tau) * t) *
        ‖bankParallel F (v 0 - endogenousCalibrated tau Kinf F)‖ +
      (if eta * ‖F‖ ^ 2 / tau = chi0 then B0 * t * Real.exp (-chi0 * t)
       else B0 * (Real.exp (-chi0 * t) - Real.exp (-(eta * ‖F‖ ^ 2 / tau) * t)) /
         (eta * ‖F‖ ^ 2 / tau - chi0)) + B0 * Real.exp (-chi0 * t) / chi0 := by
  intro t ht0
  let eps := endogenousWriterDefect eta tau Kinf v C D F K
  let chi := eta * ‖F‖ ^ 2 / tau
  have hn : IntegrableOn (fun s ↦ ‖eps s‖) (Ici 0) := S.defect_integrable.norm
  have hni : IntervalIntegrable (fun s ↦ ‖eps s‖) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr (hn.mono_set Icc_subset_Ici_self)
  have hbudgeti : IntervalIntegrable (fun s ↦ B0 * Real.exp (-chi0 * s)) volume 0 t :=
    (by fun_prop : Continuous (fun s : ℝ ↦ B0 * Real.exp (-chi0 * s))).intervalIntegrable _ _
  have hp : (∫ s in (0 : ℝ)..t, Real.exp (-chi * (t - s)) * ‖eps s‖) ≤
      ∫ s in (0 : ℝ)..t, Real.exp (-chi * (t - s)) * (B0 * Real.exp (-chi0 * s)) := by
    apply intervalIntegral.integral_mono_on ht0
      (hni.continuousOn_mul (by fun_prop)) (hbudgeti.continuousOn_mul (by fun_prop))
    intro s hs
    exact mul_le_mul_of_nonneg_left (hbudget s hs.1) (Real.exp_pos _).le
  have hq : (∫ s in Ioi t, ‖eps s‖) ≤ ∫ s in Ioi t, B0 * Real.exp (-chi0 * s) := by
    have hnt : IntegrableOn (fun s ↦ ‖eps s‖) (Ioi t) :=
      hn.mono_set (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht0))
    apply setIntegral_mono_on hnt
      ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) t).const_mul B0) measurableSet_Ioi
    intro s hs
    apply hbudget s
    change (0 : ℝ) ≤ s
    exact le_trans ht0 (le_of_lt hs)
  rw [forcing_exponential_tail hc] at hq
  have hp' : (∫ s in (0 : ℝ)..t, Real.exp (-chi * (t - s)) * ‖eps s‖) ≤
      if chi = chi0 then B0 * t * Real.exp (-chi0 * t)
      else B0 * (Real.exp (-chi0 * t) - Real.exp (-chi * t)) / (chi - chi0) := by
    split_ifs with h
    · simpa only [h, endogenous_resonant_convolution] using hp
    · simpa only [forcing_convolution_exponential h] using hp
  have hr := S.rate t ht0
  dsimp only [chi, eps] at hp' hq
  linarith only [hr, hp', hq]

end
end MindFormal.A695LearningValue
