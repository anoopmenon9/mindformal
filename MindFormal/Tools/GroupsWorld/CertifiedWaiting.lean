import MindFormal.Tools.BinaryInformation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Measure.Real
set_option linter.style.header false

/-! GW1.14–15 on the actual certified survivor event. The tested history
is measurable at entry; future certificate survival is never conditioned on. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem certified_survival_step {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {E next opportunity : Set Ω} (hE : MeasurableSet[m] E)
    (hO : MeasurableSet[mΩ] opportunity) (hn : next ⊆ E \ opportunity) {p : ℝ}
    (hp : ∀ᵐ ω ∂μ, ω ∈ E → p ≤ μ[opportunity.indicator (1 : Ω → ℝ) | m] ω) :
    μ.real next ≤ (1 - p) * μ.real E := by
  have hi : Integrable (opportunity.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hO
  have hl : p * μ.real E ≤ μ.real (E ∩ opportunity) := by
    have hce : ∫ ω in E, μ[opportunity.indicator (1 : Ω → ℝ) | m] ω ∂μ =
        μ.real (E ∩ opportunity) := by
      rw [setIntegral_condExp hm hi hE, setIntegral_indicator hO]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
    have hb : (∫ _ in E, p ∂μ) ≤
        ∫ ω in E, μ[opportunity.indicator (1 : Ω → ℝ) | m] ω ∂μ := by
      apply integral_mono_ae (integrable_const p) integrable_condExp.integrableOn
      exact (ae_restrict_iff' (hm _ hE)).mpr hp
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hb
    exact hb.trans_eq hce
  have hd := measureReal_inter_add_sdiff (μ := μ) (s := E) hO
  have hn' := measureReal_mono (μ := μ) hn
  nlinarith

theorem certified_survival_product (E : ℕ → Set Ω) (p : ℕ → ℝ)
    (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1)
    (hstep : ∀ k, μ.real (E (k + 1)) ≤ (1 - p k) * μ.real (E k)) (m : ℕ) :
    μ.real (E m) ≤ ∏ k ∈ Finset.range m, (1 - p k) := by
  induction m with
  | zero => simpa only [Finset.range_zero, Finset.prod_empty] using
      (measureReal_le_one (μ := μ) (s := E 0))
  | succ m ih =>
    rw [Finset.prod_range_succ]
    exact (hstep m).trans ((mul_le_mul_of_nonneg_left ih
      (sub_nonneg.mpr (hp m).2)).trans_eq (mul_comm _ _))

theorem certificate_failure_once {E wrong failed : Set Ω} {product epsilon : ℝ}
    (hc : wrong ⊆ E ∪ failed) (hE : μ.real E ≤ product)
    (hf : μ.real failed ≤ epsilon) : μ.real wrong ≤ product + epsilon :=
  (measureReal_mono hc).trans ((measureReal_union_le _ _).trans (add_le_add hE hf))

variable {Y : Type*} [MeasurableSpace Y]

theorem target_owner_totalVariation (ν ξ : Measure Y)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] (target : Y) :
    Page.totalVariation ν ξ ≤ min 1
      (ν.real {y | y ≠ target} + ξ.real {y | y ≠ target}) := by
  let bad : Set Y := {y | y ≠ target}
  have hbound (S : Set Y) (hS : MeasurableSet S) :
      |ν.real S - ξ.real S| ≤ ν.real bad + ξ.real bad := by
    have small (T : Set Y) (hT : target ∉ T) :
        |ν.real T - ξ.real T| ≤ ν.real bad + ξ.real bad := by
      have hsub : T ⊆ bad := fun y hy hyt ↦ hT (hyt ▸ hy)
      have hν := measureReal_mono (μ := ν) hsub
      have hξ := measureReal_mono (μ := ξ) hsub
      exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := ν) (s := T)],
        by linarith [measureReal_nonneg (μ := ξ) (s := T)]⟩
    by_cases ht : target ∈ S
    · have h := small Sᶜ (by simpa only [mem_compl_iff, not_not] using ht)
      have hn := probReal_add_probReal_compl (μ := ν) hS
      have hx := probReal_add_probReal_compl (μ := ξ) hS
      have he : ν.real S - ξ.real S = -(ν.real Sᶜ - ξ.real Sᶜ) := by linarith
      simpa only [he, abs_neg] using h
    · exact small S ht
  have ha := (Page.totalVariation_attained ν ξ).1
  have hd := hbound (Page.densityDecision ν ξ) (Page.densityDecision_measurable ν ξ)
  apply le_min
  · rw [ha]
    linarith [measureReal_le_one (μ := ξ) (s := Page.densityDecision ν ξ),
      measureReal_nonneg (μ := ν) (s := Page.densityDecision ν ξ)]
  · rw [ha]
    calc
      _ ≤ |ξ.real (Page.densityDecision ν ξ) - ν.real (Page.densityDecision ν ξ)| :=
        le_abs_self _
      _ = |ν.real (Page.densityDecision ν ξ) - ξ.real (Page.densityDecision ν ξ)| :=
        abs_sub_comm _ _
      _ ≤ _ := hd

end
end MindFormal.GroupsWorld
