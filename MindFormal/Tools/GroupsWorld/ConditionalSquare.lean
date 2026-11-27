import MindFormal.Tools.GroupsWorld.RowProducts
set_option linter.style.header false

/-! Conditional second moments tested in the original entering information.
These lemmas construct a martingale from conditional increment energy. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

theorem martingale_setIntegral_mul_eq_sq {M : ℝ≥0 → Ω → ℝ}
    (hm : Martingale M ℱ μ) (hL : ∀ t, MemLp (M t) 2 μ)
    {a b : ℝ≥0} (hab : a ≤ b) {F : Set Ω} (hF : MeasurableSet[ℱ a] F) :
    (∫ ω in F, M b ω * M a ω ∂μ) = ∫ ω in F, M a ω ^ 2 ∂μ := by
  have hi := (hL b).integrable_mul (hL a)
  have hp := condExp_mul_of_stronglyMeasurable_right (hm.stronglyAdapted a) hi
    (hm.integrable b)
  have he := hp.trans ((hm.2 a b hab).mul (ae_eq_refl (M a)))
  change (∫ ω in F, (M b * M a) ω ∂μ) = _
  rw [← setIntegral_condExp (ℱ.le a) hi hF]
  apply setIntegral_congr_ae (ℱ.le a F hF)
  filter_upwards [he] with ω hω _
  simpa only [Pi.mul_def, sq] using hω

theorem martingale_setIntegral_increment_sq {M : ℝ≥0 → Ω → ℝ}
    (hm : Martingale M ℱ μ) (hL : ∀ t, MemLp (M t) 2 μ)
    {a b : ℝ≥0} (hab : a ≤ b) {F : Set Ω} (hF : MeasurableSet[ℱ a] F) :
    (∫ ω in F, (M b ω - M a ω) ^ 2 ∂μ) =
      (∫ ω in F, M b ω ^ 2 ∂μ) - ∫ ω in F, M a ω ^ 2 ∂μ := by
  have hb := (hL b).integrable_sq.integrableOn (s := F)
  have ha := (hL a).integrable_sq.integrableOn (s := F)
  have hp : IntegrableOn (fun ω ↦ 2 * (M b ω * M a ω)) F μ :=
    (((hL b).integrable_mul (hL a)).const_mul 2).integrableOn
  have hsum : IntegrableOn (fun ω ↦ M b ω ^ 2 + M a ω ^ 2) F μ := hb.add ha
  have he : (fun ω ↦ (M b ω - M a ω) ^ 2) =
      fun ω ↦ (M b ω ^ 2 + M a ω ^ 2) - 2 * (M b ω * M a ω) := by
    funext ω
    ring
  rw [he, integral_sub hsum hp, integral_add hb ha,
    integral_const_mul, martingale_setIntegral_mul_eq_sq hm hL hab hF]
  ring

theorem martingale_square_sub_of_conditional_energy {M A : ℝ≥0 → Ω → ℝ}
    (hm : Martingale M ℱ μ) (hL : ∀ t, MemLp (M t) 2 μ)
    (hAa : StronglyAdapted ℱ A) (hAI : ∀ t, Integrable (A t) μ)
    (hE : ∀ (a b : ℝ≥0), a ≤ b → ∀ (F : Set Ω), MeasurableSet[ℱ a] F →
      (∫ ω in F, (M b ω - M a ω) ^ 2 ∂μ) =
        ∫ ω in F, A b ω - A a ω ∂μ) :
    Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) ℱ μ := by
  have ha : StronglyAdapted ℱ (fun t ω ↦ M t ω ^ 2 - A t ω) :=
    fun t ↦ ((hm.stronglyAdapted t).pow 2).sub (hAa t)
  have hi (t : ℝ≥0) : Integrable (fun ω ↦ M t ω ^ 2 - A t ω) μ :=
    (hL t).integrable_sq.sub (hAI t)
  refine ⟨ha, fun a b hab ↦ ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le a) (hi b)
    (fun F _ _ ↦ (hi a).integrableOn) (fun F hF _ ↦ ?_)
    (ha a).aestronglyMeasurable
  have he := hE a b hab F hF
  rw [martingale_setIntegral_increment_sq hm hL hab hF,
    integral_sub (hAI b).integrableOn (hAI a).integrableOn] at he
  rw [integral_sub (hL a).integrable_sq.integrableOn (hAI a).integrableOn,
    integral_sub (hL b).integrable_sq.integrableOn (hAI b).integrableOn]
  linarith

end
end MindFormal.GroupsWorld
