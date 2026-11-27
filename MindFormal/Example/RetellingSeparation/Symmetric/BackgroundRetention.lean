import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.BackgroundClosure
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem background_clock_prefix
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H : ℝ} (hH : H ∈ Icc (0 : ℝ) horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0)
    (i : Contents) (hi : background i) :
    receiverClock s hs G hG use sourceQuery high ω i H ≤ 1/10^12 := by
  have hc : Continuous (fun u ↦ (ℛ).x u i) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  apply le_trans _ (background_integral_prefix s hs G hG use sourceQuery high ω hω hb hH hq i hi)
  unfold receiverClock
  apply intervalIntegral.integral_mono_on hH.1 (ProjectedHistory.loss_integrable (ℛ) i hH.1)
    (hc.intervalIntegrable _ _)
  intro u hu
  rw [receiver_loss]
  have hm := (actual_gain_bounds s hs G hG use sourceQuery high ω u).2
  have hx := ((ℛ).realPath u).property.1 i
  change 0 ≤ (ℛ).x u i at hx
  nlinarith

/-- Every prepared inactive-column rating link is retained on the actual
focus prefix, including the losses caused by its prompt response. -/
theorem background_inactive_preserved
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H : ℝ} (hH : H ∈ Icc (0 : ℝ) horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0)
    (i : Contents) (hi : background i) (k : Contents) (hk : preparedPresence k = 0) :
    |(ℛ).W H i k-initialRelation i k| < errorBudget/100 := by
  let A := receiverClock s hs G hG use sourceQuery high ω i H
  have hA0 : 0 ≤ A := receiverClock_nonnegative s hs G hG use sourceQuery high ω i hH.1
  have hA : A ≤ 1/10^12 := background_clock_prefix s hs G hG use sourceQuery high ω hω hb hH hq i hi
  have he0 := (Real.exp_pos (-A)).le
  have he1 : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have heL := Real.add_one_le_exp (-A)
  have hret := inactive_retention s hs G hG use sourceQuery high ω hb H hH i k hk
  have hw0 := initialRelation_nonnegative i k
  have hw8 : initialRelation i k ≤ 8 := (le_abs_self _).trans (initialRelation_bound i k)
  have hdiff : |Real.exp (-A)*initialRelation i k-initialRelation i k| ≤ 8*A := by
    rw [abs_of_nonpos (by nlinarith)]
    nlinarith [mul_le_mul_of_nonneg_right (show 1-Real.exp (-A) ≤ A by linarith) hw0,
      mul_le_mul_of_nonneg_right hw8 hA0]
  have hh := (abs_add_le ((ℛ).W H i k-Real.exp (-A)*initialRelation i k)
    (Real.exp (-A)*initialRelation i k-initialRelation i k)).trans (add_le_add hret hdiff)
  rw [sub_add_sub_cancel] at hh
  have hn : 2*innovationAllowance+8*(1/10^12 : ℝ) < errorBudget/100 := by
    norm_num [innovationAllowance,epsilon,errorBudget]
  linarith

end
end MindFormal.RetellingSeparation.Symmetric
