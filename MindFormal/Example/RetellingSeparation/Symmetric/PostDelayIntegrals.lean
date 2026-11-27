import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.PostDelayInput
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

theorem activity_integral_tail_le (i : Contents) {a t : ℝ} (ha : 0 ≤ a) :
    (∫ u in a..t,(ℛ).x u i) ≤ (∫ u in (0 : ℝ)..t,(ℛ).x u i) := by
  have hc : Continuous (fun u ↦ (ℛ).x u i) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hI := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a t)
  have h0 : 0 ≤ ∫ u in (0 : ℝ)..a,(ℛ).x u i :=
    intervalIntegral.integral_nonneg ha (fun u _ ↦ ((ℛ).realPath u).property.1 i)
  linarith

theorem nonmotor_tail_integral
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H a : ℝ} (hH : H ∈ Icc (0 : ℝ) horizon) (ha : 0 ≤ a)
    (hq : ∀ u ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0)
    (i : Contents) (hi : background i) (hm : ¬ratingMotor i) :
    (∫ u in a..H,(ℛ).x u i) ≤ 1000*epsilon+1000*innovationAllowance := by
  apply (activity_integral_tail_le s hs G hG use sourceQuery high ω i ha).trans
  exact nonmotor_activity_integral s hs G hG use sourceQuery high ω hω hb H hH hq
    (fun u hu k hk ↦ (background_cue_prefix s hs G hG use sourceQuery high ω hω hb hH hq u hu k
      hk).le)
    i hi hm

/-- A detail has no external drive after the open question starts. Its
remaining accumulated activity is paid by the actual cue/source activities,
with its entry transient and all original innovation terms retained. -/
theorem detail_activity_tail
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H : ℝ} (hH : H ∈ Icc delay horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0)
    (i : Contents) (hi : i = original ∨ i = replacement)
    (hW : ∀ u ∈ Icc delay H, |(ℛ).W u i cue| ≤ 40) :
    (∫ u in delay..H,(ℛ).x u i) ≤ 1/10^12 := by
  have hD0 : 0 ≤ delay := by norm_num [delay,questionLength,epsilon]
  have hH0 : H ∈ Icc (0 : ℝ) horizon := ⟨hD0.trans hH.1,hH.2⟩
  have hc (k : Contents) : Continuous (fun u ↦ (ℛ).x u k) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  let F := fun u ↦ 40*(ℛ).x u cue+8*(ℛ).x u source+10^5*epsilon
  have hF : IntervalIntegrable F volume delay H :=
    ((((hc cue).intervalIntegrable _ _).const_mul _).add
      (((hc source).intervalIntegrable _ _).const_mul _)).add intervalIntegrable_const
  have hTi : IntervalIntegrable ((ℛ).target i) volume delay H :=
    ((ℛ).target_integrable i hH0.1).mono_set (by
      rw [uIcc_of_le hH.1,uIcc_of_le hH0.1]
      exact Icc_subset_Icc hD0 le_rfl)
  have hT := intervalIntegral.integral_mono_on (μ := volume) hH.1 hTi hF (by
    intro u hu
    exact detail_target_after_delay s hs G hG use sourceQuery high ω hω hb u
      ⟨hu.1,hu.2.trans hH.2⟩ (hq u ⟨hD0.trans hu.1,hu.2⟩) i hi (hW u hu))
  dsimp only [F] at hT
  rw [intervalIntegral.integral_add ((((hc cue).intervalIntegrable _ _).const_mul _).add
    (((hc source).intervalIntegrable _ _).const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_add (((hc cue).intervalIntegrable _ _).const_mul _)
      (((hc source).intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul] at hT
  have hcue := nonmotor_tail_integral s hs G hG use sourceQuery high ω hω hb hH0 hD0 hq cue
    (by norm_num [background,cue,event,original,replacement])
    (by norm_num [ratingMotor,cue,highOne,lowOne,highTwo,lowTwo])
  have hsource := nonmotor_tail_integral s hs G hG use sourceQuery high ω hω hb hH0 hD0 hq source
    (by norm_num [background,source,event,original,replacement])
    (by norm_num [ratingMotor,source,highOne,lowOne,highTwo,lowTwo])
  have hx := activity_integral_bound (ℛ) i hD0 hH.1 (by
    intro u hu
    exact hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans hH.2)) _)
  change (∫ u in delay..H,(ℛ).x u i) ≤
    ((ℛ).x delay i+2*innovationAllowance)/((10^20 : ℚ) : ℝ)+
      (∫ u in delay..H,(ℛ).target i u)+2*innovationAllowance*(H-delay) at hx
  have hcap := (activity_cap s hs G hG use sourceQuery high ω hb delay
    ⟨hD0,hH.1.trans hH.2⟩ i).2
  have hH301 : H ≤ 301 := hH.2
  have hlen : H-delay ≤ 301 := by linarith
  norm_num [epsilon,innovationAllowance] at *
  linarith

end
end MindFormal.RetellingSeparation.Symmetric
