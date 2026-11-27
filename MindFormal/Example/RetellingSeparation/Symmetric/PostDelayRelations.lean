import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.PostDelayIntegrals
import MindFormal.Example.RetellingSeparation.Symmetric.PostDelayDrift
import MindFormal.Tools.RetellingSeparation.NoisyComparison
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

theorem detail_change_on_prefix
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H : ℝ} (hH : H ∈ Icc delay horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0)
    (i : Contents) (hi : i = original ∨ i = replacement)
    (hW : ∀ u ∈ Icc delay H, |(ℛ).W u i cue| ≤ 40) :
    |(ℛ).W H i cue-(ℛ).W delay i cue| < errorBudget/100 := by
  have hD0 : 0 ≤ delay := by norm_num [delay,questionLength,epsilon]
  have hH0 : H ∈ Icc (0 : ℝ) horizon := ⟨hD0.trans hH.1,hH.2⟩
  let D := fun u ↦ assembledDrift (ℛ).data ((ℛ).input u) ((ℛ).pulse u) ((ℛ).state u) (.inl (i,cue))
  let F := fun u ↦ 41*(ℛ).x u i+40*(ℛ).x u cue+8*(ℛ).x u source+
    (200*epsilon+100*innovationAllowance)
  have hc (k : Contents) : Continuous (fun u ↦ (ℛ).x u k) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have hxi := (hc i).intervalIntegrable (μ := volume) delay H
  have hxc := (hc cue).intervalIntegrable (μ := volume) delay H
  have hxs := (hc source).intervalIntegrable (μ := volume) delay H
  have hFi : IntervalIntegrable F volume delay H :=
    (((hxi.const_mul 41).add (hxc.const_mul 40)).add (hxs.const_mul 8)).add intervalIntegrable_const
  have hh := increment_bill hH.1 (fun u ↦ (ℛ).W u i cue) D
    (fun u ↦ (ℛ).driver u.toNNReal (.inl (i,cue))) F
    (physicalGlobal_drift_coordinate_integrable (ℛ) _ hD0 hH.1) hFi
    (fun u hu ↦ hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans hH.2)) _)
    (physicalGlobal_increment (ℛ) (.inl (i,cue)) rfl hD0 hH.1) (by
      intro u hu
      have hd := detail_drift_after_delay s hs G hG use sourceQuery high ω hω hb u
        ⟨hu.1,hu.2.trans hH.2⟩ (hq u ⟨hD0.trans hu.1,hu.2⟩) i hi (hW u hu)
      dsimp only [D,F]
      convert hd using 1 ; ring)
  dsimp only [F] at hh
  rw [intervalIntegral.integral_add (((hxi.const_mul 41).add (hxc.const_mul 40)).add
      (hxs.const_mul 8)) intervalIntegrable_const,
    intervalIntegral.integral_add ((hxi.const_mul 41).add (hxc.const_mul 40)) (hxs.const_mul 8),
    intervalIntegral.integral_add (hxi.const_mul 41) (hxc.const_mul 40),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at hh
  have hI := detail_activity_tail s hs G hG use sourceQuery high ω hω hb hH hq i hi hW
  have hC := nonmotor_tail_integral s hs G hG use sourceQuery high ω hω hb hH0 hD0 hq cue
    (by norm_num [background,cue,event,original,replacement])
    (by norm_num [ratingMotor,cue,highOne,lowOne,highTwo,lowTwo])
  have hS := nonmotor_tail_integral s hs G hG use sourceQuery high ω hω hb hH0 hD0 hq source
    (by norm_num [background,source,event,original,replacement])
    (by norm_num [ratingMotor,source,highOne,lowOne,highTwo,lowTwo])
  have hH301 : H ≤ 301 := hH.2
  have hlen : H-delay ≤ 301 := by linarith
  norm_num [epsilon,innovationAllowance,errorBudget] at *
  linarith

theorem detail_cue_prefix_enclosure
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H : ℝ} (hH : H ∈ Icc delay horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0)
    (i : Contents) (hi : i = original ∨ i = replacement) (he : |(ℛ).W delay i cue| < 39) :
    ∀ t ∈ Icc delay H, |(ℛ).W t i cue| < 40 := by
  have hc : Continuous (fun t ↦ |(ℛ).W t i cue|-40) := by
    unfold PhysicalGlobalData.W mindRelation
    fun_prop
  have hh := strict_enclosure_from (fun (_ : Unit) t ↦ |(ℛ).W t i cue|-40)
    (fun _ ↦ hc) (by intro _; linarith) (by
      intro t ht hpre _
      have htH : t ∈ Icc delay horizon := ⟨ht.1,ht.2.trans hH.2⟩
      have hq' : ∀ u ∈ Icc (0 : ℝ) t, ∀ k, (ℛ).pulse u k = if k = event then 1 else 0 :=
        fun u hu k ↦ hq u ⟨hu.1,hu.2.trans ht.2⟩ k
      have hW : ∀ u ∈ Icc delay t, |(ℛ).W u i cue| ≤ 40 := by
        intro u hu
        have hz := hpre u hu ()
        change |(ℛ).W u i cue|-40 ≤ 0 at hz
        linarith
      have hchange := detail_change_on_prefix s hs G hG use sourceQuery high ω hω hb htH hq' i hi hW
      have hx : |(ℛ).W t i cue| ≤ |(ℛ).W t i cue-(ℛ).W delay i cue|+|(ℛ).W delay i cue| := by
        have hz := abs_add_le ((ℛ).W t i cue-(ℛ).W delay i cue) ((ℛ).W delay i cue)
        simpa only [sub_add_cancel] using hz
      have hn : errorBudget/100 < (1 : ℝ) := by norm_num [errorBudget,epsilon]
      linarith)
  intro t ht
  have hz := hh t ht ()
  change |(ℛ).W t i cue|-40 < 0 at hz
  linarith

/-- The complete post-delay change is derived, rather than provided as
an enclosure, for the actual prefix of the original run through time 301. -/
theorem detail_cue_preserved_after_delay
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {H : ℝ} (hH : H ∈ Icc delay horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) H, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0)
    (i : Contents) (hi : i = original ∨ i = replacement) (he : |(ℛ).W delay i cue| < 39) :
    |(ℛ).W H i cue-(ℛ).W delay i cue| < errorBudget/100 :=
  detail_change_on_prefix s hs G hG use sourceQuery high ω hω hb hH hq i hi
    (fun u hu ↦ (detail_cue_prefix_enclosure s hs G hG use sourceQuery high ω hω hb hH hq i hi he
      u hu).le)

end
end MindFormal.RetellingSeparation.Symmetric
