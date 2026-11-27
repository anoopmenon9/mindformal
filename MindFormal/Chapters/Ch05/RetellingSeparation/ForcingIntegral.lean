import MindFormal.Example.RetellingSeparation.Experiment
import MindFormal.Chapters.Ch05.RetellingOwn
set_option linter.style.header false
namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

def attenuatedForcing (R : PhysicalGlobalData 15 1 Unit Unit) (t : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..t,doseKernel (Retelling.detailLoss R original cue) t u *
    Retelling.detailForcing R original replacement cue u

/-- Both original relation innovations pay their pathwise attenuation bill.
The endpoint retention is never moved inside an expectation. -/
theorem attenuated_forcing_error (E : StateExperiment Ω 15 1 Unit Unit Sources)
    (ω : Ω) {t : ℝ} (ht : 0 ≤ t) (noise : ℝ) (hn : 0 ≤ noise)
    (hb : ∀ u ∈ Icc (0 : ℝ) t, ∀ c, |(E.supportHistory ω).driver u.toNNReal c| ≤ noise)
    (hz : Retelling.detail (E.supportHistory ω) original replacement cue 0 = 0) :
    |Retelling.detail (E.supportHistory ω) original replacement cue t-
      attenuatedForcing (E.supportHistory ω) t| ≤ 4*noise := by
  let R := E.supportHistory ω
  have hξ (u : ℝ) (hu : u ∈ Icc (0:ℝ) t) :
      |Retelling.detailNoise R original replacement cue u| ≤ 2*noise := by
    exact (abs_sub _ _).trans (by linarith [hb u hu (.inl (original,cue)),hb u hu (.inl
      (replacement,cue))])
  have hn' := damped_noise_bound ht
    (Retelling.detailLoss_integrable R original cue ht)
    (fun u _ ↦ Retelling.own_detailLoss_nonneg E ω original cue u)
    (Retelling.detailNoise_continuous R original replacement cue).continuousOn
    (by simpa only [Real.norm_eq_abs] using hξ)
  simp only [Real.norm_eq_abs,smul_eq_mul] at hn'
  have he := Retelling.detail_history R original replacement cue ht
  rw [hz,mul_zero,zero_add] at he
  change Retelling.detail R original replacement cue t=attenuatedForcing R t+_ at he
  rw [he,add_sub_cancel_left]
  have hret : 0 ≤ doseRetention (Retelling.detailLoss R original cue) t := (Real.exp_pos _).le
  exact hn'.trans (by nlinarith [mul_nonneg hret hn])
end
end MindFormal.RetellingSeparation
