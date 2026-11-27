import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.QuestionPool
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

theorem question_background_restart
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Ico delay 100)
    (hp : ∀ u ∈ Icc delay t, ∀ k, background k → k ≠ questionCue sourceQuery →
      questionRaw s hs G hG use sourceQuery high ω u k ≤ 0)
    (i : Contents) (hi : background i) (hiq : i ≠ questionCue sourceQuery) :
    (ℛ).x t i ≤ 13*innovationAllowance := by
  have hD0 : 0 ≤ delay := by norm_num [delay,questionLength,epsilon]
  have htH : t ≤ horizon := ht.2.le.trans (by norm_num [horizon])
  have hh := zero_target_restart_tight (ℛ) i hD0 ht.1 allowance_pos.le
    (by
      intro u hu
      apply zero_target_of_raw_nonpos s hs G hG use sourceQuery high ω u i
      rw [← questionRaw_actual s hs G hG use sourceQuery high ω hω hb u
        ⟨hu.1.le,hu.2.trans_lt ht.2⟩ i]
      exact hp u ⟨hu.1.le,hu.2⟩ i hi hiq)
    (fun u hu ↦ hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans htH)) _)
  have he : Real.exp (-(ℛ).data.activity.ν*(t-delay)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (ℛ).data.activity.ν_pos.le) (sub_nonneg.mpr ht.1))
  have hi0 := delay_background_entry s hs G hG use sourceQuery high ω hω hb i hi
  change (ℛ).x t i ≤ (ℛ).x delay i*Real.exp (-(ℛ).data.activity.ν*(t-delay))+
    4*innovationAllowance at hh
  have hprod := mul_le_mul hi0 he (Real.exp_pos _).le (by positivity [allowance_pos])
  linarith

end
end MindFormal.RetellingSeparation.Symmetric
