import MindFormal.Example.A617Judgment.SequentialMargins
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment.Sequential
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Noise → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B} {ω : Ω}

namespace PathCertificate

section Baseline
variable {different : Bool} {r : Native different false hB} {L : r.Regulator}
  (C : PathCertificate L ω)

theorem baseline_feature {t : ℝ} (ht : t ∈ Icc 1 (11 / 5 : ℝ)) :
    619 / 1000 ≤ mindActivity (C.path.state t) 4 ∧
    mindActivity (C.path.state t) 4 ≤ 951 / 1000 := by
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have hb := sharp_activity_bounds C.path 4 ht0
    (fun s hs ↦ C.noise _ _ (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans ht.2)))
    (a:=7 / 10) (b:=19 / 20) (fun s hs ↦ by
      simpa using C.fine_target ⟨hs.1,hs.2.trans ht.2⟩
        (fine_checked.2.1 different (stage s)))
  rw [C.nu,C.initial] at hb
  norm_num [mindActivity,start,RedundantPrice.held] at hb
  have hu : Real.exp (-t) ≤ 2 / 5 :=
    (Real.exp_le_exp.mpr (by linarith [ht.1] : -t ≤ -1)).trans exp_neg_one_upper
  have hl := (Real.exp_pos (-t)).le
  simp only [mindActivity]
  constructor <;> linarith [hb.1,hb.2]

theorem baseline_feature_distance :
    |mindActivity (C.path.state 1) 4 - mindActivity (C.path.state (21 / 10)) 4| < 1 / 3 := by
  have h0 := C.baseline_feature (by norm_num : (1 : ℝ) ∈ Icc 1 (11 / 5 : ℝ))
  have h1 := C.baseline_feature (by norm_num : (21 / 10 : ℝ) ∈ Icc 1 (11 / 5 : ℝ))
  apply abs_lt.mpr
  constructor <;> linarith [h0.1,h0.2,h1.1,h1.2]
end Baseline

section Boosted
variable {r : Native true true hB} {L : r.Regulator} (C : PathCertificate L ω)

theorem boosted_first_feature : 3 / 4 ≤ mindActivity (C.path.state 1) 4 := by
  have he := C.convolution_error 4 (by norm_num : (1 : ℝ) ∈ Icc 0 (11 / 5 : ℝ))
  norm_num [mindActivity,start] at he
  have hf : ∀ s ∈ Icc 0 (1 : ℝ), pulse (99 / 100) (99 / 100) s ≤ C.path.target 4 s := by
    intro s hs
    by_cases hcut : (99 / 100 : ℝ) < s
    · simpa [pulse,Page.stepJump,hcut] using (C.path.target_bounds 4 s).1
    · have hs1 : s < 1 := by linarith
      have hk : stage s = 0 := by simp [stage,hs1]
      have hc := (broad_checked true true (stage s)).2.2.2 rfl
      have hh := (C.broad_target ⟨hs.1,by linarith [hs.2]⟩ hc).1
      simpa [pulse,Page.stepJump,hcut,hk] using hh
  have hm := expConv_mono (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1)
    (le_refl (1 / 2 : ℝ)) (pulse_integrable (99 / 100) (99 / 100) 1)
    (C.path.target_integrable 4 (by norm_num)) hf
  rw [expConv_start,pulse_convolution (by norm_num) (by norm_num)] at hm
  norm_num at hm
  have hl := Real.add_one_le_exp (-(1 / 100 : ℝ))
  simp only [mindActivity]
  nlinarith [(abs_le.mp he).1,exp_neg_one_upper]

theorem boosted_second_feature : mindActivity (C.path.state (21 / 10)) 4 ≤ 401 / 1000 := by
  have he := C.convolution_error 4
    (by norm_num : (21 / 10 : ℝ) ∈ Icc 0 (11 / 5 : ℝ))
  norm_num [mindActivity,start] at he
  have hf : ∀ s ∈ Icc 0 (21 / 10 : ℝ), C.path.target 4 s ≤ pulse 1 1 s := by
    intro s hs
    by_cases hcut : (1 : ℝ) < s
    · have hk : stage s≠0 := by
        unfold stage
        split_ifs <;> (solve | norm_num | linarith)
      have hc := (broad_checked true true (stage s)).2.2.2 rfl
      have hh := (C.broad_target ⟨hs.1,by linarith [hs.2]⟩ hc).2
      simpa [pulse,Page.stepJump,hcut,hk] using hh
    · have hb := (C.path.target_bounds 4 s).2
      rw [C.path_data] at hb
      norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data,FiveContent.data] at hb
      simp [pulse,Page.stepJump,hcut]
      linarith
  have hm := expConv_mono (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 21 / 10)
    (le_refl (1 / 2 : ℝ)) (C.path.target_integrable 4 (by norm_num))
    (pulse_integrable 1 1 (21 / 10)) hf
  rw [expConv_start 1 (1 / 2) (21 / 10) (pulse 1 1),
    pulse_convolution (by norm_num) (by norm_num)] at hm
  norm_num at hm
  have hb : Real.exp (-(11 / 10 : ℝ)) ≤ 2 / 5 :=
    (Real.exp_le_exp.mpr (by norm_num : -(11 / 10 : ℝ) ≤ -1)).trans exp_neg_one_upper
  have hp := (Real.exp_pos (-(21 / 10 : ℝ))).le
  simp only [mindActivity]
  linarith [(abs_le.mp he).2]

theorem boosted_feature_distance :
    1 / 3 < |mindActivity (C.path.state 1) 4 - mindActivity (C.path.state (21 / 10)) 4| := by
  linarith [C.boosted_first_feature,C.boosted_second_feature,
    le_abs_self (mindActivity (C.path.state 1) 4 - mindActivity (C.path.state (21 / 10)) 4)]
end Boosted

end PathCertificate

end
end MindFormal.A617Judgment.Sequential
