import MindFormal.Example.A695LearningValue.HarmfulNoiseRecords
import MindFormal.Run.A695LearningValue.ArbitraryNoiseBudget

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Harmful
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

def sourceLevel (H : ℝ≥0) (ζ : ℝ) : ℝ := finiteSourceLevel Sources H ζ

theorem sourceLevel_pos (H : ℝ≥0) (ζ : ℝ) : 0 < sourceLevel H ζ :=
  finiteSourceLevel_positive Sources H ζ

def noiseExponent (H : ℝ≥0) : ℝ :=
  Real.exp (2*(fullBoxLipschitz (R 1 fixedPause).data (R 1 fixedPause).regular 3
    (noiseReferenceBound H+recordRadius) : ℝ)*H)

def smallAmplitude (H : ℝ≥0) (ζ : ℝ) : ℝ :=
  recordRadius/(72*sourceLevel H ζ*noiseExponent H)

theorem smallAmplitude_pos (H : ℝ≥0) (ζ : ℝ) : 0 < smallAmplitude H ζ :=
  div_pos recordRadius_positive
    (mul_pos (mul_pos (by norm_num) (sourceLevel_pos H ζ)) (Real.exp_pos _))

theorem corridorError_eq (H : ℝ≥0) (dw : ℝ) :
    corridorError H recordRadius dw = 2*dw*noiseExponent H := by
  unfold corridorError learningCorridorError noiseExponent
  ring

theorem error_small (eps : ℝ) (H : ℝ≥0) (ζ : ℝ)
    (hsmall : eps ≤ smallAmplitude H ζ) :
    corridorError H recordRadius (18*eps*sourceLevel H ζ) ≤ recordRadius/2 := by
  have hh := mul_le_mul_of_nonneg_right hsmall
    (show 0 ≤ 36*sourceLevel H ζ*noiseExponent H from
      (mul_pos (mul_pos (by norm_num) (sourceLevel_pos H ζ)) (Real.exp_pos _)).le)
  have he : smallAmplitude H ζ*(36*sourceLevel H ζ*noiseExponent H)=recordRadius/2 := by
    have hL := (sourceLevel_pos H ζ).ne'
    have hA : noiseExponent H ≠ 0 := Real.exp_ne_zero _
    unfold smallAmplitude
    field_simp
    ring
  rw [he] at hh
  rw [corridorError_eq]
  nlinarith

variable {Ω : Type*} [MeasurableSpace Ω]

theorem noise_row_bound (eps : ℝ) (heps : 0 < eps) (H : ℝ≥0) (ζ : ℝ)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (c : Coord) :
    (noiseData eps heps G hG).driver.allow (fun _ ↦ sourceLevel H ζ) c ≤
      18*eps*sourceLevel H ζ := by
  change (∑ j : Sources,|eps*(data.loading c j : ℝ)| * sourceLevel H ζ) ≤ _
  have hb (j : Sources) : |(data.loading c j : ℝ)| ≤ 1 := by
    simp only [data]
    split_ifs <;> norm_num
  calc
    _ ≤ ∑ _j : Sources,eps*sourceLevel H ζ := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul,abs_of_nonneg heps.le]
      exact mul_le_mul_of_nonneg_right
        (by nlinarith [mul_le_mul_of_nonneg_left (hb j) heps.le]) (sourceLevel_pos H ζ).le
    _ = _ := by norm_num [Sources,AccessibleOutcome.Noisy]; ring

/-- For every finite prefix of the harmful window and every positive failure allowance, all
three native visits and the complete stopping record hold on a measurable
event. Every noisy row remains positive and independently sourced. -/
theorem finite_event (eps : ℝ) (heps : 0 < eps) (H : ℝ≥0)
    (hH : (H : ℝ) ≤ horizon) {ζ : ℝ} (hζ : 0 < ζ)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (hsmall : eps ≤ smallAmplitude H ζ) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-ζ ≤ G.μ.real good ∧
      ∀ ω ∈ good, (noiseData eps heps G hG).Good ω ∧
        (∀ t ∈ Icc 0 (H:ℝ),
          ‖(actual eps heps G hG ω).state t-(R 1 fixedPause).state t‖ < recordRadius) ∧
        ∀ m : ℕ, (((actual eps heps G hG ω).native H true).search m).event =
          if m < 3 ∧ (m : ℝ) * (fixedPause : ℝ) ≤ H then some ((m : ℝ) * (fixedPause : ℝ),turn m)
            else none := by
  let S := noiseData eps heps G hG
  let : IsProbabilityMeasure S.μ := G.probability
  have hgm : MeasurableSet {ω | S.Good ω} :=
    (S.filtration.le 0) _ (physicalBrownian_good_measurable S)
  obtain ⟨good,hmeas,hsub,hmass,hnoise⟩ := noise_excursion_event S.driver H
    (fun _ ↦ sourceLevel H ζ) (fun _ ↦ sourceLevel_pos H ζ) univ {ω | S.Good ω}
    MeasurableSet.univ hgm (physicalBrownian_good_ae S)
    (εu := 0) (by simp only [sub_zero,probReal_univ]; rfl)
  refine ⟨good,hmeas,?_,?_⟩
  · have hb : min 1 (0+S.driver.failure H (fun _ ↦ sourceLevel H ζ)) ≤ ζ :=
      (min_le_right _ _).trans (by
        rw [zero_add]
        exact finiteSourceLevel_failure Sources H hζ)
    exact (show 1-ζ ≤ 1-min 1 (0+S.driver.failure H (fun _ ↦ sourceLevel H ζ)) by
      linarith).trans hmass
  intro ω hω
  have hg : S.Good ω := (hsub hω).2
  have hdw : 0 ≤ 18*eps*sourceLevel H ζ :=
    (mul_pos (mul_pos (by norm_num) heps) (sourceLevel_pos H ζ)).le
  have hdr (t : ℝ≥0) (ht : t ≤ H) :
      ‖(actual eps heps G hG ω).driver t‖ ≤ 18*eps*sourceLevel H ζ := by
    have he : (actual eps heps G hG ω).driver t = S.driver.path t ω := by
      simp only [actual,S,PhysicalNoiseData.globalData,hg,dite_true,ContinuousMap.coe_mk]
    rw [he]
    apply (pi_norm_le_iff_of_nonneg hdw).mpr
    intro c
    exact (hnoise ω hω t ht c).trans (noise_row_bound eps heps H ζ G hG c)
  have hc : corridorError H recordRadius (18*eps*sourceLevel H ζ) < recordRadius :=
    (error_small eps H ζ hsmall).trans_lt (by linarith [recordRadius_positive])
  refine ⟨hg,?_,?_⟩
  · intro t ht
    exact (noisy_full_close eps heps H hH G hG ω hg hdw hdr hc t ht).trans_lt hc
  · exact noisy_focus_record eps heps H hH G hG ω hg hdw hdr hc

end
end MindFormal.A695LearningValue.Harmful
