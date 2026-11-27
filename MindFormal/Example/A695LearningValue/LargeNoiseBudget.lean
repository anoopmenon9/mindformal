import MindFormal.Example.A695LearningValue.LargeNoiseRecords
import MindFormal.Example.A695LearningValue.NeutralNoiseEvent

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Large
noncomputable section
open Set MeasureTheory ProbabilityTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

def sourceLevel (H : ℝ≥0) : ℝ := 10*((H:ℝ)+1)

theorem sourceLevel_pos (H : ℝ≥0) : 0 < sourceLevel H := by
  dsimp [sourceLevel]
  positivity

def noiseExponent (winner : Fin 2) (a H : ℝ≥0) (δ : ℝ) : ℝ :=
  Real.exp (2*(fullBoxLipschitz (R 1 winner a).data (R 1 winner a).regular 100
    (noiseReferenceBound winner a H+δ) : ℝ)*H)

def smallAmplitude (winner : Fin 2) (a H : ℝ≥0) (δ : ℝ) : ℝ :=
  δ/(40*sourceLevel H*noiseExponent winner a H δ)

theorem smallAmplitude_pos (winner : Fin 2) (a H : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    0 < smallAmplitude winner a H δ := div_pos hδ
  (mul_pos (mul_pos (by norm_num) (sourceLevel_pos H)) (Real.exp_pos _))

theorem corridorError_eq (winner : Fin 2) (a H : ℝ≥0) (δ dw : ℝ) :
    corridorError winner a H δ dw = 2*dw*noiseExponent winner a H δ := by
  unfold corridorError learningCorridorError noiseExponent
  ring

theorem error_small (eps : ℝ) (winner : Fin 2) (a H : ℝ≥0) {δ : ℝ}
    (hsmall : eps ≤ smallAmplitude winner a H δ) :
    corridorError winner a H δ (10*eps*sourceLevel H) ≤ δ/2 := by
  have hh := mul_le_mul_of_nonneg_right hsmall
    (show 0 ≤ 20*sourceLevel H*noiseExponent winner a H δ from
      (mul_pos (mul_pos (by norm_num) (sourceLevel_pos H)) (Real.exp_pos _)).le)
  have he : smallAmplitude winner a H δ*(20*sourceLevel H*noiseExponent winner a H δ) =
      δ/2 := by
    have hL := (sourceLevel_pos H).ne'
    have hA : noiseExponent winner a H δ ≠ 0 := Real.exp_ne_zero _
    unfold smallAmplitude
    field_simp
    ring
  rw [he] at hh
  rw [corridorError_eq]
  nlinarith

theorem source_failure_bound (H : ℝ≥0) :
    sourceExcursionFailure H (fun _ : Coord ↦ sourceLevel H) ≤ Neutral.finiteFailure := by
  by_cases hH : H=0
  · rw [sourceExcursionFailure,ite_eq_left hH]
    change 0 ≤ 20*Real.exp (-25)
    exact mul_nonneg (by norm_num) (Real.exp_pos _).le
  have hHp : 0 < (H:ℝ) := by
    exact_mod_cast (lt_of_le_of_ne (show (0:ℝ≥0) ≤ H from zero_le) (Ne.symm hH))
  have hex : -(sourceLevel H)^2/(2*(H:ℝ)) ≤ -25 := by
    rw [div_le_iff₀ (by positivity)]
    dsimp [sourceLevel]
    nlinarith [sq_nonneg ((H:ℝ)+1),sq_nonneg (H:ℝ)]
  unfold sourceExcursionFailure
  rw [ite_eq_right hH]
  change (∑ _j : Coord,2*Real.exp (-(sourceLevel H)^2/(2*(H:ℝ)))) ≤
    20*Real.exp (-25)
  calc
    _ ≤ ∑ _j : Coord,2*Real.exp (-25) := Finset.sum_le_sum fun _ _ ↦
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) (by norm_num)
    _ = _ := by norm_num [Coord,CoordinateIndex]; ring

variable {Ω : Type*} [MeasurableSpace Ω]

theorem noise_row_bound (eps : ℝ) (heps : 0 < eps) (winner : Fin 2) (a H : ℝ≥0)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (c : Coord) :
    (noiseData eps heps winner a G hG).driver.allow (fun _ ↦ sourceLevel H) c ≤
      10*eps*sourceLevel H := by
  change (∑ j : Coord,|eps*(data.loading c j : ℝ)| * sourceLevel H) ≤ _
  have hb (j : Coord) : |(data.loading c j : ℝ)| ≤ 1 := by
    rcases c with w | (i | (b | r)) <;>
      simp [data,ValueWitnesses.NeutralFocus.data] <;> split_ifs <;> norm_num
  calc
    _ ≤ ∑ _j : Coord,eps*sourceLevel H := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul,abs_of_nonneg heps.le]
      exact mul_le_mul_of_nonneg_right
        (by nlinarith [mul_le_mul_of_nonneg_left (hb j) heps.le]) (sourceLevel_pos H).le
    _ = _ := by norm_num [Coord,CoordinateIndex]; ring

/-- A measurable event for the original shared constant source rows.
The native release proof, not an assumed event match, supplies every pulse. -/
theorem finite_event (eps : ℝ) (heps : 0 < eps) (winner : Fin 2) (a H : ℝ≥0)
    (ha : (a : ℝ) ≤ 1) (hzero : a = 0 → winner = 0)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 2 / 25)
    (hsmall : eps ≤ smallAmplitude winner a H δ) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-Neutral.finiteFailure ≤ G.μ.real good ∧
      ∀ ω ∈ good, (noiseData eps heps winner a G hG).Good ω ∧
        (∀ t ∈ Icc 0 (H:ℝ),
          ‖(actual eps heps winner a G hG ω).state t-(R 1 winner a).state t‖ < δ) ∧
        ∀ m : ℕ, (((actual eps heps winner a G hG ω).native H true).search m).event =
          if (m:ℝ)*releaseTime ≤ H then some ((m:ℝ)*releaseTime,winner) else none := by
  let S := noiseData eps heps winner a G hG
  let : IsProbabilityMeasure S.μ := G.probability
  have hgm : MeasurableSet {ω | S.Good ω} :=
    (S.filtration.le 0) _ (physicalBrownian_good_measurable S)
  obtain ⟨good,hmeas,hsub,hmass,hnoise⟩ := noise_excursion_event S.driver H
    (fun _ ↦ sourceLevel H) (fun _ ↦ sourceLevel_pos H) univ {ω | S.Good ω}
    MeasurableSet.univ hgm (physicalBrownian_good_ae S)
    (εu := 0) (by simp only [sub_zero,probReal_univ]; rfl)
  refine ⟨good,hmeas,?_,?_⟩
  · have hb : min 1 (0+S.driver.failure H (fun _ ↦ sourceLevel H)) ≤
        Neutral.finiteFailure := by
      exact (min_le_right _ _).trans (by
        rw [zero_add]
        change sourceExcursionFailure H (fun _ : Coord ↦ sourceLevel H) ≤ _
        exact source_failure_bound H)
    exact (show 1-Neutral.finiteFailure ≤
      1-min 1 (0+S.driver.failure H (fun _ ↦ sourceLevel H)) by linarith).trans hmass
  intro ω hω
  have hg : S.Good ω := (hsub hω).2
  have hdw : 0 ≤ 10*eps*sourceLevel H :=
    (mul_pos (mul_pos (by norm_num) heps) (sourceLevel_pos H)).le
  have hdr (t : ℝ≥0) (ht : t ≤ H) :
      ‖(actual eps heps winner a G hG ω).driver t‖ ≤ 10*eps*sourceLevel H := by
    have he : (actual eps heps winner a G hG ω).driver t = S.driver.path t ω := by
      simp only [actual,S,PhysicalNoiseData.globalData,hg,dite_true,ContinuousMap.coe_mk]
    rw [he]
    apply (pi_norm_le_iff_of_nonneg hdw).mpr
    intro c
    exact (hnoise ω hω t ht c).trans (noise_row_bound eps heps winner a H G hG c)
  have hc : corridorError winner a H δ (10*eps*sourceLevel H) < δ :=
    (error_small eps winner a H hsmall).trans_lt (by linarith)
  refine ⟨hg,?_,?_⟩
  · intro t ht
    exact (noisy_full_close eps heps winner a H ha hzero G hG ω hg hδ.le hdw
      hδsmall hdr hc t ht).trans_lt hc
  · exact native_schedule_fixed_record ((actual eps heps winner a G hG ω).native H true)
      H.coe_nonneg winner
      (noisy_focus_held eps heps winner a H ha hzero G hG ω hg hδ.le hdw hδsmall hdr hc)

end
end MindFormal.A695LearningValue.Large
