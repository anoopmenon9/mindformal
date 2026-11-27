import MindFormal.Example.A695LearningValue.NeutralNoiseBase

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Neutral
noncomputable section
open Set MeasureTheory ProbabilityTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

def noiseReferenceBound (winner : Fin 2) (a : ℝ≥0) : ℝ := ‖(ref 1 winner a 2).path‖

def noiseExponent (winner : Fin 2) (a : ℝ≥0) (δ : ℝ) : ℝ :=
  Real.exp (4*(fullBoxLipschitz (R 1 winner a).data (R 1 winner a).regular 100
    (noiseReferenceBound winner a+δ) : ℝ))

def smallAmplitude (winner : Fin 2) (a : ℝ≥0) (δ : ℝ) : ℝ :=
  δ/(400*noiseExponent winner a δ)

theorem smallAmplitude_pos (winner : Fin 2) (a : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    0 < smallAmplitude winner a δ := div_pos hδ (by
      exact mul_pos (by norm_num) (Real.exp_pos _))

variable {Ω : Type*} [MeasurableSpace Ω]

/-- H=2 is inside the first refractory interval. Both complete worlds
are constant, so all input and focus mismatch charges are derived zero.
Every original loading row is charged at source level ten. -/
def finiteControl (eps : ℝ) (heps : 0 < eps) (winner : Fin 2) (a : ℝ≥0)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (hzero : a = 0 → winner = 0) (δ : ℝ) (hδ : 0 < δ)
    (hsmall : eps ≤ smallAmplitude winner a δ) :
    LearningCorridorControl (noiseData eps heps winner a G hG)
      (fun _ ↦ ref 1 winner a 2) := by
  let S := noiseData eps heps winner a G hG
  letI : IsProbabilityMeasure G.μ := G.probability
  have hgm : MeasurableSet {ω | S.Good ω} :=
    (S.filtration.le 0) _ (physicalBrownian_good_measurable S)
  have hmass : S.μ.real {ω | S.Good ω} = 1 := by
    have he : {ω | S.Good ω} =ᵐ[S.μ] (univ : Set Ω) := by
      filter_upwards [physicalBrownian_good_ae S] with ω hω
      exact propext (by simp only [mem_univ]; exact iff_true_intro hω)
    rw [measureReal_def,measure_congr he]
    change (G.μ univ).toReal = 1
    rw [measure_univ,ENNReal.toReal_one]
  have herr : learningCorridorError S.data S.regular 2 100
      (noiseReferenceBound winner a) δ 0 (100*eps) 0 0 ≤ δ/2 := by
    unfold learningCorridorError
    change 2*(0+100*eps+(fullBoxLipschitz (R 1 winner a).data
      (R 1 winner a).regular 100 (noiseReferenceBound winner a+δ) : ℝ)*(0+0))*
        Real.exp (2*(fullBoxLipschitz (R 1 winner a).data (R 1 winner a).regular 100
          (noiseReferenceBound winner a+δ) : ℝ)*2) ≤ δ/2
    rw [show 2*(fullBoxLipschitz (R 1 winner a).data (R 1 winner a).regular 100
      (noiseReferenceBound winner a+δ) : ℝ)*2 =
        4*(fullBoxLipschitz (R 1 winner a).data (R 1 winner a).regular 100
          (noiseReferenceBound winner a+δ) : ℝ) by ring]
    change 2*(0+100*eps+(fullBoxLipschitz (R 1 winner a).data
      (R 1 winner a).regular 100 (noiseReferenceBound winner a+δ) : ℝ)*(0+0))*
        noiseExponent winner a δ ≤ δ/2
    have he := mul_le_mul_of_nonneg_right hsmall
      (show 0 ≤ 200*noiseExponent winner a δ by
        exact mul_nonneg (by norm_num) (Real.exp_pos _).le)
    have hx : smallAmplitude winner a δ*(200*noiseExponent winner a δ) = δ/2 := by
      have hne : noiseExponent winner a δ ≠ 0 := Real.exp_ne_zero _
      dsimp only [smallAmplitude]
      field_simp
      ring
    rw [hx] at he
    nlinarith
  refine {
    U := 100, B := noiseReferenceBound winner a, C := δ, d0 := 0, dw := 100*eps,
    Δu := 0, Δq := 0, εu := 0,
    hU := by norm_num, hB := norm_nonneg _, hC := hδ.le, hd0 := le_rfl,
    hdw := mul_nonneg (by norm_num) heps.le, hΔu := le_rfl, hΔq := le_rfl,
    levels := fun _ ↦ 10, levels_pos := fun _ ↦ by norm_num,
    rows := ?_, world := {ω | S.Good ω}, world_measurable := hgm,
    world_mass := by rw [hmass]; norm_num,
    reference_bound := fun _ t ↦ (ref 1 winner a 2).path.norm_coe_le_norm t,
    reference_input := ?_, start_bound := ?_, input_bound := ?_, input_error := ?_,
    focus_error := ?_, closure := herr.trans_lt (by linarith) }
  · intro c
    change (∑ j : Coord, |eps*(data.loading c j : ℝ)| * 10) ≤ 100*eps
    have hb (j : Coord) : |(data.loading c j : ℝ)| ≤ 1 := by
      rcases c with w | (i | (b | r)) <;> simp [data] <;> split_ifs <;> norm_num
    calc
      _ ≤ ∑ _j : Coord, eps*10 := Finset.sum_le_sum (fun j _ ↦ by
        rw [abs_mul,abs_of_nonneg heps.le]
        nlinarith [mul_le_mul_of_nonneg_left (hb j) heps.le])
      _ = _ := by norm_num [Coord,CoordinateIndex]; ring
  · intro ω t _
    change ‖(fun _ : Fin 2 ↦ (100 : ℝ))‖ ≤ 100
    simp
  · intro ω
    change ‖(initial winner a).val-(initial winner a).val‖ ≤ 0
    rw [sub_self,norm_zero]
  · intro ω hω t _
    change ‖(actual eps heps winner a G hG ω).input t‖ ≤ 100
    rw [actual_input eps heps winner a G hG ω hω t]
    simp
  · intro ω hω t
    have he : (∫ s in (0 : ℝ)..(t : ℝ),
        ‖(S.globalData ω).input s-(ref 1 winner a 2).input s‖) = 0 := by
      calc
        _ = ∫ _s in (0 : ℝ)..(t : ℝ),(0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s _
          change ‖(actual eps heps winner a G hG ω).input s-
            (ref 1 winner a 2).input s‖ = 0
          rw [actual_input eps heps winner a G hG ω hω s]
          change ‖(fun _ : Fin 2 ↦ (100 : ℝ))-(fun _ ↦ 100)‖ = 0
          rw [sub_self,norm_zero]
        _ = 0 := intervalIntegral.integral_zero
    exact he.le
  · intro ω _ t
    have he : (∫ s in (0 : ℝ)..(t : ℝ),
        ‖(S.globalData ω).pulse s-(ref 1 winner a 2).mode s‖) = 0 := by
      calc
        _ = ∫ _s in (0 : ℝ)..(t : ℝ),(0 : ℝ) := by
          apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
          intro s hs
          have hs2 : s ≤ 2 := hs.2.le.trans t.property.2
          have hq : (S.globalData ω).pulse s = (ref 1 winner a 2).mode s := by
            rw [(ResponsivePerturbation.reference_input_mode (R 1 winner a) rfl 2 s
              ⟨hs.1.le,hs2⟩).2]
            funext i
            change (actual eps heps winner a G hG ω).pulse s i = (R 1 winner a).pulse s i
            rw [actual_first_pulse eps heps winner a G hG ω hzero hs.1.le (by linarith),
              first_pulse 1 winner a hzero hs.1.le (by linarith)]
          change ‖(S.globalData ω).pulse s-(ref 1 winner a 2).mode s‖ = 0
          rw [hq,sub_self,norm_zero]
        _ = 0 := intervalIntegral.integral_zero
    exact he.le

end
end MindFormal.A695LearningValue.Neutral
