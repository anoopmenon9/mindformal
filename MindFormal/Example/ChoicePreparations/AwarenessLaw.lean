import MindFormal.Example.ChoicePreparations.AwarenessNative
import MindFormal.Tools.BrownianReflectionPrinciple
import Mathlib.Probability.CDF

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The row selecting the difference of the two unit value innovations. -/
def contrastRow (i : Fin 2) (c : Coord) : ℝ :=
  (if c = .inr (.inr (.inl (i,0,()))) then 1 else 0) -
    (if c = .inr (.inr (.inl (i,1,()))) then 1 else 0)

theorem contrastRow_norm (i : Fin 2) : loadNormSq (contrastRow i) = 2 := by
  simp only [loadNormSq, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fintype.sum_unique]
  fin_cases i <;> norm_num [contrastRow]

theorem contrastRow_sum (G : EquationGround Ω Coord) (i : Fin 2) (t : ℝ≥0) (z : Ω) :
    loadedSum (contrastRow i) G.brownian t z = contrast G i t z := by
  simp [loadedSum, contrastRow, sub_mul, Finset.sum_sub_distrib, contrast]

/-- The normalized contrast is standard Brownian; the unnormalized
contrast therefore has variance 2t, with independence proved from the ground. -/
theorem contrast_brownian (G : EquationGround Ω Coord) (i : Fin 2) :
    IsBrownianReal (fun t z ↦ (Real.sqrt 2)⁻¹ * contrast G i t z) G.μ := by
  let := G.probability
  simpa only [contrastRow_norm, contrastRow_sum] using
    loaded_isBrownianReal G.isBrownian G.joint_independent (contrastRow i)
      (by rw [contrastRow_norm]; norm_num)

/-- Gaussian tails are expressed in the source's standard normal CDF. -/
theorem gaussian_tail_cdf {H : ℝ≥0} (hH : 0 < H) (a : ℝ) :
    (gaussianReal 0 H).real (Ici a) =
      1 - cdf (gaussianReal 0 1) (a / Real.sqrt H) := by
  have hs : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hH
  have hm : (gaussianReal 0 1).map (fun x ↦ Real.sqrt H * x) = gaussianReal 0 H := by
    rw [gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    exact Real.sq_sqrt H.coe_nonneg
  have he : (fun x : ℝ ↦ Real.sqrt H * x) ⁻¹' Ici a = Ici (a / Real.sqrt H) := by
    ext x
    simp only [mem_preimage, mem_Ici, div_le_iff₀ hs]
    rw [mul_comm]
  have hn : NullSingletonClass (gaussianReal (0 : ℝ) 1) :=
    nullSingletonClass_gaussianReal (by norm_num)
  calc
    _ = (gaussianReal 0 1).real (Ici (a / Real.sqrt H)) := by
      rw [Measure.real, ← hm, Measure.map_apply (by fun_prop) measurableSet_Ici, he]
      rfl
    _ = (gaussianReal 0 1).real (Ioi (a / Real.sqrt H)) :=
      (measureReal_congr Ioi_ae_eq_Ici).symm
    _ = _ := by
      rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, cdf_eq_real]

/-- Equation (8), with F_N the CDF of N(0,1). -/
def hitProbability (H : ℝ≥0) : ℝ :=
  2 * (1 - cdf (gaussianReal 0 1) (1 / Real.sqrt (2 * H)))

theorem contrast_hit_law (G : EquationGround Ω Coord) (i : Fin 2)
    {H : ℝ≥0} (hH : 0 < H) :
    G.μ.real {z | ∃ t ≤ H, 1 ≤ contrast G i t z} = hitProbability H := by
  have hs : 0 < Real.sqrt (2 : ℝ) := by positivity
  have he : {z | ∃ t ≤ H, 1 ≤ contrast G i t z} =
      {z | ∃ t ≤ H, (Real.sqrt 2)⁻¹ ≤ (Real.sqrt 2)⁻¹ * contrast G i t z} := by
    ext z
    simp only [mem_ofPred_eq]
    apply exists_congr
    intro t
    apply and_congr_right
    intro _
    simpa only [mul_one] using (mul_le_mul_iff_right₀ (inv_pos.mpr hs) :
      (Real.sqrt 2)⁻¹ * 1 ≤ (Real.sqrt 2)⁻¹ * contrast G i t z ↔ 1 ≤ contrast G i t z).symm
  rw [he, BrownianFiltration.reflection_principle (contrast_brownian G i)
    (inv_pos.mpr hs).le hH.ne', gaussian_tail_cdf hH]
  congr 3
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  simp [div_eq_mul_inv, mul_comm]

/-- The native first-action deadline distribution is equation (8), for
every positive deadline and every positive activity loading. -/
theorem first_action_law (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) {H : ℝ≥0} (hH : 0 < H) :
    G.μ.real {z | ∃ t,
      (experiment ε hε G hG H).supportRecord H false 0 z = (t, Sum.inl 0)} =
        hitProbability H := by
  exact (measureReal_congr ((first_action_iff ε hε G hG H).mono
    (fun _ h ↦ propext h))).trans (contrast_hit_law G 0 hH)

/-- The finite-deadline hit probability is strictly positive. -/
theorem hitProbability_pos {H : ℝ≥0} (hH : 0 < H) : 0 < hitProbability H := by
  have htail : 0 < (gaussianReal 0 H).real (Ici ((Real.sqrt 2)⁻¹)) := by
    apply ENNReal.toReal_pos ?_ (by finiteness)
    intro hz
    have hv := gaussianReal_absolutelyContinuous' 0 hH.ne' hz
    simp at hv
  have he : hitProbability H = 2 * (gaussianReal 0 H).real (Ici ((Real.sqrt 2)⁻¹)) := by
    rw [gaussian_tail_cdf hH]
    unfold hitProbability
    congr 3
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    simp [div_eq_mul_inv, mul_comm]
  rw [he]
  positivity

end
end MindFormal.ChoicePreparations.Awareness
