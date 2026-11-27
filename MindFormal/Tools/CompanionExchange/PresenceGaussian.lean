import MindFormal.Tools.CompanionExchange.WeightedBrownian

set_option linter.style.header false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

def inverseFactorRate (η τ : ℝ) (p p' : ℝ → ℝ) (s : ℝ) : ℝ :=
  -(η * p s * (p' s - p s/τ)) / learningFactor η τ p s

def pathValue (η τ : ℝ) (p p' : ℝ → ℝ) (H : ℝ≥0) (w : ℝ≥0 → ℝ) : ℝ :=
  learningFactor η τ p H * weightedBrownian H
    (fun s ↦ (learningFactor η τ p s)⁻¹) (inverseFactorRate η τ p p') w

/-- The exact Gaussian law after fixing one entire bounded C1 presence
path, with the full TD coefficient. This is an untagged deterministic
path lemma; it does not supply the missing native conditional law. -/
theorem pathValue_hasLaw {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : Unit → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) (H : ℝ≥0)
    (p p' : ℝ → ℝ) (hp : Continuous p) (hp' : Continuous p')
    (hd : ∀ s, HasDerivAt p (p' s) s)
    (hb : ∀ s ∈ Icc 0 (H : ℝ), p s ∈ Icc (0 : ℝ) 1) :
    HasLaw (fun ω ↦ pathValue η τ p p' H (fun t ↦ B () t ω))
      (gaussianReal 0 (varianceClock η τ p H).toNNReal) μ := by
  have hc := learningFactor_continuous η τ hp
  have hn s : learningFactor η τ p s ≠ 0 := ne_of_gt (learningFactor_positive η τ p s)
  have hi : Continuous (fun s ↦ (learningFactor η τ p s)⁻¹) := hc.inv₀ hn
  have hir : Continuous (inverseFactorRate η τ p p') := by
    unfold inverseFactorRate
    exact (((continuous_const (y := η)).mul hp).mul
      (hp'.sub (hp.div_const τ))).neg.div hc hn
  have hid s : HasDerivAt (fun s ↦ (learningFactor η τ p s)⁻¹)
      (inverseFactorRate η τ p p' s) s := by
    have h := (learningFactor_derivative η τ hp (hd s)).inv (hn s)
    convert h using 1
    dsimp only [inverseFactorRate]
    field_simp
  have hbound s (hs : s ∈ Icc 0 (H : ℝ)) :
      |(learningFactor η τ p s)⁻¹| ≤ (Real.exp (-η/2 - η/τ*H))⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (learningFactor_positive η τ p s))]
    exact inv_anti₀ (Real.exp_pos _) (learningFactor_bounds hη hτ hp hb hs).1
  have hg := weightedBrownian_hasLaw hB H _ _ hi hir.continuousOn
    (fun s _ ↦ (hid s).hasDerivWithinAt) _ hbound
  have hs := gaussianReal_const_mul hg (learningFactor η τ p H)
  have hi0 : 0 ≤ ∫ s in (0 : ℝ)..(H : ℝ), (learningFactor η τ p s)⁻¹^2 :=
    intervalIntegral.integral_nonneg H.coe_nonneg (fun _ _ ↦ sq_nonneg _)
  have he : NNReal.mk ((learningFactor η τ p H)^2) (sq_nonneg _) *
      (∫ s in (0 : ℝ)..(H : ℝ), (learningFactor η τ p s)⁻¹^2).toNNReal =
      (varianceClock η τ p H).toNNReal := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hi0,
      Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) hi0), varianceClock]
  simpa only [pathValue, mul_zero, he] using hs

end
end MindFormal.CompanionExchange
