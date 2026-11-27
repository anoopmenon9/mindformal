import MindFormal.Tools.ConstantIntegral
import MindFormal.Tools.ItoPartsWithin
import MindFormal.Tools.CompanionExchange.LearningFactor

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ProbabilityTheory ItoFiltration
open scoped NNReal ENNReal

/-- A pathwise version of a deterministic C1 weighted Brownian integral.
It is suitable for a parameterized independent-subsystem construction;
this definition itself asserts no conditional Gaussian identification. -/
def weightedBrownian (H : ℝ≥0) (f f' : ℝ → ℝ) (w : ℝ≥0 → ℝ) : ℝ :=
  f H * (w H - w 0) - ∫ s in (0 : ℝ)..(H : ℝ), (w s.toNNReal - w 0) * f' s

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ}

theorem weightedBrownian_hasLaw (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f f' : ℝ → ℝ) (hf : Continuous f)
    (hf' : ContinuousOn f' (Icc 0 (H : ℝ)))
    (hd : ∀ s ∈ Icc 0 (H : ℝ), HasDerivWithinAt f (f' s) (Ici 0) s)
    (C : ℝ) (hb : ∀ s ∈ Icc 0 (H : ℝ), |f s| ≤ C) :
    HasLaw (fun ω ↦ weightedBrownian H f f' (fun t ↦ B () t ω))
      (gaussianReal 0 (∫ s in (0 : ℝ)..(H : ℝ), (f s)^2).toNNReal) μ := by
  let ν := volume.restrict (Ioc (0 : ℝ) (H : ℝ))
  have hfm : MemLp f 2 ν := by
    apply MemLp.of_bound hf.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simpa only [Real.norm_eq_abs] using hb s ⟨hs.1.le, hs.2⟩
  let g : Lp ℝ 2 ν := hfm.toLp f
  have hp : IsStronglyPredictable ℱ (fun t : ℝ≥0 ↦ fun _ : Ω ↦ f t) := by
    exact (show StronglyAdapted ℱ (fun t : ℝ≥0 ↦ fun _ : Ω ↦ f t) from
      fun _ ↦ stronglyMeasurable_const).isStronglyPredictable_of_leftContinuous
        (fun _ _ ↦ (hf.comp continuous_subtype_val).continuousWithinAt)
  have hh : ∀ t ∈ Icc 0 H, ∀ _ : Ω, |f t| ≤ C := fun t ht _ ↦
    hb t ⟨by exact_mod_cast ht.1, by exact_mod_cast ht.2⟩
  have he : mulWeightOn H (fun t : ℝ≥0 ↦ fun _ : Ω ↦ f t) hp hh
      (constRow (ℱ := ℱ) (μ := μ) H 1) = deterministicLp H g := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    apply Lp.ext
    filter_upwards [coeFn_mulWeightOn H (fun t : ℝ≥0 ↦ fun _ : Ω ↦ f t) hp hh
        (constRow (ℱ := ℱ) (μ := μ) H 1), coeFn_constRow (ℱ := ℱ) (μ := μ) H 1,
      coeFn_deterministicLp (ℱ := ℱ) (μ := μ) H g,
      (time_projection_preserving (ℱ := ℱ) (μ := μ) H).quasiMeasurePreserving.ae
        hfm.coeFn_toLp] with z hm hc hdet hg
    rw [hm, hc, mul_one, hdet, hg]
  have hi := itoVecCont_mulWeightOn_parts_of_hasDerivWithinAt hB H
    (fun t _ ↦ f t) (fun t _ ↦ f' t) hp hh (.of_forall fun _ ↦ hf')
    (.of_forall fun _ ↦ hd) (fun _ : Unit ↦ constRow (ℱ := ℱ) (μ := μ) H 1)
  have hs := itoVecCont_constRow hB H (fun _ : Unit ↦ (1 : ℝ))
  have hi' : itoVecCont B H (fun _ : Unit ↦ deterministicLp (ℱ := ℱ) (μ := μ) H g) H =ᵐ[μ]
      fun ω ↦ weightedBrownian H f f' (fun t ↦ B () t ω) := by
    simp_rw [he] at hi
    filter_upwards [hi, hs] with ω hi hs
    rw [hi, hs]
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, min_self]
    unfold weightedBrownian
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs'
    rw [uIcc_of_le H.coe_nonneg] at hs'
    change itoVecCont B H (fun _ : Unit ↦ constRow (ℱ := ℱ) (μ := μ) H 1)
      s.toNNReal ω * f' s = (B () s.toNNReal ω - B () 0 ω) * f' s
    rw [hs, min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs'.2)]
    simp
  have hl := itoVec_deterministic_hasLaw hB H (fun _ : Unit ↦ g)
  have hn : ‖g‖^2 = ∫ s in (0 : ℝ)..(H : ℝ), (f s)^2 := by
    rw [MathFin.WienerIntegralL2.Lp_real_two_norm_sq]
    rw [intervalIntegral.integral_of_le H.coe_nonneg]
    exact integral_congr_ae (hfm.coeFn_toLp.mono fun _ heq ↦ congrArg (·^2) heq)
  simp only [Finset.univ_unique, Finset.sum_singleton, hn] at hl
  exact hl.congr ((itoVecCont_terminal hB H _).symm.trans hi').symm

end
end MindFormal.CompanionExchange
