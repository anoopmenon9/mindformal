import MindFormal.Tools.JointDeterministicGaussian
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
set_option linter.style.header false

namespace MindFormal.ReflectedOU
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open MathFin.WienerIntegralL2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ}

/-- All deterministic Wiener integrals on one horizon form a jointly Gaussian family.
This strengthens separate Gaussian marginal laws to the finite-dimensional process law. -/
theorem wiener_family_gaussian (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    {A : Type*} (f : A → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (T : ℝ)))) :
    IsGaussianProcess (fun a ω ↦ wienerIntegralLp B hB T (f a) ω) μ := by
  classical
  have := hB.isGaussianProcess.isProbabilityMeasure
  let F := wienerIntegralLp B hB T
  constructor
  intro I
  let X : Ω → I → ℝ := fun ω i ↦ F (f i) ω
  have hm : AEMeasurable X μ := AEMeasurable.of_eval fun i ↦
    (Lp.aestronglyMeasurable (F (f i))).aemeasurable
  refine ⟨hm, isGaussian_of_isGaussian_map (fun L ↦ ?_)⟩
  let a : I → ℝ := fun i ↦ L (Pi.single i 1)
  let g := ∑ i : I, a i • f i
  have he : (fun ω ↦ L (X ω)) =ᵐ[μ] ⇑(F g) := by
    have hsum : F g = ∑ i : I, a i • F (f i) := by simp [g]
    rw [hsum]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : I ↦ a i • F (f i)),
      ae_all_iff.mpr (fun i : I ↦ Lp.coeFn_smul (a i) (F (f i)))] with ω hs hc
    rw [hs]
    change L (fun i : I ↦ F (f i) ω) = _
    calc
      _ = ∑ i : I, F (f i) ω • L (fun j ↦ if i = j then 1 else 0) :=
        L.toLinearMap.pi_apply_eq_sum_univ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hc i]
        simp only [Pi.smul_apply,smul_eq_mul,a]
        have hb : (fun j : I ↦ if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
          ext j
          simp [Pi.single_apply,eq_comm]
        rw [hb,mul_comm]
  have hg : HasGaussianLaw (F g) μ :=
    ⟨(Lp.aestronglyMeasurable _).aemeasurable, by
      change IsGaussian (μ.map (wienerIntegralLp B hB T g))
      rw [wienerIntegralLp_map_eq_gaussianReal hB T g]
      infer_instance⟩
  have hh := hg.congr he.symm
  change IsGaussian ((μ.map X).map L)
  rw [AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable hm]
  exact hh.isGaussian_map

end
end MindFormal.ReflectedOU
