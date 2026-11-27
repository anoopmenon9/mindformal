import MindFormal.Tools.DeterministicItoGaussian
import MindFormal.Tools.ItoBounds
set_option linter.style.header false

/-! Exact joint deterministic-integral variance and independence from entering information. -/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal InnerProductSpace
namespace ItoFiltration
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- The continuous joint integral at its horizon is the terminal L² integral. -/
theorem itoVecCont_terminal [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    itoVecCont B T f T =ᵐ[μ] ⇑(itoVec hB T f) := by
  simpa only [min_self, itoVec, ito] using
    ((itoVecCont_spec hB T f).2.2.2 T).trans (Lp.coeFn_fun_finsetSum _ _).symm

/-- The joint terminal integral has mean zero for arbitrary predictable L² loadings. -/
theorem integral_itoVec_zero [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    ∫ ω, itoVec hB T f ω ∂μ = 0 := by
  rw [← integral_congr_ae (itoVecCont_terminal hB T f)]
  have h := (itoVecCont_martingale hB T f).setIntegral_eq
    (show (0 : ℝ≥0) ≤ T from bot_le) MeasurableSet.univ
  simp only [setIntegral_univ] at h
  rw [← h]
  simp only [(itoVecCont_spec hB T f).2.1, integral_zero]

/-- Exact variance of the joint terminal integral, including correlated native rows
formed from the same sources. Within one row the different source cross terms vanish. -/
theorem variance_itoVec [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    Var[itoVec hB T f; μ] = ∑ j, ‖f j‖ ^ 2 := by
  rw [variance_eq_integral (Lp.aestronglyMeasurable _).aemeasurable, integral_itoVec_zero]
  simp only [sub_zero]
  calc
    _ = ‖itoVec hB T f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    _ = _ := itoVec_norm_sq hB T f

/-- The actual joint integral of deterministic time functions is centered Gaussian with
variance the sum of their time-L² energies, including the zero-variance case. -/
theorem itoVec_deterministic_hasLaw [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) :
    HasLaw (itoVec hB T (fun j ↦ deterministicLp T (f j)))
      (gaussianReal 0 (∑ j, ‖f j‖ ^ 2).toNNReal) μ := by
  have hg := itoVec_deterministic_hasGaussianLaw hB T f
  refine ⟨(Lp.aestronglyMeasurable _).aemeasurable, ?_⟩
  rw [hg.map_eq_gaussianReal, integral_itoVec_zero, variance_itoVec]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ by rw [(deterministicLp T).norm_map]

/-- The whole joint deterministic integral is independent of arbitrary information known
at time zero. Separate pairwise independence of the scalar integrals is not used to infer
this joint independence. -/
theorem itoVec_deterministic_indep_start [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    {S : Type*} [MeasurableSpace S] {X : Ω → S} (hX : Measurable[ℱ 0] X)
    (f : J → Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) :
    IndepFun X (itoVec hB T (fun j ↦ deterministicLp T (f j))) μ := by
  let Y : Ω → J × ℝ≥0 → ℝ := fun ω p ↦ B p.1 (0 + p.2) ω - B p.1 0 ω
  let m := MeasurableSpace.comap Y inferInstance
  let : MeasurableSpace Ω := mΩ
  have hY : Measurable[mΩ] Y := Measurable.of_eval fun p ↦
    (hB.measurable p.1 (0 + p.2)).sub (hB.measurable p.1 0)
  have hscalar (j : J) : AEStronglyMeasurable[m]
      (ito hB j T (deterministicLp T (f j))) μ := by
    rw [ito_deterministic_eq_wiener]
    apply wienerIntegral_aestronglyMeasurable hY.comap_le (hB.brownian j).toIsPreBrownianReal
    intro a b
    have hev (t : ℝ≥0) : Measurable[m] (fun ω ↦ Y ω (j,t)) :=
      (measurable_pi_apply (j,t)).comp (show Measurable[m] Y from
        Measurable.of_comap_le le_rfl)
    convert ((hev b).sub (hev a)).stronglyMeasurable.aestronglyMeasurable using 1
    funext ω
    simp only [Y, zero_add, Pi.sub_apply]
    ring
  have hm : AEStronglyMeasurable[m]
      (itoVec hB T (fun j ↦ deterministicLp T (f j))) μ := by
    have hsum : AEStronglyMeasurable[m]
        (fun ω ↦ ∑ j, ito hB j T (deterministicLp T (f j)) ω) μ := by
      classical
      induction (Finset.univ : Finset J) using Finset.induction_on with
      | empty => simpa using
          (aestronglyMeasurable_const : AEStronglyMeasurable[m] (fun _ : Ω ↦ (0 : ℝ)) μ)
      | @insert j s hj ih =>
          simp only [Finset.sum_insert hj]
          exact (hscalar j).add ih
    exact hsum.congr (Lp.coeFn_fun_finsetSum _ _).symm
  have hi : IndepFun X (hm.mk _) μ := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right
      (indep_of_indep_of_le_left (hB.future_independent 0) hX.comap_le)
      hm.measurable_mk.comap_le
  exact hi.congr (ae_eq_refl X) hm.ae_eq_mk.symm

end ItoFiltration
end
end MindFormal
