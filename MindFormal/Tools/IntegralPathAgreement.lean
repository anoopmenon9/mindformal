import MindFormal.Tools.LocalNoise
set_option linter.style.header false

/-! Pathwise equality of common-source integrals, extracted from the
own-driver retruncation comparison. No global bound on a native row is needed. -/
namespace MindFormal.ItoFiltration
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- On one event at every time, equal integrands along the path up to
that time give equal stochastic integrals. The premise concerns their
actual L² representatives only almost everywhere in horizon time. -/
theorem itoVecCont_eq_of_sub_zero (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f g : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T T,
        s ≤ t → ∀ j, (f j - g j) (s, ω) = 0) →
      itoVecCont B T f t ω = itoVecCont B T g t ω := by
  filter_upwards [itoVecCont_sub hB T f g,
    itoVecCont_eq_zero_of_sqIntegral hB (f - g)] with ω hsub hzero t heq
  have hsq : sqIntegral (min t T) (fun z j ↦ (f - g) j z) ω = 0 := by
    have hI : Ioc 0 (min t T) ⊆ Ioc 0 T := Ioc_subset_Ioc_right (min_le_right _ _)
    have hz : ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 (min t T))),
        ∑ j, ‖(f - g) j (s, ω)‖ₑ ^ 2 = 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hI heq,
        ae_restrict_mem measurableSet_Ioc] with s hs hsI
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      change ‖(f j - g j) (s, ω)‖ₑ ^ 2 = 0
      rw [hs (hsI.2.trans (min_le_left _ _)) j]
      simp
    unfold sqIntegral
    rw [lintegral_congr_ae hz]
    simp
  have hz := hzero (min t T) (min_le_right _ _) hsq (min t T) le_rfl
  rw [itoVecCont_min] at hz
  have he := hsub t
  rw [hz] at he
  linarith

/-- A scalar change of a native row scales its common-source integral,
pathwise through any time on which that row identity holds. -/
theorem itoVecCont_scale_of_path (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f g : J → Lp ℝ 2 (predMeasure ℱ μ T)) (a : ℝ) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T T,
        s ≤ t → ∀ j, f j (s, ω) = a * g j (s, ω)) →
      itoVecCont B T f t ω = a * itoVecCont B T g t ω := by
  have hrepr : ∀ᵐ ω ∂μ, ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T T, ∀ j,
      (f j - a • g j) (s, ω) = f j (s, ω) - a * g j (s, ω) := by
    apply ae_ae_of_ae_predMeasure (ℱ := ℱ) (μ := μ) (T := T)
      (P := fun z ↦ ∀ j, (f j - a • g j) z = f j z - a * g j z)
    · let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j ↦ (Lp.stronglyMeasurable _).measurableSet_eq_fun
        ((Lp.stronglyMeasurable _).sub ((Lp.stronglyMeasurable _).const_smul a))
    · filter_upwards [ae_all_iff.mpr fun j ↦ Lp.coeFn_sub (f j) (a • g j),
        ae_all_iff.mpr fun j ↦ Lp.coeFn_smul a (g j)] with z hs hm j
      rw [hs j, Pi.sub_apply, hm j, Pi.smul_apply, smul_eq_mul]
  have hlin : ∀ᵐ ω ∂μ, ∀ t,
      itoVecCont B T (fun j ↦ a • g j) t ω = a * itoVecCont B T g t ω := by
    simpa using itoVecCont_linear hB T (fun _ : Unit ↦ g) (fun _ ↦ a)
  filter_upwards [itoVecCont_eq_of_sub_zero hB T f (fun j ↦ a • g j), hrepr, hlin]
    with ω he hr hl t ht
  rw [← hl t]
  apply he t
  filter_upwards [hr, ht] with s hs heq hst j
  rw [hs j, heq hst j, sub_self]

end
end MindFormal.ItoFiltration
