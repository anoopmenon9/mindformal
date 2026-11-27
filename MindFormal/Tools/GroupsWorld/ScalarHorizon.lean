import MindFormal.Tools.GroupsWorld.FiniteRows
set_option linter.style.header false

/-! Horizon restriction for the original scalar integral, proved on
predictable rectangles and extended by the original density theorem. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

theorem predMeasure_mono {S T : ℝ≥0} (hST : S ≤ T) :
    predMeasure ℱ μ S ≤ predMeasure ℱ μ T := by
  rw [predMeasure_eq_restrict, predMeasure_eq_restrict]
  exact Measure.restrict_mono_set _ fun z hz ↦ ⟨⟨hz.1.1, hz.1.2.trans hST⟩, hz.2⟩

theorem ae_mem_pred_horizon (T : ℝ≥0) :
    ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ Ioc 0 T ×ˢ (univ : Set Ω) := by
  rw [predMeasure_eq_restrict]
  exact ae_restrict_mem (measurableSet_cutSet ℱ T)

/-- Restrict the original integrand to the smaller horizon. -/
def horizonRestrict {S T : ℝ≥0} (hST : S ≤ T) :
    Lp ℝ 2 (predMeasure ℱ μ T) →L[ℝ] Lp ℝ 2 (predMeasure ℱ μ S) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by norm_num)
    (by simpa only [one_smul] using predMeasure_mono (ℱ := ℱ) (μ := μ) hST)

theorem horizonRestrict_ae {S T : ℝ≥0} (hST : S ≤ T)
    (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    horizonRestrict hST f =ᵐ[predMeasure ℱ μ S] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ f

theorem horizonRestrict_norm {S T : ℝ≥0} (hST : S ≤ T)
    (f : Lp ℝ 2 (predMeasure ℱ μ T)) : ‖horizonRestrict hST f‖ ≤ ‖f‖ := by
  have hnorm : ‖(horizonRestrict hST : Lp ℝ 2 (predMeasure ℱ μ T) →L[ℝ]
      Lp ℝ 2 (predMeasure ℱ μ S))‖ ≤ 1 := by
    simpa only [horizonRestrict, ENNReal.toReal_one, Real.one_rpow] using
      (Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2)
        (c := 1) (by norm_num)
        (by simpa only [one_smul] using predMeasure_mono (ℱ := ℱ) (μ := μ) hST))
  exact ((horizonRestrict hST).le_opNorm f).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hnorm (norm_nonneg f))

theorem horizonRestrict_rect {S T a b : ℝ≥0} (hST : S ≤ T)
    (hab : a ≤ b) (hbT : b ≤ T) (haS : a ≤ S) {F : Set Ω}
    (hF : MeasurableSet[ℱ a] F) :
    horizonRestrict hST (emb μ T (rect hab hbT hF))
      = emb μ S (rect (le_min hab haS) (min_le_right b S) hF) := by
  classical
  apply Lp.ext
  filter_upwards [horizonRestrict_ae hST (emb μ T (rect hab hbT hF)),
    (ae_mono (predMeasure_mono (ℱ := ℱ) (μ := μ) hST)) (coeFn_emb T (rect hab hbT hF)),
    coeFn_emb S (rect (le_min hab haS) (min_le_right b S) hF),
    ae_mem_pred_horizon (ℱ := ℱ) (μ := μ) S] with z hr hT hS hz
  rw [hr, hT, hS, uncurry_rect, uncurry_rect]
  have heq : z ∈ Ioc a b ×ˢ F ↔ z ∈ Ioc a (min b S) ×ˢ F := by
    simp only [mem_prod, mem_Ioc, le_min_iff]
    exact ⟨fun h ↦ ⟨⟨h.1.1, h.1.2, hz.1.2⟩, h.2⟩,
      fun h ↦ ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩⟩
  by_cases hzab : z ∈ Ioc a b ×ˢ F
  · rw [indicator_of_mem hzab, indicator_of_mem (heq.mp hzab)]
  · rw [indicator_of_notMem hzab, indicator_of_notMem (fun h ↦ hzab (heq.mpr h))]

theorem horizonRestrict_rect_zero {S T a b : ℝ≥0} (hST : S ≤ T)
    (hab : a ≤ b) (hbT : b ≤ T) (haS : S < a) {F : Set Ω}
    (hF : MeasurableSet[ℱ a] F) :
    horizonRestrict hST (emb μ T (rect hab hbT hF)) = 0 := by
  apply Lp.ext
  filter_upwards [horizonRestrict_ae hST (emb μ T (rect hab hbT hF)),
    (ae_mono (predMeasure_mono (ℱ := ℱ) (μ := μ) hST)) (coeFn_emb T (rect hab hbT hF)),
    ae_mem_pred_horizon (ℱ := ℱ) (μ := μ) S, Lp.coeFn_zero ℝ 2 (predMeasure ℱ μ S)]
    with z hr hT hz hzero
  rw [hr, hT, uncurry_rect, hzero]
  exact indicator_of_notMem (fun h ↦ (not_lt_of_ge (hz.1.2.trans haS.le)) h.1.1) _

/-- Horizon independence is proved for the same original Brownian source,
not through equality of the marginal distributions of its integral. -/
theorem itoAt_horizon (hB : BrownianFiltration μ ℱ B) (j : J)
    {S T t : ℝ≥0} (hST : S ≤ T) (htS : t ≤ S) :
    (itoAt hB j S t).comp (horizonRestrict hST) = itoAt hB j T t := by
  apply clm_ext_rect
  intro a b hab hbT F hF
  change itoAt hB j S t (horizonRestrict hST (emb μ T (rect hab hbT hF))) = _
  rcases le_or_gt a S with haS | hSa
  · rw [horizonRestrict_rect hST hab hbT haS hF]
    apply Lp.ext
    filter_upwards [itoAt_rect hB j (le_min hab haS) (min_le_right b S) hF t,
      itoAt_rect hB j hab hbT hF t] with ω hS hT
    rw [hS, hT, min_assoc, min_eq_right htS]
  · rw [horizonRestrict_rect_zero hST hab hbT hSa hF, map_zero]
    apply Lp.ext
    filter_upwards [itoAt_rect hB j hab hbT hF t, Lp.coeFn_zero ℝ 2 μ] with ω hT hz
    simp only [hz, hT, min_eq_right (htS.trans (hSa.le.trans hab)),
      min_eq_right (htS.trans hSa.le), sub_self, indicator_zero, Pi.zero_apply]

theorem itoCont_horizon_at (hB : BrownianFiltration μ ℱ B) (j : J)
    {S T : ℝ≥0} (hST : S ≤ T) (f : Lp ℝ 2 (predMeasure ℱ μ T)) (t : ℝ≥0) :
    itoCont B j S (horizonRestrict hST f) t =ᵐ[μ]
      itoCont B j T f (min t S) := by
  have heq := congrArg (fun L : Lp ℝ 2 (predMeasure ℱ μ T) →L[ℝ] Lp ℝ 2 μ ↦ L f)
    (itoAt_horizon hB j hST (min_le_right t S))
  have hmin : min (min t S) T = min t S := min_eq_left ((min_le_right t S).trans hST)
  filter_upwards [itoCont_version hB j (S) (horizonRestrict hST f) t,
    itoCont_version hB j T f (min t S)] with ω hS hT
  simp only [ContinuousLinearMap.comp_apply] at heq
  rw [heq] at hS
  rw [hmin] at hT
  exact hS.trans hT.symm

end
end MindFormal.GroupsWorld
