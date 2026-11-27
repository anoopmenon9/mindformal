import MindFormal.Tools.A617Settling.LikelihoodAlgebra
import MindFormal.Tools.GroupsWorld.EnergyRestriction
import MindFormal.Tools.StateNoise
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-! A bounded likelihood switched on after a stopping time does not change
the mass of any event known at that time. The event gates the integrand;
both gated and ungated likelihoods are normalized. No martingale property
or conditional expectation of the likelihood is used. -/

namespace MindFormal.A907OutputSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter ItoFiltration GroupsWorld A617Settling
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {𝒢 : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

/-- The stopping time `σ` kept on the event `S` and sent to infinity off it. -/
def gateTime (σ : Ω → WithTop ℝ≥0) (S : Set Ω) : Ω → WithTop ℝ≥0 :=
  S.piecewise σ (fun _ ↦ ⊤)

theorem gateTime_stopping {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝒢 σ) {S : Set Ω}
    (hS : MeasurableSet[hσ.measurableSpace] S) : IsStoppingTime 𝒢 (gateTime σ S) := by
  intro t
  have h : {ω | gateTime σ S ω ≤ (t : WithTop ℝ≥0)} = S ∩ {ω | σ ω ≤ t} := by
    ext ω
    by_cases hω : ω ∈ S
    · simp [gateTime, hω]
    · simp only [gateTime, piecewise_eq_of_notMem _ _ _ hω, mem_ofPred_eq, mem_inter_iff, hω,
        false_and, iff_false]
      exact not_le.mpr (WithTop.coe_lt_top t)
  rw [h]
  exact hS.2 t

omit [IsProbabilityMeasure μ] in
theorem itoVec_version (hB : BrownianFiltration μ 𝒢 B) (T : ℝ≥0) [IsProbabilityMeasure μ]
    (f : J → Lp ℝ 2 (predMeasure 𝒢 μ T)) :
    (itoVec hB T f : Ω → ℝ) =ᵐ[μ] fun ω ↦ itoVecCont B T f T ω := by
  filter_upwards [(itoVecCont_spec hB T f).2.2.2 T,
    Lp.coeFn_finsetSum Finset.univ fun j ↦ ito hB j T (f j)] with ω h1 h2
  rw [h1, min_self]
  change (⇑(∑ j, ito hB j T (f j)) ω) = _
  rw [h2, Finset.sum_apply]
  rfl

/-- The vector integral of the gated integrand is the gated integral. -/
theorem gated_ito (hB : BrownianFiltration μ 𝒢 B) (T : ℝ≥0)
    (g : J → Lp ℝ 2 (predMeasure 𝒢 μ T))
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝒢 σ)
    (hgσ : ∀ j, restrictPred (stopSet σ) (measurableSet_stopSet hσ) (g j) = 0)
    {S : Set Ω} (hS : MeasurableSet[hσ.measurableSpace] S) :
    (itoVec hB T (fun j ↦ restrictPred (stopSet (gateTime σ S))
        (measurableSet_stopSet (gateTime_stopping hσ hS)) (g j)) : Ω → ℝ) =ᵐ[μ]
      S.piecewise (fun _ ↦ 0) (itoVec hB T g : Ω → ℝ) := by
  have hG := gateTime_stopping hσ hS
  filter_upwards [itoVec_version hB T (fun j ↦ restrictPred (stopSet (gateTime σ S))
      (measurableSet_stopSet hG) (g j)),
    itoVecCont_stopSet hB T g hG, itoVecCont_stopSet hB T g hσ, itoVec_version hB T g,
    itoVecCont_eq_zero hB T (f := fun j ↦ restrictPred (stopSet σ)
      (measurableSet_stopSet hσ) (g j)) hgσ] with ω h1 h2 h3 h4 h5
  rw [h1, h2 T]
  by_cases hω : ω ∈ S
  · rw [piecewise_eq_of_mem _ _ _ hω]
    have he : stoppedProcess (itoVecCont B T g) (gateTime σ S) T ω =
        stoppedProcess (itoVecCont B T g) σ T ω := by
      simp only [stoppedProcess, gateTime, piecewise_eq_of_mem _ _ _ hω]
    rw [he, ← h3 T, h5 T]
  · rw [piecewise_eq_of_notMem _ _ _ hω, h4]
    simp only [stoppedProcess, gateTime, piecewise_eq_of_notMem _ _ _ hω, le_top, min_eq_left]
    rfl

omit [IsProbabilityMeasure μ] in
theorem finiteRow_energyDensity (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure 𝒢 μ T))
    (z : ℝ≥0 × Ω) : rowEnergyDensity (finiteRow T f) z = ∑ j, (f j z) ^ 2 := by
  rw [rowEnergyDensity_eq, tsum_fintype]
  rfl

/-- The energy of `f` plus the gated `g`: that of `f + g` on `S`, that of `f` off it. -/
theorem gated_energy (T : ℝ≥0) (f g : J → Lp ℝ 2 (predMeasure 𝒢 μ T))
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝒢 σ)
    (hgσ : ∀ j, restrictPred (stopSet σ) (measurableSet_stopSet hσ) (g j) = 0)
    {S : Set Ω} (hS : MeasurableSet[hσ.measurableSpace] S) :
    ∀ᵐ ω ∂μ, rowEnergyPath (finiteRow T (fun j ↦ f j + (g j - restrictPred
        (stopSet (gateTime σ S)) (measurableSet_stopSet (gateTime_stopping hσ hS)) (g j)))) T ω =
      if ω ∈ S then rowEnergyPath (finiteRow T (fun j ↦ f j + g j)) T ω
      else rowEnergyPath (finiteRow T f) T ω := by
  have hG := gateTime_stopping hσ hS
  set G := stopSet (gateTime σ S)
  set P := stopSet σ
  have hGm : MeasurableSet[𝒢.predictable] G := measurableSet_stopSet hG
  have hPm : MeasurableSet[𝒢.predictable] P := measurableSet_stopSet hσ
  set h : J → Lp ℝ 2 (predMeasure 𝒢 μ T) := fun j ↦ f j + (g j - restrictPred G hGm (g j))
  set fg : J → Lp ℝ 2 (predMeasure 𝒢 μ T) := fun j ↦ f j + g j
  set Df := rowEnergyDensity (finiteRow T f)
  set Dfg := rowEnergyDensity (finiteRow T fg)
  set Dh := rowEnergyDensity (finiteRow T h)
  have hpt : ∀ᵐ z ∂predMeasure 𝒢 μ T, ∀ j, h j z = f j z + g j z - G.indicator (g j) z ∧
      fg j z = f j z + g j z ∧ P.indicator (g j) z = 0 := by
    refine ae_all_iff.mpr fun j ↦ ?_
    have hz := (Lp.coeFn_zero ℝ 2 (predMeasure 𝒢 μ T))
    have hp := coeFn_indicatorCLM P hPm (g j)
    rw [hgσ j] at hp
    filter_upwards [Lp.coeFn_add (f j) (g j - restrictPred G hGm (g j)),
      Lp.coeFn_sub (g j) (restrictPred G hGm (g j)), coeFn_indicatorCLM G hGm (g j),
      Lp.coeFn_add (f j) (g j), hp, hz] with z h1 h2 h3 h4 h5 h6
    refine ⟨?_, h4, ?_⟩
    · rw [h1, Pi.add_apply, h2, Pi.sub_apply, h3]
      ring
    · rw [← h5, h6]
      rfl
  have hE3 : Dh =ᵐ[predMeasure 𝒢 μ T] G.indicator Df + Gᶜ.indicator Dfg := by
    filter_upwards [hpt] with z hz
    rw [Pi.add_apply]
    by_cases hzG : z ∈ G
    · rw [indicator_of_mem hzG, indicator_of_notMem (notMem_compl_iff.mpr hzG), add_zero]
      simp only [Dh, Df, finiteRow_energyDensity]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hz j).1, indicator_of_mem hzG]
      ring
    · rw [indicator_of_notMem hzG, indicator_of_mem (mem_compl hzG), zero_add]
      simp only [Dh, Dfg, finiteRow_energyDensity]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hz j).1, indicator_of_notMem hzG, (hz j).2.1]
      ring
  have hE4 : Dfg =ᵐ[predMeasure 𝒢 μ T] P.indicator Df + Pᶜ.indicator Dfg := by
    filter_upwards [hpt] with z hz
    by_cases hzP : z ∈ P
    · rw [Pi.add_apply, indicator_of_mem hzP, indicator_of_notMem (notMem_compl_iff.mpr hzP),
        add_zero]
      simp only [Dfg, Df, finiteRow_energyDensity]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hg0 := (hz j).2.2
      rw [indicator_of_mem hzP] at hg0
      rw [(hz j).2.1, hg0, add_zero]
    · rw [Pi.add_apply, indicator_of_notMem hzP, indicator_of_mem (mem_compl hzP), zero_add]
  have hmf := rowEnergyDensity_measurable (finiteRow T f)
  have hmfg := rowEnergyDensity_measurable (finiteRow T fg)
  have hmh := rowEnergyDensity_measurable (finiteRow T h)
  have h3 := driftPath_congr_pred T hmh ((hmf.indicator hGm).add (hmfg.indicator hGm.compl)) hE3
  have h4 := driftPath_congr_pred T hmfg ((hmf.indicator hPm).add (hmfg.indicator hPm.compl)) hE4
  filter_upwards [h3, h4] with ω h3 h4
  change driftPath Dh T T ω = if ω ∈ S then driftPath Dfg T T ω else driftPath Df T T ω
  rw [h3 T]
  by_cases hω : ω ∈ S
  · simp only [hω, ↓reduceIte]
    rw [h4 T]
    unfold driftPath
    congr 1
    funext s
    have hiff : ((s, ω) ∈ G) ↔ ((s, ω) ∈ P) := by
      simp only [G, P, stopSet, mem_ofPred_eq, gateTime, piecewise_eq_of_mem _ _ _ hω]
    by_cases hs : (s, ω) ∈ P
    · rw [Pi.add_apply, Pi.add_apply, indicator_of_mem (hiff.mpr hs), indicator_of_mem hs,
        indicator_of_notMem (notMem_compl_iff.mpr (hiff.mpr hs)),
        indicator_of_notMem (notMem_compl_iff.mpr hs)]
    · rw [Pi.add_apply, Pi.add_apply, indicator_of_notMem (fun h ↦ hs (hiff.mp h)),
        indicator_of_notMem hs, indicator_of_mem (mem_compl (fun h ↦ hs (hiff.mp h))),
        indicator_of_mem (mem_compl hs)]
  · simp only [hω, ↓reduceIte]
    unfold driftPath
    congr 1
    funext s
    have hs : (s, ω) ∈ G := by
      simp only [G, stopSet, mem_ofPred_eq, gateTime, piecewise_eq_of_notMem _ _ _ hω, le_top]
    rw [Pi.add_apply, indicator_of_mem hs, indicator_of_notMem (notMem_compl_iff.mpr hs),
      add_zero]

theorem itoVec_sub (hB : BrownianFiltration μ 𝒢 B) (T : ℝ≥0)
    (f g : J → Lp ℝ 2 (predMeasure 𝒢 μ T)) :
    itoVec hB T (fun j ↦ f j - g j) = itoVec hB T f - itoVec hB T g := by
  simp only [itoVec, map_sub, Finset.sum_sub_distrib]

/-- The likelihood of `f` plus the gated `g`: that of `f + g` on `S`, of `f` off it. -/
theorem gated_likelihood (hB : BrownianFiltration μ 𝒢 B) (T : ℝ≥0)
    (f g : J → Lp ℝ 2 (predMeasure 𝒢 μ T))
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝒢 σ)
    (hgσ : ∀ j, restrictPred (stopSet σ) (measurableSet_stopSet hσ) (g j) = 0)
    {S : Set Ω} (hS : MeasurableSet[hσ.measurableSpace] S) :
    boundedLikelihood hB T (fun j ↦ f j + (g j - restrictPred (stopSet (gateTime σ S))
        (measurableSet_stopSet (gateTime_stopping hσ hS)) (g j))) =ᵐ[μ]
      S.piecewise (boundedLikelihood hB T (fun j ↦ f j + g j)) (boundedLikelihood hB T f) := by
  have hG := gateTime_stopping hσ hS
  set g'' : J → Lp ℝ 2 (predMeasure 𝒢 μ T) := fun j ↦
    restrictPred (stopSet (gateTime σ S)) (measurableSet_stopSet hG) (g j)
  have hlin : itoVec hB T (fun j ↦ f j + (g j - g'' j)) =
      itoVec hB T f + (itoVec hB T g - itoVec hB T g'') := by
    rw [itoVec_add, itoVec_sub]
  filter_upwards [gated_ito hB T g hσ hgσ hS, gated_energy T f g hσ hgσ hS,
    Lp.coeFn_add (itoVec hB T f) (itoVec hB T g - itoVec hB T g''),
    Lp.coeFn_sub (itoVec hB T g) (itoVec hB T g''),
    Lp.coeFn_add (itoVec hB T f) (itoVec hB T g)] with ω hi he h1 h2 h3
  by_cases hω : ω ∈ S
  · rw [piecewise_eq_of_mem _ _ _ hω]
    simp only [boundedLikelihood]
    rw [hlin, he, h1, Pi.add_apply, h2, Pi.sub_apply, hi, piecewise_eq_of_mem _ _ _ hω,
      itoVec_add, h3, Pi.add_apply, sub_zero]
    simp only [hω, ↓reduceIte]
  · rw [piecewise_eq_of_notMem _ _ _ hω]
    simp only [boundedLikelihood]
    rw [hlin, he, h1, Pi.add_apply, h2, Pi.sub_apply, hi, piecewise_eq_of_notMem _ _ _ hω,
      sub_self, add_zero]
    simp only [hω, ↓reduceIte]

/-- **A tilt switched on after a stopping time keeps every event known at it.**
Both integrands are bounded predictable rows; `g` vanishes up to `σ`. -/
theorem gated_tilt_event (hB : BrownianFiltration μ 𝒢 B) (T : ℝ≥0)
    (f g : J → Lp ℝ 2 (predMeasure 𝒢 μ T)) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ j, ∀ᵐ p ∂predMeasure 𝒢 μ T, |f j p| ≤ K)
    (hg : ∀ j, ∀ᵐ p ∂predMeasure 𝒢 μ T, |g j p| ≤ K)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝒢 σ)
    (hgσ : ∀ j, restrictPred (stopSet σ) (measurableSet_stopSet hσ) (g j) = 0)
    {S : Set Ω} (hS : MeasurableSet[hσ.measurableSpace] S) :
    boundedTilt hB T (fun j ↦ f j + g j) S = boundedTilt hB T f S := by
  have hG := gateTime_stopping hσ hS
  have hSm : MeasurableSet S := hσ.measurableSpace_le S hS
  set g'' : J → Lp ℝ 2 (predMeasure 𝒢 μ T) := fun j ↦
    restrictPred (stopSet (gateTime σ S)) (measurableSet_stopSet hG) (g j)
  set h : J → Lp ℝ 2 (predMeasure 𝒢 μ T) := fun j ↦ f j + (g j - g'' j)
  have hhb : ∀ j, ∀ᵐ p ∂predMeasure 𝒢 μ T, |h j p| ≤ K + K := by
    intro j
    filter_upwards [hf j, hg j, Lp.coeFn_add (f j) (g j - g'' j), Lp.coeFn_sub (g j) (g'' j),
      coeFn_indicatorCLM (stopSet (gateTime σ S)) (measurableSet_stopSet hG) (g j)]
      with p h1 h2 h3 h4 h5
    change |(f j + (g j - g'' j) : Lp ℝ 2 (predMeasure 𝒢 μ T)) p| ≤ K + K
    rw [h3, Pi.add_apply, h4, Pi.sub_apply]
    change |f j p + (g j p - (restrictPred (stopSet (gateTime σ S))
      (measurableSet_stopSet hG) (g j)) p)| ≤ K + K
    rw [h5]
    by_cases hp : p ∈ stopSet (gateTime σ S)
    · rw [indicator_of_mem hp, sub_self, add_zero]
      linarith [h1]
    · rw [indicator_of_notMem hp, sub_zero]
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hnh := boundedLikelihood_normalized hB T h (K + K) (by linarith) hhb
  have hnf := boundedLikelihood_normalized hB T f K hK hf
  have hae := gated_likelihood hB T f g hσ hgσ hS
  have hS1 : (∫ ω in S, boundedLikelihood hB T h ω ∂μ) =
      ∫ ω in S, boundedLikelihood hB T (fun j ↦ f j + g j) ω ∂μ := by
    apply setIntegral_congr_ae hSm
    filter_upwards [hae] with ω hω hmem
    rw [hω, piecewise_eq_of_mem _ _ _ hmem]
  have hS2 : (∫ ω in Sᶜ, boundedLikelihood hB T h ω ∂μ) =
      ∫ ω in Sᶜ, boundedLikelihood hB T f ω ∂μ := by
    apply setIntegral_congr_ae hSm.compl
    filter_upwards [hae] with ω hω hmem
    rw [hω, piecewise_eq_of_notMem _ _ _ hmem]
  have hsplit_h := integral_add_compl hSm hnh.1
  have hsplit_f := integral_add_compl hSm hnf.1
  have heq : (∫ ω in S, boundedLikelihood hB T (fun j ↦ f j + g j) ω ∂μ) =
      ∫ ω in S, boundedLikelihood hB T f ω ∂μ := by
    rw [← hS1]
    linarith [hsplit_h, hsplit_f, hnh.2, hnf.2, hS2]
  have hint : IntegrableOn (boundedLikelihood hB T (fun j ↦ f j + g j)) S μ :=
    (hnh.1.integrableOn).congr_fun_ae (by
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hSm] with ω hω hmem
      rw [hω, piecewise_eq_of_mem _ _ _ hmem])
  rw [boundedTilt, boundedTilt, withDensity_apply _ hSm, withDensity_apply _ hSm,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal hnf.1.integrableOn
      (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le), heq]

end
end MindFormal.A907OutputSupport
