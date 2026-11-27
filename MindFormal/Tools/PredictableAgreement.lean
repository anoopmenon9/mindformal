import MindFormal.Tools.LocalNoise
set_option linter.style.header false

/-!
**Agreement up to a time that need not be a stopping time.** Two reflected equations whose
coefficients agree along a solution on a predictable set `[0, τ]` have solutions that agree up to
`τ`, for any `τ` whose interval `[0, τ]` is predictable. Up to `τ` the free paths differ by the
difference process cut by `[0, τ]`: the drift integrals agree there pointwise, and the integral of
the integrand cut by the complement of `[0, τ]` is zero up to `τ`, path by path, because its squared
size there is zero (`itoVecCont_eq_zero_of_sqIntegral`); the Grönwall step of `eq_of_agree_cut`
then applies. A statement at almost every time on almost every path of a predictable property holds
almost everywhere for the integrand measure (`ae_predMeasure_of_ae_ae`), so the agreement need hold
only at almost every time.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

namespace ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- A predictable property that holds, on almost every path, at almost every time holds almost
everywhere for the integrand measure. -/
theorem ae_predMeasure_of_ae_ae [SFinite μ] {T : ℝ≥0} {P : ℝ≥0 × Ω → Prop}
    (hP : MeasurableSet[ℱ.predictable] {z | P z}) (h : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasure, P (s, ω)) :
    ∀ᵐ z ∂(predMeasure ℱ μ T), P z := by
  have hc : MeasurableSet[ℱ.predictable] {z | ¬ P z} := hP.compl
  rw [ae_iff, predMeasure, trim_measurableSet_eq ℱ.predictable_le_prod hc,
    Measure.prod_apply_symm (ℱ.predictable_le_prod _ hc)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [h] with ω hω
  exact ae_iff.mp (ae_restrict_of_ae hω)

namespace LipschitzCoeff

variable [Fintype I] [Fintype J] {T : ℝ≥0} [IsProbabilityMeasure μ]
  (hB : BrownianFiltration μ ℱ B) {τ : Ω → WithTop ℝ≥0}
  (hS : MeasurableSet[ℱ.predictable] (stopSet τ))

include hB in
/-- **Up to `τ`, the free paths differ by the difference process cut by `[0, τ]`**, almost surely at
every time up to `τ`, for any `τ` whose interval is predictable. -/
theorem freePath_sub_eq_stopDiff (c c' : LipschitzCoeff ℱ I J) (x₀ : Ω → I → ℝ)
    (X X' : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, ∀ r : ℝ≥0, (r : WithTop ℝ≥0) ≤ τ ω →
      c.freePath B x₀ X r ω - c'.freePath B x₀ X' r ω = stopDiff (B := B) hS c c' X X' r ω := by
  set f : I → J → Lp ℝ 2 (predMeasure ℱ μ T) := fun i k ↦ c.ampLp X i k - c'.ampLp X' i k
  set gS : I → J → Lp ℝ 2 (predMeasure ℱ μ T) := fun i k ↦ restrictPred (stopSet τ) hS (f i k)
  set gN : I → J → Lp ℝ 2 (predMeasure ℱ μ T) := fun i k ↦
    restrictPred (stopSet τ)ᶜ hS.compl (f i k)
  have hsplit : ∀ i, (fun k ↦ gS i k + gN i k) = f i := fun i ↦ funext fun k ↦ by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (gS i k) (gN i k), coeFn_indicatorCLM _ hS (f i k),
      coeFn_indicatorCLM _ hS.compl (f i k)] with z h0 h1 h2
    rw [h0, Pi.add_apply]
    change (indicatorCLM _ hS (f i k) : _ → ℝ) z + (indicatorCLM _ hS.compl (f i k) : _ → ℝ) z = _
    rw [h1, h2, Set.indicator_self_add_compl_apply]
  -- the part cut by the complement is the integrand off `[0, τ]`, at almost every time
  have hgN : ∀ i, ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)), ∀ k,
      gN i k (s, ω) = (stopSet τ)ᶜ.indicator (f i k) (s, ω) := by
    intro i
    refine ae_ae_of_ae_predMeasure (ℱ := ℱ)
      (P := fun z ↦ ∀ k, gN i k z = (stopSet τ)ᶜ.indicator (f i k) z) ?_ ?_
    · let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun k ↦ (Lp.stronglyMeasurable (gN i k)).measurableSet_eq_fun
        ((Lp.stronglyMeasurable (f i k)).indicator hS.compl)
    · filter_upwards [ae_all_iff.mpr fun k ↦ coeFn_indicatorCLM _ hS.compl (f i k)] with z h k
      exact h k
  filter_upwards [ae_integrableOn_section ((c.memLp_drift X).integrable one_le_two),
    ae_integrableOn_section ((c'.memLp_drift X').integrable one_le_two),
    ae_all_iff.mpr fun i ↦ itoVecCont_sub hB T (c.ampLp X i) (c'.ampLp X' i),
    ae_all_iff.mpr fun i ↦ itoVecCont_add hB T (gS i) (gN i),
    ae_all_iff.mpr fun i ↦ itoVecCont_eq_zero_of_sqIntegral hB (gN i),
    ae_all_iff.mpr hgN] with ω h1 h2 hsub hadd hzero hgN' r hr
  have hsubI : Ioc 0 (min r T) ⊆ Ioc 0 T := Ioc_subset_Ioc_right (min_le_right r T)
  have hin : ∀ s ∈ Ioc 0 (min r T), (s, ω) ∈ stopSet τ := fun s hs ↦
    (WithTop.coe_le_coe.mpr (hs.2.trans (min_le_left r T))).trans hr
  -- the drift integrals agree with the cut one up to `τ`
  have hd : driftPath (fun z ↦ c.drift z (X z)) T r ω - driftPath (fun z ↦ c'.drift z (X' z)) T r ω
      = driftPath ((stopSet τ).indicator (rateDiff c c' X X')) T r ω := by
    rw [driftPath, driftPath, driftPath, ← integral_sub (h1.mono_set hsubI) (h2.mono_set hsubI)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp only [Set.indicator_of_mem (hin s hs), rateDiff]
  -- the integral cut by the complement is zero up to `τ`
  have hN : ∀ i, itoVecCont B T (gN i) r ω = 0 := by
    intro i
    have hsq : sqIntegral (min r T) (fun z k ↦ gN i k z) ω = 0 := by
      have hz : ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 (min r T))), ∑ k, ‖gN i k (s, ω)‖ₑ ^ 2 = 0 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubI (hgN' i),
          ae_restrict_mem measurableSet_Ioc] with s hs hsI
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [hs k, Set.indicator_of_notMem (not_not.mpr (hin s hsI))]
        simp
      unfold sqIntegral
      rw [lintegral_congr_ae hz]
      simp
    rw [← itoVecCont_min]
    exact hzero i (min r T) (min_le_right r T) hsq (min r T) le_rfl
  funext i
  have e1 := hsub i r
  have e2 := hadd i r
  rw [hsplit i] at e2
  have hdi := congrFun hd i
  simp only [Pi.sub_apply] at hdi
  simp only [freePath, stopDiff, Pi.add_apply, Pi.sub_apply]
  change itoVecCont B T (c.ampLp X i) r ω - itoVecCont B T (c'.ampLp X' i) r ω =
    itoVecCont B T (f i) r ω at e1
  change itoVecCont B T (f i) r ω = itoVecCont B T (gS i) r ω + itoVecCont B T (gN i) r ω at e2
  change _ = _ + itoVecCont B T (gS i) r ω
  rw [hN i] at e2
  linarith

end LipschitzCoeff

namespace LocalCoeff

variable [Fintype I] [Fintype J] (c : LocalCoeff ℱ I J) {T : ℝ≥0} [IsProbabilityMeasure μ]
  (hB : BrownianFiltration μ ℱ B) (reflect : PathReflection I) {x₀ : Ω → I → ℝ}

include hB in
/-- **Agreement up to a time whose interval is predictable.** Let `Z` solve the reflected equation
with coefficients `c` and `Z'` with coefficients `c'` (both Lipschitz on bounded sets, of linear
growth), from one start, on `[0,T]`. If `[0, τ]` is predictable (`τ` need not be a stopping time)
and, almost surely, at almost every positive time up to `τ` the two drifts and the two amplitudes
agree along `Z`, then almost surely `Z` and `Z'` agree at every time up to `τ`. -/
theorem eq_of_agree_on {τ : Ω → WithTop ℝ≥0} (hS : MeasurableSet[ℱ.predictable] (stopSet τ))
    (c' : LocalCoeff ℱ I J) {Z Z' : ℝ≥0 → Ω → I → ℝ}
    (hZ : c.IsSolution (μ := μ) (T := T) B reflect x₀ Z)
    (hZ' : c'.IsSolution (μ := μ) (T := T) B reflect x₀ Z')
    (hagree : ∀ᵐ ω ∂μ, ∀ᵐ s : ℝ≥0 ∂timeMeasure, 0 < s → (s : WithTop ℝ≥0) ≤ τ ω →
      c.drift (s, ω) (Z s ω) = c'.drift (s, ω) (Z s ω) ∧
        c.amp (s, ω) (Z s ω) = c'.amp (s, ω) (Z s ω)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → Z t ω = Z' t ω := by
  set ρ' : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (exitTime Z n ω) (exitTime Z' n ω)
  have hρ' : ∀ n, IsStoppingTime ℱ (ρ' n) := fun n ↦
    (isStoppingTime_exitTime hZ.2.1 hZ.1 n).min (isStoppingTime_exitTime hZ'.2.1 hZ'.1 n)
  set ρ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (τ ω) (ρ' n ω)
  have hSρ : ∀ n, MeasurableSet[ℱ.predictable] (stopSet (ρ n)) := fun n ↦ by
    have he : stopSet (ρ n) = stopSet τ ∩ stopSet (ρ' n) := by
      ext z
      change (z.1 : WithTop ℝ≥0) ≤ min (τ z.2) (ρ' n z.2) ↔
        (z.1 : WithTop ℝ≥0) ≤ τ z.2 ∧ (z.1 : WithTop ℝ≥0) ≤ ρ' n z.2
      exact le_min_iff
    rw [he]
    exact hS.inter (measurableSet_stopSet (hρ' n))
  have hZp : Measurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦ Z z.1 z.2 :=
    (StronglyAdapted.isStronglyPredictable_of_leftContinuous hZ.2.1 fun ω _ ↦
      (hZ.1 ω).continuousWithinAt).measurable
  -- the agreement at almost every point of `[0, τ]` for the integrand measure
  have hP : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | z ∈ stopSet τ →
      c.drift z (Z z.1 z.2) = c'.drift z (Z z.1 z.2) ∧
        c.amp z (Z z.1 z.2) = c'.amp z (Z z.1 z.2)} := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have he : {z : ℝ≥0 × Ω | z ∈ stopSet τ → c.drift z (Z z.1 z.2) = c'.drift z (Z z.1 z.2) ∧
        c.amp z (Z z.1 z.2) = c'.amp z (Z z.1 z.2)} = (stopSet τ)ᶜ ∪
          ({z | c.drift z (Z z.1 z.2) = c'.drift z (Z z.1 z.2)} ∩
            {z | c.amp z (Z z.1 z.2) = c'.amp z (Z z.1 z.2)}) := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff]
      tauto
    rw [he]
    exact hS.compl.union (((c.stronglyMeasurable_drift hZp).measurableSet_eq_fun
      (c'.stronglyMeasurable_drift hZp)).inter
        ((stronglyMeasurable_coeff_comp c.amp_meas c.continuous_amp hZp).measurableSet_eq_fun
          (stronglyMeasurable_coeff_comp c'.amp_meas c'.continuous_amp hZp)))
  have hagP := ae_predMeasure_of_ae_ae (T := T) hP (by
    filter_upwards [hagree] with ω hω
    have hz : ∀ᵐ s : ℝ≥0 ∂timeMeasure, s ≠ 0 := by
      refine ae_iff.mpr ?_
      simpa using MathFin.ItoIntegralL2.timeMeasure_singleton 0
    filter_upwards [hω, hz] with s hs hs0 hsτ
    exact hs (pos_iff_ne_zero.mpr hs0) hsτ)
  have h : ∀ n : ℕ, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ρ n ω → Z t ω = Z' t ω := by
    intro n
    have hU := (c.isSolutionUntil_truncate hB reflect hZ n (hρ' n)
      fun ω ↦ min_le_left _ _).mono fun ω ↦ min_le_right (τ ω) (ρ' n ω)
    have hU' := (c'.isSolutionUntil_truncate hB reflect hZ' n (hρ' n)
      fun ω ↦ min_le_right _ _).mono fun ω ↦ min_le_right (τ ω) (ρ' n ω)
    refine LipschitzCoeff.eq_of_agree_cut hB (hSρ n) reflect (c.truncate n) (c'.truncate n) hU hU'
      (fun X X' ↦ LipschitzCoeff.freePath_sub_eq_stopDiff hB (hSρ n) _ _ x₀ X X') ?_
    filter_upwards [hagP, ae_pos_predMeasure T] with z h1 h0 hz
    have hz' : (z.1 : WithTop ℝ≥0) ≤ min (τ z.2) (ρ' n z.2) := hz
    have hn : ‖Z z.1 z.2‖ ≤ (n : ℝ≥0) := norm_le_of_le_exitTime (hZ.1 z.2) h0
      (hz'.trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [(c.truncate_eq hn z).1, (c'.truncate_eq hn z).1, (c.truncate_eq hn z).2,
      (c'.truncate_eq hn z).2]
    exact h1 (hz'.trans (min_le_left _ _))
  filter_upwards [ae_all_iff.mpr h] with ω hω t ht
  obtain ⟨n, hn, hn'⟩ := ((eventually_lt_exitTime (hZ.1 ω) t).and
    (eventually_lt_exitTime (hZ'.1 ω) t)).exists
  exact hω n t (le_min ht (le_min hn.le hn'.le))

end LocalCoeff

end ItoFiltration

end
end MindFormal
