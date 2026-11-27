import MindFormal.Tools.GroupsWorld.HilbertStoppedBounds
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Locality of reflected Hilbert–Schmidt equations. Agreement of the
actual coefficients before a stopping time identifies the original paths.
The stopped estimate and Grönwall step retain all original sources. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Nat
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

namespace HSLipschitzCoeff
variable {T : ℝ≥0} (hB : BrownianFiltration μ ℱ B) {τ : Ω → WithTop ℝ≥0}
  (hS : MeasurableSet[ℱ.predictable] (stopSet τ)) (hτ : IsStoppingTime ℱ τ)

/-- The reflected equation on a finite horizon, required only up to τ. -/
def IsSolutionUntil (c : HSLipschitzCoeff ℱ I J) (hB : BrownianFiltration μ ℱ B)
    (reflect : PathReflection I)
    (x₀ : Ω → I → ℝ) (τ : Ω → WithTop ℝ≥0) (Z : ℝ≥0 → Ω → I → ℝ) : Prop :=
  (∀ ω, Continuous fun t ↦ Z t ω) ∧ StronglyAdapted ℱ Z ∧
    ∃ hZ : MemLp (fun z : ℝ≥0 × Ω ↦ Z z.1 z.2) 2 (predMeasure ℱ μ T),
      ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → Z t ω = c.solPath hB reflect x₀ (hZ.toLp _) t ω

/-- A solution solves the equation up to any time. -/
theorem IsSolution.isSolutionUntil {c : HSLipschitzCoeff ℱ I J} {reflect : PathReflection I}
    {x₀ : Ω → I → ℝ} {Z : ℝ≥0 → Ω → I → ℝ} (hZ : c.IsSolution (μ := μ) (T := T) hB reflect x₀ Z)
    (τ : Ω → WithTop ℝ≥0) : c.IsSolutionUntil (μ := μ) (T := T) hB reflect x₀ τ Z := by
  obtain ⟨hc, ha, hm, heq⟩ := hZ
  exact ⟨hc, ha, hm, by filter_upwards [heq] with ω hω t _ using hω t⟩

/-- A solution up to a time solves the equation up to any earlier time. -/
theorem IsSolutionUntil.mono {c : HSLipschitzCoeff ℱ I J} {reflect : PathReflection I}
    {x₀ : Ω → I → ℝ} {Z : ℝ≥0 → Ω → I → ℝ} {τ' : Ω → WithTop ℝ≥0}
    (hZ : c.IsSolutionUntil (μ := μ) (T := T) hB reflect x₀ τ Z) (hle : ∀ ω, τ' ω ≤ τ ω) :
    c.IsSolutionUntil (μ := μ) (T := T) hB reflect x₀ τ' Z := by
  obtain ⟨hc, ha, hm, heq⟩ := hZ
  exact ⟨hc, ha, hm, by filter_upwards [heq] with ω hω t ht using hω t (ht.trans (hle ω))⟩

include hB in
theorem eq_of_agree_cut (reflect : PathReflection I) (c c' : HSLipschitzCoeff ℱ I J)
    {x₀ : Ω → I → ℝ} {Z Z' : ℝ≥0 → Ω → I → ℝ}
    (hZ : c.IsSolutionUntil (μ := μ) (T := T) hB reflect x₀ τ Z)
    (hZ' : c'.IsSolutionUntil (μ := μ) (T := T) hB reflect x₀ τ Z')
    (hdec : ∀ X X' : Lp (I → ℝ) 2 (predMeasure ℱ μ T), ∀ᵐ ω ∂μ, ∀ r : ℝ≥0,
      (r : WithTop ℝ≥0) ≤ τ ω →
        c.freePath hB x₀ X r ω - c'.freePath hB x₀ X' r ω = stopDiff hB hS c c' X X' r ω)
    (hagree : ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ stopSet τ →
      c.drift z (Z z.1 z.2) = c'.drift z (Z z.1 z.2) ∧ c.amp z (Z z.1 z.2) = c'.amp z (Z z.1 z.2)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → Z t ω = Z' t ω := by
  obtain ⟨hc, ha, hm, heq⟩ := hZ
  obtain ⟨hc', ha', hm', heq'⟩ := hZ'
  set X := hm.toLp _
  set X' := hm'.toLp _
  have hZp : StronglyMeasurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦ Z z.1 z.2 :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous ha fun ω _ ↦ (hc ω).continuousWithinAt
  have hZp' : StronglyMeasurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦ Z' z.1 z.2 :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous ha' fun ω _ ↦
      (hc' ω).continuousWithinAt
  -- the agreement, almost everywhere for the integrand measure, at the class `X`
  have hagX : ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ stopSet τ →
      c.drift z (X z) = c'.drift z (X z) ∧ c.amp z (X z) = c'.amp z (X z) := by
    filter_upwards [hm.coeFn_toLp, hagree] with z h1 h2 hzS
    rw [h1]
    exact h2 hzS
  have hD := lintegral_iSup_stopDiff_sq_le hB hS c c' X X' hagX
  have h3 := hdec X X'
  -- the recursive bound on the stopped distance
  have hg : Measurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦
      (stopSet τ).indicator (fun z ↦ ‖Z z.1 z.2 - Z' z.1 z.2‖ₑ ^ 2) z := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((hZp.sub hZp').measurable.enorm.pow_const 2).indicator hS
  have hrec : ∀ t, stopDist τ X X' t
      ≤ c'.rate reflect T * ∫⁻ u in Set.Ioc 0 (min t T), stopDist τ X X' u ∂timeMeasure := by
    intro t
    have hcongr : stopDist τ X X' t = ∫⁻ z in cutSet t,
        (stopSet τ).indicator (fun z ↦ ‖Z z.1 z.2 - Z' z.1 z.2‖ₑ ^ 2) z ∂(predMeasure ℱ μ T) := by
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hm.coeFn_toLp, hm'.coeFn_toLp] with z h1 h2
      by_cases hzS : z ∈ stopSet τ
      · rw [Set.indicator_of_mem hzS, Set.indicator_of_mem hzS, h1, h2]
      · rw [Set.indicator_of_notMem hzS, Set.indicator_of_notMem hzS]
    rw [hcongr, lintegral_cutSet' hg, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun u ↦ ?_
    have hpt : ∀ᵐ ω ∂μ, (stopSet τ).indicator (fun z ↦ ‖Z z.1 z.2 - Z' z.1 z.2‖ₑ ^ 2) (u, ω)
        ≤ (reflect.lip : ℝ≥0∞) ^ 2 * (⨆ r ≤ u, ‖stopDiff hB hS c c' X X' r ω‖ₑ) ^ 2 := by
      filter_upwards [heq, heq', h3, c.continuous_freePath hB x₀ X,
        c'.continuous_freePath hB x₀ X'] with ω h1 h2 h3 h4 h5
      by_cases hu : (u, ω) ∈ stopSet τ
      · rw [Set.indicator_of_mem hu, h1 u hu, h2 u hu]
        have hsup : (⨆ r ≤ u, ‖c.freePath hB x₀ X r ω - c'.freePath hB x₀ X' r ω‖ₑ)
            = ⨆ r ≤ u, ‖stopDiff hB hS c c' X X' r ω‖ₑ := by
          refine iSup_congr fun r ↦ iSup_congr fun hr ↦ ?_
          rw [h3 r ((WithTop.coe_le_coe.mpr hr).trans hu)]
        calc ‖c.solPath hB reflect x₀ X u ω - c'.solPath hB reflect x₀ X' u ω‖ₑ ^ 2
            ≤ (reflect.lip * ⨆ r ≤ u, ‖c.freePath hB x₀ X r ω - c'.freePath hB x₀ X' r ω‖ₑ) ^ 2 :=
              pow_le_pow_left₀ zero_le (enorm_reflectPath_sub_le reflect T h4 h5 u) 2
          _ = _ := by rw [hsup]; ring
      · rw [Set.indicator_of_notMem hu]; exact zero_le
    have htm : timeMeasure (Set.Ioc 0 (min u T)) ≤ T := by
      rw [timeMeasure_Ioc_zero]; exact_mod_cast min_le_right u T
    calc ∫⁻ ω, (stopSet τ).indicator (fun z ↦ ‖Z z.1 z.2 - Z' z.1 z.2‖ₑ ^ 2) (u, ω) ∂μ
        ≤ ∫⁻ ω, (reflect.lip : ℝ≥0∞) ^ 2
            * (⨆ r ≤ u, ‖stopDiff hB hS c c' X X' r ω‖ₑ) ^ 2 ∂μ :=
          lintegral_mono_ae hpt
      _ = (reflect.lip : ℝ≥0∞) ^ 2
            * ∫⁻ ω, (⨆ r ≤ u, ‖stopDiff hB hS c c' X X' r ω‖ₑ) ^ 2 ∂μ :=
          lintegral_const_mul' _ _ (by simp)
      _ ≤ (reflect.lip : ℝ≥0∞) ^ 2 * (2 * (c'.L : ℝ≥0∞) ^ 2 * (timeMeasure (Set.Ioc 0 (min u T))
          + 4) * stopDist τ X X' u) := by
          gcongr
          exact hD u
      _ ≤ (reflect.lip : ℝ≥0∞) ^ 2 * (2 * (c'.L : ℝ≥0∞) ^ 2
          * (T + 4) * stopDist τ X X' u) := by
          gcongr
      _ = c'.rate reflect T * stopDist τ X X' u := by rw [coe_rate]; ring
  -- the Grönwall step: the stopped distance is zero
  have hle : ∀ t, stopDist τ X X' t ≤ stopDist τ X X' T := fun t ↦ by
    rw [stopDist, ← setLIntegral_cutSet_min]
    exact lintegral_mono_set (cutSet_mono (min_le_right t T))
  have hfin : stopDist τ X X' T < ∞ := by
    refine lt_of_le_of_lt (setLIntegral_le_lintegral _ _) (lt_of_le_of_lt (lintegral_mono
      fun z ↦ Set.indicator_le_self _ _ z) ?_)
    exact lintegral_sq_lt_top ((Lp.memLp X).sub (Lp.memLp X'))
  have h0 : stopDist τ X X' T = 0 :=
    ItoFiltration.LipschitzCoeff.eq_zero_of_le_integral hfin hle hrec
  -- so the stopped difference process vanishes up to `T`
  have hDT := hD T
  rw [h0, mul_zero, nonpos_iff_eq_zero] at hDT
  obtain ⟨hDm, hDc⟩ := stopDiff_regular hB hS c c' X X'
  have hsup0 := (lintegral_eq_zero_iff' ((aemeasurable_iSup_le hDm hDc T).pow_const 2)).mp hDT
  filter_upwards [heq, heq', h3, c.continuous_freePath hB x₀ X, c'.continuous_freePath hB x₀ X',
    hsup0] with ω h1 h2 h3 h4 h5 h6 t ht
  have h6' : ∀ r ≤ T, stopDiff hB hS c c' X X' r ω = 0 := by
    intro r hr
    have hs : (⨆ r ≤ T, ‖stopDiff hB hS c c' X X' r ω‖ₑ) = 0 := by
      simpa using h6
    exact enorm_eq_zero.mp (le_antisymm ((le_iSup₂ (f := fun r (_ : r ≤ T) ↦
      ‖stopDiff hB hS c c' X X' r ω‖ₑ) r hr).trans hs.le) zero_le)
  rw [h1 t ht, h2 t ht]
  simp only [solPath]
  rw [← reflectPath_min, ← reflectPath_min reflect T (fun s ↦ c'.freePath hB x₀ X' s ω)]
  have hbound := enorm_reflectPath_sub_le reflect T h4 h5 (min t T)
  have hzero : (⨆ r ≤ min t T, ‖c.freePath hB x₀ X r ω - c'.freePath hB x₀ X' r ω‖ₑ) = 0 := by
    refine le_antisymm (iSup₂_le fun r hr ↦ ?_) zero_le
    have hrτ : (r : WithTop ℝ≥0) ≤ τ ω :=
      (WithTop.coe_le_coe.mpr (hr.trans (min_le_left t T))).trans ht
    rw [h3 r hrτ, h6' r (hr.trans (min_le_right t T)), enorm_zero]
  rw [hzero, mul_zero, nonpos_iff_eq_zero, enorm_eq_zero, sub_eq_zero] at hbound
  exact hbound

include hB hτ in
/-- **Agreement up to a stopping time, for solutions up to it.** Let `Z` solve the reflected
equation with coefficients `c` and `Z'` with coefficients `c'`, from one start, on `[0,T]` up to a
stopping time `τ`, every null set being known at time `0`. If along `Z`, up to `τ`, the two drifts
and the two amplitudes agree, then almost surely `Z` and `Z'` agree at every time up to `τ`. -/
theorem eq_of_agree_until_of_until (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (reflect : PathReflection I) (c c' : HSLipschitzCoeff ℱ I J) {x₀ : Ω → I → ℝ}
    {Z Z' : ℝ≥0 → Ω → I → ℝ} (hZ : c.IsSolutionUntil (μ := μ) (T := T) hB reflect x₀ τ Z)
    (hZ' : c'.IsSolutionUntil (μ := μ) (T := T) hB reflect x₀ τ Z')
    (hagree : ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, 0 < s → (s : WithTop ℝ≥0) ≤ τ ω →
      c.drift (s, ω) (Z s ω) = c'.drift (s, ω) (Z s ω) ∧
        c.amp (s, ω) (Z s ω) = c'.amp (s, ω) (Z s ω)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → Z t ω = Z' t ω := by
  refine eq_of_agree_cut hB (measurableSet_stopSet hτ) reflect c c' hZ hZ' (fun X X' ↦ ?_) ?_
  · filter_upwards [freePath_stopTime_sub hB hτ c c' x₀ X X'] with ω hω r hr
    have h := hω r
    rwa [stopTime_of_le hr] at h
  · have h := ae_predMeasure_of_ae_all (T := T) hnull (P := fun z ↦ 0 < z.1 → z ∈ stopSet τ →
      c.drift z (Z z.1 z.2) = c'.drift z (Z z.1 z.2) ∧ c.amp z (Z z.1 z.2) = c'.amp z (Z z.1 z.2))
      (by filter_upwards [hagree] with ω hω s hs0 hs using hω s hs0 hs)
    have hpos : ∀ᵐ z ∂(predMeasure ℱ μ T), 0 < z.1 := by
      have hsupp : ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ Set.Ioc 0 T ×ˢ (Set.univ : Set Ω) := by
        rw [predMeasure_eq_restrict]
        exact ae_restrict_mem (measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 T MeasurableSet.univ)
      filter_upwards [hsupp] with z hz using hz.1.1
    filter_upwards [h, hpos] with z h1 h2 hzS
    exact h1 h2 hzS

include hB hτ in
/-- **Agreement up to a stopping time.** Let `Z` solve the reflected equation with coefficients `c`
and `Z'` with coefficients `c'`, from one start, on `[0,T]`, every null set being known at time `0`.
If along `Z`, up to a stopping time `τ`, the two drifts and the two amplitudes agree, then almost
surely `Z` and `Z'` agree at every time up to `τ`. -/
theorem eq_of_agree_until (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (reflect : PathReflection I) (c c' : HSLipschitzCoeff ℱ I J) {x₀ : Ω → I → ℝ}
    {Z Z' : ℝ≥0 → Ω → I → ℝ} (hZ : c.IsSolution (μ := μ) (T := T) hB reflect x₀ Z)
    (hZ' : c'.IsSolution (μ := μ) (T := T) hB reflect x₀ Z')
    (hagree : ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, 0 < s → (s : WithTop ℝ≥0) ≤ τ ω →
      c.drift (s, ω) (Z s ω) = c'.drift (s, ω) (Z s ω) ∧
        c.amp (s, ω) (Z s ω) = c'.amp (s, ω) (Z s ω)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → Z t ω = Z' t ω :=
  eq_of_agree_until_of_until hB hτ hnull reflect c c' (IsSolution.isSolutionUntil hB hZ τ)
    (IsSolution.isSolutionUntil hB hZ' τ) hagree

end HSLipschitzCoeff
end
end MindFormal.GroupsWorld

