import MindFormal.Tools.ReflectedGlobal
set_option linter.style.header false

/-!
Two reflected equations whose coefficients agree along a solution up to a stopping time `τ` have
solutions that agree up to `τ`. The free paths stopped at `τ` differ by the drift integral of the
rates' difference cut by `[0, τ]` and the integral against the sources of the amplitudes' difference
cut by `[0, τ]` (`ItoStopping`: the integral stopped at `τ` is the integral of the integrand cut by
`[0, τ]`); on `[0, τ]` the coefficients are one Lipschitz map at two states, so the stopped squared
distance obeys `φ(t) ≤ rate ∫_{(0,t]} φ`, and the Grönwall iteration makes it zero. This is the
lemma behind restarts at stopping times (coefficients switched at `τ`) and behind localization
(coefficients truncated outside a bounded set agree with the original ones until the exit time).
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Nat
open MathFin.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)

namespace ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-! ### Stopping a time, a drift path and the integrand measure's null sets -/

/-- The time `t ∧ x`, for `x` possibly infinite. -/
def stopTime (x : WithTop ℝ≥0) (t : ℝ≥0) : ℝ≥0 := (min (t : WithTop ℝ≥0) x).untopA

theorem stopTime_of_le {x : WithTop ℝ≥0} {t : ℝ≥0} (h : (t : WithTop ℝ≥0) ≤ x) :
    stopTime x t = t := by
  rw [stopTime, min_eq_left h]; rfl

theorem stopTime_le (x : WithTop ℝ≥0) (t : ℝ≥0) : stopTime x t ≤ t := by
  induction x using WithTop.recTopCoe with
  | top => rw [stopTime_of_le le_top]
  | coe r => rw [stopTime, ← WithTop.coe_min]; exact min_le_left t r

/-- The times before `x`. -/
theorem measurableSet_le_withTop (x : WithTop ℝ≥0) :
    MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ x} := by
  induction x using WithTop.recTopCoe with
  | top =>
    have h : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ ⊤} = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ (le_top : _ ≤ (⊤ : WithTop ℝ≥0))
    rw [h]; exact MeasurableSet.univ
  | coe r =>
    have h : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ r} = Set.Iic r := by
      ext s; exact WithTop.coe_le_coe
    rw [h]; exact measurableSet_Iic

omit mΩ in
/-- **A drift path read at a stopped time** is the drift path of the rate cut by `[0, τ]`. -/
theorem driftPath_stopTime {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ≥0 × Ω → E) (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (r : ℝ≥0) (ω : Ω) :
    driftPath β T (stopTime (τ ω) r) ω = driftPath ((stopSet τ).indicator β) T r ω := by
  have hset : Set.Ioc 0 (min r T) ∩ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω}
      = Set.Ioc 0 (min (stopTime (τ ω) r) T) := by
    induction τ ω using WithTop.recTopCoe with
    | top =>
      rw [stopTime_of_le (le_top : (r : WithTop ℝ≥0) ≤ ⊤), Set.inter_eq_left]
      exact fun _ _ ↦ (le_top : _ ≤ (⊤ : WithTop ℝ≥0))
    | coe x =>
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, WithTop.coe_le_coe, stopTime,
        ← WithTop.coe_min]
      change (0 < s ∧ s ≤ min r T) ∧ s ≤ x ↔ 0 < s ∧ s ≤ min (min r x) T
      constructor
      · rintro ⟨⟨h0, h1⟩, h2⟩
        exact ⟨h0, le_min (le_min (h1.trans (min_le_left _ _)) h2) (h1.trans (min_le_right _ _))⟩
      · rintro ⟨h0, h1⟩
        exact ⟨⟨h0, le_min ((h1.trans (min_le_left _ _)).trans (min_le_left _ _))
          (h1.trans (min_le_right _ _))⟩, (h1.trans (min_le_left _ _)).trans (min_le_right _ _)⟩
  have hind : (fun s ↦ (stopSet τ).indicator β (s, ω))
      = {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω}.indicator fun s ↦ β (s, ω) := by
    funext s
    by_cases hs : (s : WithTop ℝ≥0) ≤ τ ω
    · rw [Set.indicator_of_mem (show (s, ω) ∈ stopSet τ from hs),
        Set.indicator_of_mem (show s ∈ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω} from hs)]
    · rw [Set.indicator_of_notMem (show (s, ω) ∉ stopSet τ from hs),
        Set.indicator_of_notMem (show s ∉ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω} from hs)]
  rw [driftPath, driftPath, hind, setIntegral_indicator (measurableSet_le_withTop (τ ω)), hset]

/-- A statement that holds at all times on almost every path holds almost everywhere for the
integrand measure, when every null set is known at time `0`. -/
theorem ae_predMeasure_of_ae_all (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    [SFinite μ] {T : ℝ≥0} {P : ℝ≥0 × Ω → Prop} (h : ∀ᵐ ω ∂μ, ∀ s, P (s, ω)) :
    ∀ᵐ z ∂(predMeasure ℱ μ T), P z := by
  obtain ⟨N, hsub, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hN0 : MeasurableSet[ℱ 0] N := hnull N hN
  have hpred : MeasurableSet[ℱ.predictable] (Set.univ ×ˢ N) :=
    measurableSet_predictable_univ_prod (𝓕 := ℱ) hN0
  rw [ae_iff]
  refine measure_mono_null (t := Set.univ ×ˢ N) ?_ ?_
  · rintro ⟨s, ω⟩ hz
    exact ⟨Set.mem_univ s, hsub fun hall ↦ hz (hall s)⟩
  · rw [predMeasure, trim_measurableSet_eq ℱ.predictable_le_prod hpred, Measure.prod_prod, hN,
      mul_zero]


/-! ### The stopped difference of two free paths -/

namespace LipschitzCoeff

variable [Fintype I] [Fintype J] {T : ℝ≥0} [IsProbabilityMeasure μ]
  (hB : BrownianFiltration μ ℱ B) {τ : Ω → WithTop ℝ≥0}
  (hS : MeasurableSet[ℱ.predictable] (stopSet τ))

/-- The drift rate's difference at two states for two coefficients. -/
def rateDiff (c c' : LipschitzCoeff ℱ I J) (X X' : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    ℝ≥0 × Ω → I → ℝ :=
  fun z ↦ c.drift z (X z) - c'.drift z (X' z)

/-- **The stopped difference process**: the drift integral of the rates' difference cut by
`[0, τ]`, plus the integral against the sources of the amplitudes' difference cut by `[0, τ]`;
`[0, τ]` need only be predictable. -/
def stopDiff (c c' : LipschitzCoeff ℱ I J) (X X' : Lp (I → ℝ) 2 (predMeasure ℱ μ T))
    (r : ℝ≥0) (ω : Ω) : I → ℝ :=
  driftPath ((stopSet τ).indicator (rateDiff c c' X X')) T r ω
    + fun i ↦ itoVecCont B T (fun k ↦ restrictPred (stopSet τ) hS
      (c.ampLp X i k - c'.ampLp X' i k)) r ω

include hB in
/-- **The free paths stopped at `τ` differ by the stopped difference process**, almost surely at
all times. -/
theorem freePath_stopTime_sub (hτ : IsStoppingTime ℱ τ) (c c' : LipschitzCoeff ℱ I J)
    (x₀ : Ω → I → ℝ) (X X' : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, ∀ r, c.freePath B x₀ X (stopTime (τ ω) r) ω - c'.freePath B x₀ X' (stopTime (τ ω) r) ω
      = stopDiff (B := B) (measurableSet_stopSet hτ) c c' X X' r ω := by
  have hS := measurableSet_stopSet hτ
  filter_upwards [ae_integrableOn_section ((c.memLp_drift X).integrable one_le_two),
    ae_integrableOn_section ((c'.memLp_drift X').integrable one_le_two),
    ae_all_iff.mpr fun i ↦ itoVecCont_stopSet hB T (c.ampLp X i) hτ,
    ae_all_iff.mpr fun i ↦ itoVecCont_stopSet hB T (c'.ampLp X' i) hτ,
    ae_all_iff.mpr fun i ↦ itoVecCont_sub hB T (fun k ↦ restrictPred (stopSet τ) hS (c.ampLp X i k))
      (fun k ↦ restrictPred (stopSet τ) hS (c'.ampLp X' i k))] with ω h1 h2 h3 h4 h5 r
  have hsub : Set.Ioc 0 (min r T) ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right (min_le_right r T)
  have hind : ∀ (β : ℝ≥0 × Ω → I → ℝ),
      (fun s ↦ (stopSet τ).indicator β (s, ω)) = {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω}.indicator
        fun s ↦ β (s, ω) := by
    intro β
    funext s
    by_cases hs : (s : WithTop ℝ≥0) ≤ τ ω
    · rw [Set.indicator_of_mem (show (s, ω) ∈ stopSet τ from hs),
        Set.indicator_of_mem (show s ∈ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω} from hs)]
    · rw [Set.indicator_of_notMem (show (s, ω) ∉ stopSet τ from hs),
        Set.indicator_of_notMem (show s ∉ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω} from hs)]
  have hd : driftPath (fun z ↦ c.drift z (X z)) T (stopTime (τ ω) r) ω
      - driftPath (fun z ↦ c'.drift z (X' z)) T (stopTime (τ ω) r) ω
      = driftPath ((stopSet τ).indicator (rateDiff c c' X X')) T r ω := by
    rw [driftPath_stopTime, driftPath_stopTime, driftPath, driftPath, driftPath, hind, hind, hind,
      ← integral_sub (((h1.mono_set hsub).indicator (measurableSet_le_withTop (τ ω))))
        (((h2.mono_set hsub).indicator (measurableSet_le_withTop (τ ω))))]
    congr 1
    funext s
    by_cases hs : s ∈ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω}
    · simp only [Set.indicator_of_mem hs, rateDiff]
    · simp only [Set.indicator_of_notMem hs, sub_zero]
  have hrs : ∀ i, (fun k ↦ restrictPred (stopSet τ) hS (c.ampLp X i k - c'.ampLp X' i k))
      = (fun k ↦ restrictPred (stopSet τ) hS (c.ampLp X i k))
        - fun k ↦ restrictPred (stopSet τ) hS (c'.ampLp X' i k) :=
    fun i ↦ funext fun k ↦ map_sub _ _ _
  funext i
  have e3 := h3 i r
  have e4 := h4 i r
  have e5 := h5 i r
  have hdi := congrFun hd i
  simp only [stoppedProcess] at e3 e4
  simp only [Pi.sub_apply] at hdi
  simp only [freePath, stopDiff, Pi.add_apply, Pi.sub_apply]
  rw [hrs i, ← e5, e3, e4, ← hdi]
  change _ = _ + (itoVecCont B T (c.ampLp X i) (stopTime (τ ω) r) ω
    - itoVecCont B T (c'.ampLp X' i) (stopTime (τ ω) r) ω)
  ring

include hB in
/-- **The size of the stopped difference process**, as for a free path's difference. -/
theorem lintegral_iSup_stopDiff_sq (c c' : LipschitzCoeff ℱ I J)
    (X X' : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (u : ℝ≥0) :
    ∫⁻ ω, (⨆ r ≤ u, ‖stopDiff (B := B) hS c c' X X' r ω‖ₑ) ^ 2 ∂μ
      ≤ 2 * (timeMeasure (Set.Ioc 0 (min u T))
          * ∫⁻ z in cutSet u, ‖(stopSet τ).indicator (rateDiff c c' X X') z‖ₑ ^ 2
            ∂(predMeasure ℱ μ T)
        + 4 * ∑ i, ∑ k, ∫⁻ z in cutSet u, ‖restrictPred (stopSet τ) hS
            (c.ampLp X i k - c'.ampLp X' i k) z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)) := by
  set β := (stopSet τ).indicator (rateDiff c c' X X')
  set f : I → J → Lp ℝ 2 (predMeasure ℱ μ T) := fun i k ↦
    restrictPred (stopSet τ) hS (c.ampLp X i k - c'.ampLp X' i k)
  set D := driftPath β T
  set M : ℝ≥0 → Ω → I → ℝ := fun t ω i ↦ itoVecCont B T (f i) t ω
  have hβ : StronglyMeasurable[ℱ.predictable] β := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((c.stronglyMeasurable_drift (Lp.stronglyMeasurable X).measurable).sub
      (c'.stronglyMeasurable_drift (Lp.stronglyMeasurable X').measurable)).indicator hS
  have hβi : Integrable β (predMeasure ℱ μ T) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (((c.memLp_drift X).sub (c'.memLp_drift X')).integrable one_le_two).indicator hS
  have hDm : ∀ t, Measurable fun ω ↦ ‖D t ω‖ₑ := fun t ↦
    ((stronglyAdapted_driftPath hβ T t).mono (ℱ.le t)).measurable.enorm
  have hDc : ∀ᵐ ω ∂μ, Continuous fun t ↦ D t ω := by
    filter_upwards [ae_integrableOn_section hβi] with ω h
    exact continuous_driftPath T h
  have hpt : ∀ ω, (⨆ r ≤ u, ‖stopDiff (B := B) hS c c' X X' r ω‖ₑ) ^ 2
      ≤ 2 * ((⨆ r ≤ u, ‖D r ω‖ₑ) ^ 2 + (⨆ r ≤ u, ‖M r ω‖ₑ) ^ 2) := by
    intro ω
    refine le_trans (pow_le_pow_left₀ zero_le (iSup₂_le fun r hr ↦ ?_) 2) (add_sq_le_two _ _)
    exact (enorm_add_le _ _).trans (add_le_add
      (le_iSup₂ (f := fun r (_ : r ≤ u) ↦ ‖D r ω‖ₑ) r hr)
      (le_iSup₂ (f := fun r (_ : r ≤ u) ↦ ‖M r ω‖ₑ) r hr))
  have ha : AEMeasurable (fun ω ↦ (⨆ r ≤ u, ‖D r ω‖ₑ) ^ 2) μ :=
    (aemeasurable_iSup_le hDm hDc u).pow_const 2
  calc ∫⁻ ω, (⨆ r ≤ u, ‖stopDiff (B := B) hS c c' X X' r ω‖ₑ) ^ 2 ∂μ
      ≤ ∫⁻ ω, 2 * ((⨆ r ≤ u, ‖D r ω‖ₑ) ^ 2 + (⨆ r ≤ u, ‖M r ω‖ₑ) ^ 2) ∂μ := lintegral_mono hpt
    _ = 2 * (∫⁻ ω, (⨆ r ≤ u, ‖D r ω‖ₑ) ^ 2 ∂μ + ∫⁻ ω, (⨆ r ≤ u, ‖M r ω‖ₑ) ^ 2 ∂μ) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left' ha]
    _ ≤ _ := by
        gcongr
        · exact lintegral_iSup_driftPath_sq hβ.measurable u
        · exact lintegral_iSup_itoVec_sq hB f u

end LipschitzCoeff


/-! ### Agreement up to a stopping time -/

namespace LipschitzCoeff

variable [Fintype I] [Fintype J] {T : ℝ≥0} [IsProbabilityMeasure μ]
  (hB : BrownianFiltration μ ℱ B) {τ : Ω → WithTop ℝ≥0}
  (hS : MeasurableSet[ℱ.predictable] (stopSet τ))

/-- The squared distance of two states cut at `u` and by `[0, τ]`. -/
def stopDist (τ : Ω → WithTop ℝ≥0) (X X' : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (u : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ z in cutSet u, (stopSet τ).indicator (fun z ↦ ‖X z - X' z‖ₑ ^ 2) z ∂(predMeasure ℱ μ T)

omit [IsProbabilityMeasure μ] in
/-- Where the drifts agree on `[0, τ]` at the first state, the rates' difference cut by `[0, τ]` is
at most `L'` times the states' distance. -/
theorem cut_rateDiff_le (c c' : LipschitzCoeff ℱ I J) (X X' : Lp (I → ℝ) 2 (predMeasure ℱ μ T))
    (hagree : ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ stopSet τ → c.drift z (X z) = c'.drift z (X z))
    (u : ℝ≥0) :
    ∫⁻ z in cutSet u, ‖(stopSet τ).indicator (rateDiff c c' X X') z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
      ≤ (c'.L : ℝ≥0∞) ^ 2 * stopDist τ X X' u := by
  rw [stopDist, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  filter_upwards [hagree] with z hz
  by_cases hzS : z ∈ stopSet τ
  · rw [Set.indicator_of_mem hzS, Set.indicator_of_mem hzS, rateDiff, hz hzS, ← mul_pow]
    exact pow_le_pow_left₀ zero_le (c'.enorm_drift_sub_le z (X z) (X' z)) 2
  · simp [Set.indicator_of_notMem hzS]

/-- Where the amplitudes agree on `[0, τ]` at the first state, each coordinate of the amplitudes'
difference cut by `[0, τ]` is at most `L'` times the states' distance. -/
theorem cut_restrict_ampDiff_le (c c' : LipschitzCoeff ℱ I J)
    (X X' : Lp (I → ℝ) 2 (predMeasure ℱ μ T))
    (hagree : ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ stopSet τ → c.amp z (X z) = c'.amp z (X z))
    (u : ℝ≥0) (i : I) (k : J) :
    ∫⁻ z in cutSet u, ‖restrictPred (stopSet τ) hS
        (c.ampLp X i k - c'.ampLp X' i k) z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
      ≤ (c'.L : ℝ≥0∞) ^ 2 * stopDist τ X X' u := by
  rw [stopDist, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  filter_upwards [hagree, coeFn_indicatorCLM (stopSet τ) hS
      (c.ampLp X i k - c'.ampLp X' i k), Lp.coeFn_sub (c.ampLp X i k) (c'.ampLp X' i k),
    c.coeFn_ampLp X i k, c'.coeFn_ampLp X' i k] with z hz h1 h2 h3 h4
  rw [h1]
  by_cases hzS : z ∈ stopSet τ
  · rw [Set.indicator_of_mem hzS, Set.indicator_of_mem hzS, h2, Pi.sub_apply, h3, h4, hz hzS,
      ← mul_pow]
    exact pow_le_pow_left₀ zero_le (c'.enorm_amp_sub_le z (X z) (X' z) i k) 2
  · simp [Set.indicator_of_notMem hzS]

include hB in
/-- **The stopped difference process under agreement on `[0, τ]`**: its mean squared running
maximum up to `u` is at most `2 L'² (|(0, u ∧ T]| + 4 |I| |J|)` times the stopped distance. -/
theorem lintegral_iSup_stopDiff_sq_le (c c' : LipschitzCoeff ℱ I J)
    (X X' : Lp (I → ℝ) 2 (predMeasure ℱ μ T))
    (hagree : ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ stopSet τ →
      c.drift z (X z) = c'.drift z (X z) ∧ c.amp z (X z) = c'.amp z (X z)) (u : ℝ≥0) :
    ∫⁻ ω, (⨆ r ≤ u, ‖stopDiff (B := B) hS c c' X X' r ω‖ₑ) ^ 2 ∂μ
      ≤ 2 * (c'.L : ℝ≥0∞) ^ 2 * (timeMeasure (Set.Ioc 0 (min u T))
          + 4 * (Fintype.card I * Fintype.card J)) * stopDist τ X X' u := by
  have hd := cut_rateDiff_le c c' X X' (by filter_upwards [hagree] with z hz h using (hz h).1) u
  have ha := fun i k ↦ cut_restrict_ampDiff_le hS c c' X X'
    (by filter_upwards [hagree] with z hz h using (hz h).2) u i k
  refine (lintegral_iSup_stopDiff_sq hB hS c c' X X' u).trans ?_
  calc 2 * (timeMeasure (Set.Ioc 0 (min u T))
          * ∫⁻ z in cutSet u, ‖(stopSet τ).indicator (rateDiff c c' X X') z‖ₑ ^ 2
            ∂(predMeasure ℱ μ T)
        + 4 * ∑ i, ∑ k, ∫⁻ z in cutSet u, ‖restrictPred (stopSet τ) hS
            (c.ampLp X i k - c'.ampLp X' i k) z‖ₑ ^ 2 ∂(predMeasure ℱ μ T))
      ≤ 2 * (timeMeasure (Set.Ioc 0 (min u T)) * ((c'.L : ℝ≥0∞) ^ 2 * stopDist τ X X' u)
        + 4 * ∑ _i : I, ∑ _k : J, (c'.L : ℝ≥0∞) ^ 2 * stopDist τ X X' u) := by
        gcongr with i _ k _
        exact ha i k
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- **The Grönwall step**: a function bounded by its value at `T`, finite there, and by `C` times
its integral up to each time, is zero. -/
theorem eq_zero_of_le_integral {F : ℝ≥0 → ℝ≥0∞} {C T : ℝ≥0} (hT : F T < ∞)
    (hle : ∀ t, F t ≤ F T) (h : ∀ t, F t ≤ C * ∫⁻ u in Set.Ioc 0 (min t T), F u ∂timeMeasure) :
    F T = 0 := by
  obtain ⟨n, hn⟩ := exists_pow_div_factorial_lt_one (C * T)
  have hb := iterate_bound (F := fun _ ↦ F) (A := F T) (C := C) (T := T) hle (fun _ t ↦ h t) n T
  simp only [min_self] at hb
  by_contra hne
  have hk : (((C * T) ^ n / n ! : ℝ≥0) : ℝ≥0∞) < 1 := by exact_mod_cast hn
  have hlt : F T * (((C * T) ^ n / n ! : ℝ≥0) : ℝ≥0∞) < F T :=
    calc F T * (((C * T) ^ n / n ! : ℝ≥0) : ℝ≥0∞) < F T * 1 :=
          ENNReal.mul_lt_mul_right hne hT.ne hk
      _ = F T := mul_one _
  exact absurd hb (not_le.mpr hlt)

end LipschitzCoeff


namespace LipschitzCoeff

variable [Fintype I] [Fintype J] {T : ℝ≥0} [IsProbabilityMeasure μ]
  (hB : BrownianFiltration μ ℱ B) {τ : Ω → WithTop ℝ≥0}
  (hS : MeasurableSet[ℱ.predictable] (stopSet τ)) (hτ : IsStoppingTime ℱ τ)

/-- A process solves the reflected equation on `[0,T]` **up to** `τ`: its paths are continuous, it
is adapted, it is in the integrand space, and almost surely at every time up to `τ` it is the
reflection of its free path, the integrands read at its own class. -/
def IsSolutionUntil (c : LipschitzCoeff ℱ I J) (B : J → ℝ≥0 → Ω → ℝ) (reflect : PathReflection I)
    (x₀ : Ω → I → ℝ) (τ : Ω → WithTop ℝ≥0) (Z : ℝ≥0 → Ω → I → ℝ) : Prop :=
  (∀ ω, Continuous fun t ↦ Z t ω) ∧ StronglyAdapted ℱ Z ∧
    ∃ hZ : MemLp (fun z : ℝ≥0 × Ω ↦ Z z.1 z.2) 2 (predMeasure ℱ μ T),
      ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → Z t ω = c.solPath B reflect x₀ (hZ.toLp _) t ω

/-- A solution solves the equation up to any time. -/
theorem IsSolution.isSolutionUntil {c : LipschitzCoeff ℱ I J} {reflect : PathReflection I}
    {x₀ : Ω → I → ℝ} {Z : ℝ≥0 → Ω → I → ℝ} (hZ : c.IsSolution (μ := μ) (T := T) B reflect x₀ Z)
    (τ : Ω → WithTop ℝ≥0) : c.IsSolutionUntil (μ := μ) (T := T) B reflect x₀ τ Z := by
  obtain ⟨hc, ha, hm, heq⟩ := hZ
  exact ⟨hc, ha, hm, by filter_upwards [heq] with ω hω t _ using hω t⟩

/-- A solution up to a time solves the equation up to any earlier time. -/
theorem IsSolutionUntil.mono {c : LipschitzCoeff ℱ I J} {reflect : PathReflection I}
    {x₀ : Ω → I → ℝ} {Z : ℝ≥0 → Ω → I → ℝ} {τ' : Ω → WithTop ℝ≥0}
    (hZ : c.IsSolutionUntil (μ := μ) (T := T) B reflect x₀ τ Z) (hle : ∀ ω, τ' ω ≤ τ ω) :
    c.IsSolutionUntil (μ := μ) (T := T) B reflect x₀ τ' Z := by
  obtain ⟨hc, ha, hm, heq⟩ := hZ
  exact ⟨hc, ha, hm, by filter_upwards [heq] with ω hω t ht using hω t (ht.trans (hle ω))⟩

include hB in
/-- The stopped difference process is measurable at each time and continuous almost surely. -/
theorem stopDiff_regular (c c' : LipschitzCoeff ℱ I J) (X X' : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) :
    (∀ r, Measurable fun ω ↦ ‖stopDiff (B := B) hS c c' X X' r ω‖ₑ) ∧
      ∀ᵐ ω ∂μ, Continuous fun r ↦ stopDiff (B := B) hS c c' X X' r ω := by
  set β := (stopSet τ).indicator (rateDiff c c' X X')
  set f : I → J → Lp ℝ 2 (predMeasure ℱ μ T) := fun i k ↦
    restrictPred (stopSet τ) hS (c.ampLp X i k - c'.ampLp X' i k)
  have hβ : StronglyMeasurable[ℱ.predictable] β := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((c.stronglyMeasurable_drift (Lp.stronglyMeasurable X).measurable).sub
      (c'.stronglyMeasurable_drift (Lp.stronglyMeasurable X').measurable)).indicator hS
  have hβi : Integrable β (predMeasure ℱ μ T) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (((c.memLp_drift X).sub (c'.memLp_drift X')).integrable one_le_two).indicator hS
  refine ⟨fun r ↦ ?_, ?_⟩
  · have h1 := ((stronglyAdapted_driftPath hβ T r).mono (ℱ.le r))
    have h2 := ((stronglyAdapted_itoVec hB f r).mono (ℱ.le r))
    exact (h1.add h2).measurable.enorm
  · filter_upwards [ae_integrableOn_section hβi, continuous_itoVec hB f] with ω h1 h2
    exact (continuous_driftPath T h1).add h2

include hB in
/-- **Agreement up to a time whose interval is predictable.** Let `Z` solve the reflected equation
with coefficients `c` and `Z'` with coefficients `c'`, from one start, on `[0,T]` up to `τ`, where
`[0, τ]` is predictable (`τ` need not be a stopping time). Suppose that, almost surely at every time
up to `τ`, the free paths at any two states differ by the stopped difference process (`hdec`), and
that along `Z`, at almost every point of `[0, τ]` for the integrand measure, the two drifts and the
two amplitudes agree. Then almost surely `Z` and `Z'` agree at every time up to `τ`: the stopped
squared distance obeys `φ(t) ≤ rate ∫_{(0,t]} φ`, and the Grönwall iteration makes it zero. -/
theorem eq_of_agree_cut (reflect : PathReflection I) (c c' : LipschitzCoeff ℱ I J)
    {x₀ : Ω → I → ℝ} {Z Z' : ℝ≥0 → Ω → I → ℝ}
    (hZ : c.IsSolutionUntil (μ := μ) (T := T) B reflect x₀ τ Z)
    (hZ' : c'.IsSolutionUntil (μ := μ) (T := T) B reflect x₀ τ Z')
    (hdec : ∀ X X' : Lp (I → ℝ) 2 (predMeasure ℱ μ T), ∀ᵐ ω ∂μ, ∀ r : ℝ≥0,
      (r : WithTop ℝ≥0) ≤ τ ω →
        c.freePath B x₀ X r ω - c'.freePath B x₀ X' r ω = stopDiff (B := B) hS c c' X X' r ω)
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
        ≤ (reflect.lip : ℝ≥0∞) ^ 2 * (⨆ r ≤ u, ‖stopDiff (B := B) hS c c' X X' r ω‖ₑ) ^ 2 := by
      filter_upwards [heq, heq', h3, c.continuous_freePath hB x₀ X,
        c'.continuous_freePath hB x₀ X'] with ω h1 h2 h3 h4 h5
      by_cases hu : (u, ω) ∈ stopSet τ
      · rw [Set.indicator_of_mem hu, h1 u hu, h2 u hu]
        have hsup : (⨆ r ≤ u, ‖c.freePath B x₀ X r ω - c'.freePath B x₀ X' r ω‖ₑ)
            = ⨆ r ≤ u, ‖stopDiff (B := B) hS c c' X X' r ω‖ₑ := by
          refine iSup_congr fun r ↦ iSup_congr fun hr ↦ ?_
          rw [h3 r ((WithTop.coe_le_coe.mpr hr).trans hu)]
        calc ‖c.solPath B reflect x₀ X u ω - c'.solPath B reflect x₀ X' u ω‖ₑ ^ 2
            ≤ (reflect.lip * ⨆ r ≤ u, ‖c.freePath B x₀ X r ω - c'.freePath B x₀ X' r ω‖ₑ) ^ 2 :=
              pow_le_pow_left₀ zero_le (enorm_reflectPath_sub_le reflect T h4 h5 u) 2
          _ = _ := by rw [hsup]; ring
      · rw [Set.indicator_of_notMem hu]; exact zero_le
    have htm : timeMeasure (Set.Ioc 0 (min u T)) ≤ T := by
      rw [timeMeasure_Ioc_zero]; exact_mod_cast min_le_right u T
    calc ∫⁻ ω, (stopSet τ).indicator (fun z ↦ ‖Z z.1 z.2 - Z' z.1 z.2‖ₑ ^ 2) (u, ω) ∂μ
        ≤ ∫⁻ ω, (reflect.lip : ℝ≥0∞) ^ 2
            * (⨆ r ≤ u, ‖stopDiff (B := B) hS c c' X X' r ω‖ₑ) ^ 2 ∂μ :=
          lintegral_mono_ae hpt
      _ = (reflect.lip : ℝ≥0∞) ^ 2
            * ∫⁻ ω, (⨆ r ≤ u, ‖stopDiff (B := B) hS c c' X X' r ω‖ₑ) ^ 2 ∂μ :=
          lintegral_const_mul' _ _ (by simp)
      _ ≤ (reflect.lip : ℝ≥0∞) ^ 2 * (2 * (c'.L : ℝ≥0∞) ^ 2 * (timeMeasure (Set.Ioc 0 (min u T))
          + 4 * (Fintype.card I * Fintype.card J)) * stopDist τ X X' u) := by
          gcongr
          exact hD u
      _ ≤ (reflect.lip : ℝ≥0∞) ^ 2 * (2 * (c'.L : ℝ≥0∞) ^ 2
          * (T + 4 * (Fintype.card I * Fintype.card J)) * stopDist τ X X' u) := by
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
  have h0 : stopDist τ X X' T = 0 := eq_zero_of_le_integral hfin hle hrec
  -- so the stopped difference process vanishes up to `T`
  have hDT := hD T
  rw [h0, mul_zero, nonpos_iff_eq_zero] at hDT
  obtain ⟨hDm, hDc⟩ := stopDiff_regular hB hS c c' X X'
  have hsup0 := (lintegral_eq_zero_iff' ((aemeasurable_iSup_le hDm hDc T).pow_const 2)).mp hDT
  filter_upwards [heq, heq', h3, c.continuous_freePath hB x₀ X, c'.continuous_freePath hB x₀ X',
    hsup0] with ω h1 h2 h3 h4 h5 h6 t ht
  have h6' : ∀ r ≤ T, stopDiff (B := B) hS c c' X X' r ω = 0 := by
    intro r hr
    have hs : (⨆ r ≤ T, ‖stopDiff (B := B) hS c c' X X' r ω‖ₑ) = 0 := by
      simpa using h6
    exact enorm_eq_zero.mp (le_antisymm ((le_iSup₂ (f := fun r (_ : r ≤ T) ↦
      ‖stopDiff (B := B) hS c c' X X' r ω‖ₑ) r hr).trans hs.le) zero_le)
  rw [h1 t ht, h2 t ht]
  simp only [solPath]
  rw [← reflectPath_min, ← reflectPath_min reflect T (fun s ↦ c'.freePath B x₀ X' s ω)]
  have hbound := enorm_reflectPath_sub_le reflect T h4 h5 (min t T)
  have hzero : (⨆ r ≤ min t T, ‖c.freePath B x₀ X r ω - c'.freePath B x₀ X' r ω‖ₑ) = 0 := by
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
    (reflect : PathReflection I) (c c' : LipschitzCoeff ℱ I J) {x₀ : Ω → I → ℝ}
    {Z Z' : ℝ≥0 → Ω → I → ℝ} (hZ : c.IsSolutionUntil (μ := μ) (T := T) B reflect x₀ τ Z)
    (hZ' : c'.IsSolutionUntil (μ := μ) (T := T) B reflect x₀ τ Z')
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
    (reflect : PathReflection I) (c c' : LipschitzCoeff ℱ I J) {x₀ : Ω → I → ℝ}
    {Z Z' : ℝ≥0 → Ω → I → ℝ} (hZ : c.IsSolution (μ := μ) (T := T) B reflect x₀ Z)
    (hZ' : c'.IsSolution (μ := μ) (T := T) B reflect x₀ Z')
    (hagree : ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, 0 < s → (s : WithTop ℝ≥0) ≤ τ ω →
      c.drift (s, ω) (Z s ω) = c'.drift (s, ω) (Z s ω) ∧
        c.amp (s, ω) (Z s ω) = c'.amp (s, ω) (Z s ω)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → Z t ω = Z' t ω :=
  eq_of_agree_until_of_until hB hτ hnull reflect c c' (IsSolution.isSolutionUntil hZ τ)
    (IsSolution.isSolutionUntil hZ' τ) hagree

end LipschitzCoeff


/-! ### Restarts at a stopping time -/

namespace LipschitzCoeff

variable [Fintype I] [Fintype J] {τ : Ω → WithTop ℝ≥0}

open Classical in
/-- **Coefficients switched at a stopping time**: `c₀` on `[0, τ]` and `c₁` after `τ`. The
coefficients after `τ` may read what is known at `τ`, so long as they are predictable. -/
def switchAt (c₀ c₁ : LipschitzCoeff ℱ I J) (hτ : IsStoppingTime ℱ τ) : LipschitzCoeff ℱ I J where
  drift z x := if z ∈ stopSet τ then c₀.drift z x else c₁.drift z x
  amp z x := if z ∈ stopSet τ then c₀.amp z x else c₁.amp z x
  drift_meas x := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (c₀.drift_meas x).piecewise (measurableSet_stopSet hτ) (c₁.drift_meas x)
  amp_meas x := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (c₀.amp_meas x).piecewise (measurableSet_stopSet hτ) (c₁.amp_meas x)
  L := max c₀.L c₁.L
  drift_lip z := by
    by_cases h : z ∈ stopSet τ
    · simpa [h] using (c₀.drift_lip z).weaken (le_max_left _ _)
    · simpa [h] using (c₁.drift_lip z).weaken (le_max_right _ _)
  amp_lip z := by
    by_cases h : z ∈ stopSet τ
    · simpa [h] using (c₀.amp_lip z).weaken (le_max_left _ _)
    · simpa [h] using (c₁.amp_lip z).weaken (le_max_right _ _)
  K := max c₀.K c₁.K
  drift_zero z := by
    by_cases h : z ∈ stopSet τ
    · simpa [h] using (c₀.drift_zero z).trans (le_max_left _ _)
    · simpa [h] using (c₁.drift_zero z).trans (le_max_right _ _)
  amp_zero z := by
    by_cases h : z ∈ stopSet τ
    · simpa [h] using (c₀.amp_zero z).trans (le_max_left _ _)
    · simpa [h] using (c₁.amp_zero z).trans (le_max_right _ _)

variable {T : ℝ≥0} [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)

include hB in
/-- **The solution continued from a stopping time.** With coefficients `c₀` up to a stopping time
`τ` and `c₁` after it, every null set known at time `0` and a start known at time `0` and in `L²`,
the reflected equation has a solution `Z` on `[0,T]`, unique almost surely at all times; and `Z`
agrees, almost surely at all times up to `τ`, with any solution for `c₀` alone. So the solution is
the one for `c₀` until `τ`, continued from `τ` with the coefficients `c₁`; switching again at a
later stopping time is the same statement with `switchAt c₀ c₁ hτ` in place of `c₀`. -/
theorem exists_unique_solution_switchAt (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (reflect : PathReflection I) {x₀ : Ω → I → ℝ} (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hx₀2 : MemLp x₀ 2 μ) (c₀ c₁ : LipschitzCoeff ℱ I J) (hτ : IsStoppingTime ℱ τ) :
    ∃ Z : ℝ≥0 → Ω → I → ℝ, (c₀.switchAt c₁ hτ).IsSolution (μ := μ) (T := T) B reflect x₀ Z ∧
      (∀ Z', (c₀.switchAt c₁ hτ).IsSolution (μ := μ) (T := T) B reflect x₀ Z' →
        ∀ᵐ ω ∂μ, ∀ t, Z' t ω = Z t ω) ∧
      ∀ Z₀, c₀.IsSolution (μ := μ) (T := T) B reflect x₀ Z₀ →
        ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → Z t ω = Z₀ t ω := by
  obtain ⟨Z, hZ, huniq⟩ := (c₀.switchAt c₁ hτ).exists_unique_solution (T := T) hB reflect hnull
    hx₀ hx₀2
  refine ⟨Z, hZ, huniq, fun Z₀ hZ₀ ↦ ?_⟩
  refine eq_of_agree_until hB hτ hnull reflect _ c₀ hZ hZ₀
    (Eventually.of_forall fun ω s _ hs ↦ ?_)
  have hm : (s, ω) ∈ stopSet τ := hs
  simp [switchAt, hm]

end LipschitzCoeff

end ItoFiltration
end
end MindFormal
