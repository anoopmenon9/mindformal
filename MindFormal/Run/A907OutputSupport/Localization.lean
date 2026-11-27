import MindFormal.Run.A907OutputSupport.ExitCause
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-! Localization facts for the stopped controls: the input stop is monotone in
its level and is followed at once by positive time above that level; the state
exit is reached at its time; two levels of the control agree as integrands
before the smaller stop; the action guards are the readout of the path. -/

namespace MindFormal.A907OutputSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Filter ItoFiltration
open A897NativeProbability A617Settling
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal BigOperators Matrix

section Occupation
variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] {ℱ : Filtration ℝ≥0 mΩ}

theorem excessIndicator_nonneg (u : ℝ≥0 → Ω → I → ℝ) (U : ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    0 ≤ excessIndicator u U t ω := by
  unfold excessIndicator
  split_ifs <;> norm_num

theorem excessIndicator_integrableOn {u : ℝ≥0 → Ω → I → ℝ} (hu : Progressive ℱ u)
    (U : ℝ≥0) (ω : Ω) (a b : ℝ≥0) :
    IntegrableOn (fun s ↦ excessIndicator u U s ω) (Ioc a b) timeMeasure :=
  Measure.integrableOn_of_bounded (M := 1) (by
      rw [MathFin.ItoIntegralL2.timeMeasure_Ioc]
      exact ENNReal.ofReal_ne_top)
    (measurable_excessIndicator_path hu U ω).aestronglyMeasurable
    (.of_forall fun s ↦ norm_excessIndicator_le u U s ω)

theorem excessOccupation_mono {u : ℝ≥0 → Ω → I → ℝ} (hu : Progressive ℱ u) (U : ℝ≥0)
    (ω : Ω) : Monotone fun t ↦ excessOccupation u U t ω := by
  intro s t hst
  unfold excessOccupation runInt
  exact setIntegral_mono_set (excessIndicator_integrableOn hu U ω 0 t)
    (.of_forall fun x ↦ excessIndicator_nonneg u U x ω)
    (Ioc_subset_Ioc_right hst).eventuallyLE

theorem excessOccupation_nonneg (u : ℝ≥0 → Ω → I → ℝ) (U t : ℝ≥0) (ω : Ω) :
    0 ≤ excessOccupation u U t ω :=
  setIntegral_nonneg measurableSet_Ioc fun s _ ↦ excessIndicator_nonneg u U s ω

theorem exitTime_ge_of_zero {u : ℝ≥0 → Ω → I → ℝ} (hu : Progressive ℱ u) (U : ℝ≥0)
    (ω : Ω) {t : ℝ≥0} (h0 : excessOccupation u U t ω = 0) (R : ℝ≥0) (hR : 0 < R) :
    (t : WithTop ℝ≥0) ≤ exitTime (occupationController u U) R ω := by
  by_contra hlt
  push Not at hlt
  obtain ⟨e, he⟩ : ∃ e : ℝ≥0, exitTime (occupationController u U) R ω = e := by
    cases h : exitTime (occupationController u U) R ω with
    | top => rw [h] at hlt; exact absurd hlt (not_lt.mpr le_top)
    | coe e => exact ⟨e, rfl⟩
  rw [he] at hlt
  have hc : Continuous fun s ↦ occupationController u U s ω :=
    continuous_pi fun _ ↦ continuous_excessOccupation hu U ω
  obtain ⟨s, hse, hs⟩ := (exitTime_le_iff hc e).mp (le_of_eq he)
  have hst : s ≤ t := hse.trans (WithTop.coe_lt_coe.mp hlt).le
  have hn : ‖occupationController u U s ω‖ = excessOccupation u U s ω := by
    rw [show occupationController u U s ω = fun _ ↦ excessOccupation u U s ω from rfl,
      pi_norm_const, Real.norm_of_nonneg (excessOccupation_nonneg u U s ω)]
  have hm := excessOccupation_mono hu U ω hst
  rw [hn] at hs
  have : (R : ℝ) ≤ 0 := hs.trans (hm.trans h0.le)
  exact absurd hR (not_lt.mpr (by exact_mod_cast this))

/-- Right after the input stop, the input spends positive time above the level. -/
theorem excess_after_stop {u : ℝ≥0 → Ω → I → ℝ} (hu : Progressive ℱ u) (U : ℝ≥0) (ω : Ω)
    {σ : ℝ≥0} (hσ : occupationStop u U ω = σ) {t : ℝ≥0} (hst : σ < t) :
    0 < timeMeasure {s | s ∈ Ioc σ t ∧ (U : ℝ) < ‖u s ω‖} := by
  have hpos : 0 < excessOccupation u U t ω := by
    rcases (excessOccupation_nonneg u U t ω).lt_or_eq with h | h
    · exact h
    · have hge : (t : WithTop ℝ≥0) ≤ occupationStop u U ω :=
        le_iInf fun k ↦ exitTime_ge_of_zero hu U ω h.symm _ (by positivity)
      rw [hσ] at hge
      exact absurd (WithTop.coe_le_coe.mp hge) (not_le.mpr hst)
  have hzero : excessOccupation u U σ ω = 0 :=
    excessOccupation_zero_of_le_stop hu U ω (le_of_eq hσ.symm)
  have hsplit : excessOccupation u U t ω - excessOccupation u U σ ω =
      ∫ s in Ioc σ t, excessIndicator u U s ω ∂timeMeasure :=
    integral_Ioc_sub (excessIndicator_integrableOn hu U ω 0 t) hst.le le_rfl
  rw [hzero, sub_zero] at hsplit
  have hS : MeasurableSet {s : ℝ≥0 | (U : ℝ) < ‖u s ω‖} :=
    measurableSet_lt measurable_const (measurable_progressive_path hu ω).norm
  have heq : (fun s ↦ excessIndicator u U s ω) =
      {s : ℝ≥0 | (U : ℝ) < ‖u s ω‖}.indicator (fun _ ↦ (1 : ℝ)) := by
    funext s
    simp only [excessIndicator, Set.indicator, mem_ofPred_eq]
  rw [heq, integral_indicator hS, Measure.restrict_restrict hS, setIntegral_const,
    smul_eq_mul, mul_one] at hsplit
  rw [hsplit] at hpos
  have hne := (ENNReal.toReal_pos_iff.mp hpos).1
  convert hne using 2
  ext s
  simp only [mem_ofPred_eq, mem_inter_iff, and_comm]

/-- A pathwise smaller continuous process exits no earlier. -/
theorem exitTime_mono {Z Z' : ℝ≥0 → Ω → I → ℝ} {R : ℝ≥0} {ω : Ω}
    (hc : Continuous fun t ↦ Z t ω) (hc' : Continuous fun t ↦ Z' t ω)
    (hle : ∀ s, ‖Z' s ω‖ ≤ ‖Z s ω‖) : exitTime Z R ω ≤ exitTime Z' R ω := by
  cases h : exitTime Z' R ω with
  | top => exact le_top
  | coe e =>
    obtain ⟨s, hse, hs⟩ := (exitTime_le_iff hc' e).mp (le_of_eq h)
    exact (exitTime_le_iff hc e).mpr ⟨s, hse, hs.trans (hle s)⟩

/-- The input stop is monotone in its level. -/
theorem occupationStop_mono {u : ℝ≥0 → Ω → I → ℝ} (hu : Progressive ℱ u) (ω : Ω)
    {U U' : ℝ≥0} (hUU : U ≤ U') : occupationStop u U ω ≤ occupationStop u U' ω := by
  apply le_iInf
  intro k
  refine (iInf_le _ k).trans (exitTime_mono
    (continuous_pi fun _ ↦ continuous_excessOccupation hu U ω)
    (continuous_pi fun _ ↦ continuous_excessOccupation hu U' ω) fun s ↦ ?_)
  rw [show occupationController u U' s ω = fun _ ↦ excessOccupation u U' s ω from rfl,
    show occupationController u U s ω = fun _ ↦ excessOccupation u U s ω from rfl,
    pi_norm_const, pi_norm_const, Real.norm_of_nonneg (excessOccupation_nonneg u U' s ω),
    Real.norm_of_nonneg (excessOccupation_nonneg u U s ω)]
  unfold excessOccupation runInt
  refine setIntegral_mono (excessIndicator_integrableOn hu U' ω 0 s)
    (excessIndicator_integrableOn hu U ω 0 s) fun x ↦ ?_
  unfold excessIndicator
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_le_of_lt (by exact_mod_cast hUU) h1) h2
  · norm_num
  · exact le_rfl

/-- At a finite exit time the process has reached the level. -/
theorem norm_at_exitTime {Z : ℝ≥0 → Ω → I → ℝ} {R : ℝ≥0} {ω : Ω}
    (hc : Continuous fun t ↦ Z t ω) {e : ℝ≥0} (he : exitTime Z R ω = e) :
    (R : ℝ) ≤ ‖Z e ω‖ := by
  obtain ⟨s, hse, hs⟩ := (exitTime_le_iff hc e).mp (le_of_eq he)
  rcases hse.lt_or_eq with hlt | heq
  · have := (exitTime_le_iff hc s).mpr ⟨s, le_rfl, hs⟩
    rw [he] at this
    exact absurd (WithTop.coe_le_coe.mp this) (not_le.mpr hlt)
  · rw [← heq]
    exact hs

end Occupation

section Agree
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)
  {Jv : Finset J}

/-- Within the smaller box, the controls of two levels and two nested stops agree. -/
theorem stoppedControl_agree (σvJ : Matrix (ValueIndex (Fin (N a)) (n a) (V a)) Jv ℝ)
    {R R' : ℝ≥0} (hRR : R ≤ R') (hR : 1 ≤ R)
    (vel : ℝ≥0 → Ω → ValueIndex (Fin (N a)) (n a) (V a) → ℝ) {σ σ' : Ω → WithTop ℝ≥0}
    (hσσ : ∀ ω, σ ω ≤ σ' ω) {t : ℝ≥0} {ω : Ω} (ht : (t : WithTop ℝ≥0) ≤ σ ω)
    (hv : ‖vel t ω‖ ≤ R) (hu : ‖E.observed.input t ω a‖ ≤ R)
    (hs : ‖zeroLinks (E.observed.path a t ω)‖ ≤ R) :
    stoppedControl E a σvJ R' vel σ' t ω = stoppedControl E a σvJ R vel σ t ω := by
  have hq : ‖E.observed.rawMode t ω a‖ ≤ R :=
    (binary_mode_norm (E.observed.rawMode_binary t ω a)).trans (by exact_mod_cast hR)
  have hR' : (R : ℝ) ≤ R' := by exact_mod_cast hRR
  unfold stoppedControl linkFreeControl boundedValueControl
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (ht.trans (hσσ ω)) h,
    ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  rw [clampBox_of_mem (mem_closedBall_zero_iff.mpr hv),
    clampBox_of_mem (mem_closedBall_zero_iff.mpr hu),
    clampBox_of_mem (mem_closedBall_zero_iff.mpr hq),
    clampBox_of_mem (mem_closedBall_zero_iff.mpr hs),
    clampBox_of_mem (mem_closedBall_zero_iff.mpr (hv.trans hR')),
    clampBox_of_mem (mem_closedBall_zero_iff.mpr (hu.trans hR')),
    clampBox_of_mem (mem_closedBall_zero_iff.mpr (hq.trans hR')),
    clampBox_of_mem (mem_closedBall_zero_iff.mpr (hs.trans hR'))]

/-- Integrands that agree pathwise for almost every time up to a stop agree
as predictable classes on the stop's stochastic interval. -/
theorem progressiveLp_agree {𝒢 : Filtration ℝ≥0 mΩ} {μ' : Measure Ω} [IsProbabilityMeasure μ']
    {u u' : ℝ≥0 → Ω → Jv → ℝ} (hu : Progressive 𝒢 u) (hu' : Progressive 𝒢 u')
    {U U' : ℝ≥0} (hU : ∀ t ω, ‖u t ω‖ ≤ U) (hU' : ∀ t ω, ‖u' t ω‖ ≤ U') (H : ℝ≥0)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝒢 σ)
    (hagree : ∀ᵐ ω ∂μ', ∀ᵐ t ∂timeMeasure, ((t : ℝ≥0) : WithTop ℝ≥0) ≤ σ ω → u' t ω = u t ω)
    (j : Jv) :
    restrictPred (stopSet σ) (measurableSet_stopSet hσ)
      (progressiveLp (μ := μ') hu' U' hU' H j - progressiveLp (μ := μ') hu U hU H j) = 0 := by
  have hm := measurable_progressive_path hu
  have hm' := measurable_progressive_path hu'
  have hv := (progressiveCoordinate_memLp (μ := μ') hu U hU H j).coeFn_toLp
  have hv' := (progressiveCoordinate_memLp (μ := μ') hu' U' hU' H j).coeFn_toLp
  have hpm := stronglyMeasurable_boundedPredVersion hu U hU hm
  have hpm' := stronglyMeasurable_boundedPredVersion hu' U' hU' hm'
  have hset : MeasurableSet[𝒢.predictable] {p : ℝ≥0 × Ω | p ∈ stopSet σ →
      boundedPredVersion U' u' p j = boundedPredVersion U u p j} := by
    have he : MeasurableSet[𝒢.predictable] {p : ℝ≥0 × Ω |
        boundedPredVersion U' u' p j = boundedPredVersion U u p j} := by
      let : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
      exact measurableSet_eq_fun ((measurable_pi_apply j).comp hpm'.measurable)
        ((measurable_pi_apply j).comp hpm.measurable)
    have : {p : ℝ≥0 × Ω | p ∈ stopSet σ →
        boundedPredVersion U' u' p j = boundedPredVersion U u p j} =
        (stopSet σ)ᶜ ∪ {p | boundedPredVersion U' u' p j = boundedPredVersion U u p j} := by
      ext p
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
      tauto
    rw [this]
    exact (measurableSet_stopSet hσ).compl.union he
  have hpred := ae_predMeasure_of_ae_ae (T := H) hset (by
    filter_upwards [hagree] with ω hω
    filter_upwards [hω, ae_boundedPredVersion_eq hU hm ω,
      ae_boundedPredVersion_eq hU' hm' ω] with t h1 h2 h3 hmem
    rw [h3, h2, h1 hmem])
  apply Lp.ext
  filter_upwards [coeFn_indicatorCLM (stopSet σ) (measurableSet_stopSet hσ)
      (progressiveLp (μ := μ') hu' U' hU' H j - progressiveLp (μ := μ') hu U hU H j),
    Lp.coeFn_sub (progressiveLp (μ := μ') hu' U' hU' H j) (progressiveLp (μ := μ') hu U hU H j),
    hv, hv', hpred, Lp.coeFn_zero ℝ 2 (predMeasure 𝒢 μ' H)] with p h1 h2 h3 h4 h5 h6
  rw [h1, h6]
  by_cases hp : p ∈ stopSet σ
  · rw [indicator_of_mem hp, h2, Pi.sub_apply]
    change progressiveLp hu' U' hU' H j p - progressiveLp hu U hU H j p = 0
    rw [progressiveLp, progressiveLp, h3, h4, h5 hp, sub_self]
  · rw [indicator_of_notMem hp]
    rfl

end Agree

section Cause
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {Z : Type*} [MeasurableSpace Z]

/-- The cause at a finite stopping time is known at that time on any larger
filtration whose time-zero information contains the world's randomness. -/
theorem cause_measurable [ℱ.IsRightContinuous] (r : ObservedContinuation μ ℱ A N n V Λ J)
    {𝒢 : Filtration ℝ≥0 mΩ} (hℱ𝒢 : ℱ ≤ 𝒢) {ζ : Ω → Z} (hζ : Measurable[𝒢 0] ζ)
    {Φ : ℝ≥0 → ((b : A) → FiniteActionHistory (Fin (N b))) → Z → GroupInput A N}
    (hΦ : Measurable fun p : ℝ≥0 × (ActionHistories A N × Z) ↦
      Φ p.1 (fun b ↦ actionPast p.1 (p.2.1 b).val) p.2.2) (a : A) (K H' : ℝ≥0)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hτ𝒢 : IsStoppingTime 𝒢 (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    MeasurableSet[hτ𝒢.measurableSpace]
      {ω | 0 < fixedExcess Φ a K H' (fun b' ↦ r.records (τ ω) ω b' false) (ζ ω)} := by
  set hist : Ω → ActionHistories A N := fun ω b' ↦ r.records (τ ω) ω b' false with hhist
  have hh : Measurable[hτ.measurableSpace] hist := by
    have hm := A699Shared.cut_records_measurable r hτ
    have he : Measurable (fun h : GroupClockHistories A N ↦ (fun b' ↦ h b' false :
        ActionHistories A N)) :=
      Measurable.of_eval fun b' ↦ (measurable_pi_apply false).comp (measurable_pi_apply b')
    exact he.comp hm
  have hmono : hτ.measurableSpace ≤ hτ𝒢.measurableSpace := by
    intro S hS
    exact ⟨iSup_mono hℱ𝒢 S hS.1, fun i ↦ hℱ𝒢 i _ (hS.2 i)⟩
  have h0le : (𝒢 0 : MeasurableSpace Ω) ≤ hτ𝒢.measurableSpace :=
    hτ𝒢.le_measurableSpace_of_const_le (i := (0 : ℝ≥0)) (fun ω ↦ WithTop.coe_le_coe.mpr bot_le)
  have hζm : Measurable[hτ𝒢.measurableSpace] ζ := hζ.mono h0le le_rfl
  have hh' : Measurable[hτ𝒢.measurableSpace] hist := hh.mono hmono le_rfl
  have hq : Measurable[hτ𝒢.measurableSpace] (fun ω ↦ (hist ω, ζ ω)) := hh'.prodMk hζm
  have hS : MeasurableSet {x : ActionHistories A N × Z | 0 < fixedExcess Φ a K H' x.1 x.2} :=
    measurableSet_lt measurable_const (fixedExcess_measurable hΦ a K H')
  exact hq hS

end Cause

end
end MindFormal.A907OutputSupport
