import MindFormal.Tools.A783TwiceDynkin.Dynkin
set_option linter.style.header false

/-! The window identity `∫_A F(X_τ) − ∫_A F(X_c) = ∫_A ∫_{(c,τ]} (𝓛F)(X_r) dr`, for every event
`A` known at the cut: Itô's formula for the process stopped at `τ` minus Itô's formula for it
stopped at `c`. -/

namespace MindFormal.A783TwiceDynkin
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set GroupsWorld ItoFiltration StieltjesParts
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal Topology

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Finite I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {T : ℝ≥0}

omit [Finite I] [Countable J] [IsProbabilityMeasure μ] in
theorem restrictRow_coeFn (S : Set (ℝ≥0 × Ω)) (hS : MeasurableSet[ℱ.predictable] S)
    (f : OriginalRow ℱ μ T J) (j : J) :
    ⇑(restrictRow T S hS f j) =ᵐ[predMeasure ℱ μ T] S.indicator (f j) := by
  change ⇑(((Lp.memLp (f j)).indicator hS).toLp _) =ᵐ[predMeasure ℱ μ T] _
  exact MemLp.coeFn_toLp _

omit mΩ [Finite I] [Countable J] [IsProbabilityMeasure μ] in
theorem mem_stopSet_iff (τ : Ω → ℝ≥0) (z : ℝ≥0 × Ω) :
    z ∈ stopSet (fun ω ↦ (τ ω : WithTop ℝ≥0)) ↔ z.1 ≤ τ z.2 := by
  simp only [stopSet, mem_ofPred_eq, WithTop.coe_le_coe]

/-- The covariance density of two rows restricted to a stopping interval, in iterated form. -/
theorem restricted_cov (τ : Ω → ℝ≥0) (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (f g : OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)),
      rowCovDensity (restrictRow T _ (measurableSet_stopSet hτ) f)
        (restrictRow T _ (measurableSet_stopSet hτ) g) (s, ω) =
        (if s ≤ τ ω then rowCovDensity f g (s, ω) else 0) := by
  set S := stopSet (fun ω ↦ (τ ω : WithTop ℝ≥0))
  have hS := measurableSet_stopSet hτ
  have hz : ∀ᵐ z ∂(predMeasure ℱ μ T), rowCovDensity (restrictRow T S hS f)
      (restrictRow T S hS g) z = S.indicator (fun _ ↦ (1 : ℝ)) z * rowCovDensity f g z := by
    filter_upwards [ae_all_iff.mpr fun j ↦ restrictRow_coeFn S hS f j,
      ae_all_iff.mpr fun j ↦ restrictRow_coeFn S hS g j] with z hf hg
    simp only [rowCovDensity, hf, hg]
    by_cases hzS : z ∈ S
    · simp only [indicator_of_mem hzS, one_mul]
    · simp only [indicator_of_notMem hzS, zero_mul, tsum_zero]
  have hP : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | rowCovDensity (restrictRow T S hS f)
      (restrictRow T S hS g) z = S.indicator (fun _ ↦ (1 : ℝ)) z * rowCovDensity f g z} := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact measurableSet_eq_fun (rowCovDensity_measurable _ _)
      ((measurable_const.indicator hS).mul (rowCovDensity_measurable f g))
  filter_upwards [ae_ae_of_ae_predMeasure hP hz] with ω hω
  filter_upwards [hω] with s hs
  rw [hs]
  by_cases h : s ≤ τ ω
  · rw [indicator_of_mem ((mem_stopSet_iff τ (s, ω)).mpr h), one_mul]
    simp only [h, ite_true]
  · rw [indicator_of_notMem (fun hm ↦ h ((mem_stopSet_iff τ (s, ω)).mp hm)), zero_mul]
    simp only [h, ite_false]

omit mΩ [Finite I] [Countable J] [IsProbabilityMeasure μ] in
/-- The covariance part of the window identity, path by path. -/
theorem cov_cut_path {c τ : ℝ≥0} (hc : c ≤ τ) (hτ : τ ≤ T) {g R ρτ ρc a' : ℝ≥0 → ℝ} {C : ℝ}
    (hgc : Continuous g) (hg : ∀ s, |g s| ≤ C) (hR : IntegrableOn R (Ioc 0 T) timeMeasure)
    (hτR : ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)), ρτ s = if s ≤ τ then R s else 0)
    (hcR : ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)), ρc s = if s ≤ c then R s else 0)
    (hcov : ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)), c < s → s ≤ τ → R s = a' s) :
    (∫ s in Ioc 0 T, g (min s τ) * ρτ s ∂timeMeasure) -
        ∫ s in Ioc 0 T, g (min s c) * ρc s ∂timeMeasure =
      ∫ s in Ioc c τ, g s * a' s ∂timeMeasure := by
  have hsub : Ioc c τ ⊆ Ioc 0 T := Ioc_subset_Ioc bot_le hτ
  have hgR : IntegrableOn (fun s ↦ g s * R s) (Ioc 0 T) timeMeasure :=
    hR.bdd_mul hgc.measurable.aestronglyMeasurable
      (Eventually.of_forall fun s ↦ (Real.norm_eq_abs _).trans_le (hg s))
  have hint : ∀ t : ℝ≥0, IntegrableOn (fun s ↦ if s ≤ t then g s * R s else 0) (Ioc 0 T)
      timeMeasure := by
    intro t
    have he : (fun s ↦ if s ≤ t then g s * R s else 0) = (Iic t).indicator (fun s ↦ g s * R s) := by
      funext s
      simp only [indicator, mem_Iic]
    rw [he]
    exact hgR.indicator measurableSet_Iic
  have h1 : (∫ s in Ioc 0 T, g (min s τ) * ρτ s ∂timeMeasure) =
      ∫ s in Ioc 0 T, (if s ≤ τ then g s * R s else 0) ∂timeMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [hτR] with s hs
    rw [hs]
    split_ifs with h
    · rw [min_eq_left h]
    · rw [mul_zero]
  have h2 : (∫ s in Ioc 0 T, g (min s c) * ρc s ∂timeMeasure) =
      ∫ s in Ioc 0 T, (if s ≤ c then g s * R s else 0) ∂timeMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [hcR] with s hs
    rw [hs]
    split_ifs with h
    · rw [min_eq_left h]
    · rw [mul_zero]
  rw [h1, h2, ← integral_sub (hint τ) (hint c)]
  have h3 : (∫ s in Ioc 0 T, ((if s ≤ τ then g s * R s else 0) -
      (if s ≤ c then g s * R s else 0)) ∂timeMeasure) =
      ∫ s in Ioc 0 T, (Ioc c τ).indicator (fun s ↦ g s * R s) s ∂timeMeasure := by
    congr 1
    funext s
    by_cases hsc : s ≤ c
    · have hsτ : s ≤ τ := hsc.trans hc
      have hn : s ∉ Ioc c τ := fun h ↦ absurd h.1 (not_lt.mpr hsc)
      simp only [hsτ, hsc, ite_true, sub_self, indicator_of_notMem hn]
    · push Not at hsc
      by_cases hsτ : s ≤ τ
      · have hm : s ∈ Ioc c τ := ⟨hsc, hsτ⟩
        simp only [hsτ, not_le.mpr hsc, ite_true, ite_false, sub_zero, indicator_of_mem hm]
      · have hn : s ∉ Ioc c τ := fun h ↦ hsτ h.2
        simp only [hsτ, not_le.mpr hsc, ite_false, sub_self, indicator_of_notMem hn]
  rw [h3, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  have hae := ae_restrict_iff' (μ := timeMeasure) (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := T))
    |>.mp hcov
  filter_upwards [hae] with s hs hsm
  rw [hs (hsub hsm) hsm.1 hsm.2]

omit [Countable J] [IsProbabilityMeasure μ] in
theorem restrictRow_ext {S : Set (ℝ≥0 × Ω)} (hS : MeasurableSet[ℱ.predictable] S)
    {f g : OriginalRow ℱ μ T J}
    (h : ∀ j, S.indicator (f j) =ᵐ[predMeasure ℱ μ T] S.indicator (g j)) :
    restrictRow T S hS f = restrictRow T S hS g := by
  refine Subtype.ext (funext fun j ↦ Lp.ext ?_)
  exact (restrictRow_coeFn S hS f j).trans ((h j).trans (restrictRow_coeFn S hS g j).symm)

theorem const_stopping (c : ℝ≥0) :
    IsStoppingTime ℱ (fun _ : Ω ↦ (c : WithTop ℝ≥0)) :=
  isStoppingTime_const ℱ _

/-- **The noise terms of the two stopped Itô formulas have the same mean on every event known at
the cut.** -/
theorem stoch_cut [Fintype I] [DecidableEq I] (S : Semimartingale (I := I) hB T) {c : ℝ≥0}
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (hcτ : ∀ ω, c ≤ τ ω)
    (hcT : c ≤ T) {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) {C₁ : ℝ}
    (hC₁ : ∀ x i, |stateFirst F x i| ≤ C₁) {A : Set Ω} (hA : MeasurableSet[ℱ c] A) :
    ∫ ω in A, finiteStochasticTerm hB T hF (stopped_predictable S hτ) (fun i _ _ ↦ hC₁ _ i)
        (stopRows S τ hτ) ω ∂μ =
      ∫ ω in A, finiteStochasticTerm hB T hF (stopped_predictable S (const_stopping c))
        (fun i _ _ ↦ hC₁ _ i) (stopRows S (fun _ ↦ c) (const_stopping c)) ω ∂μ := by
  have hAm : MeasurableSet A := ℱ.le c A hA
  set Sc := stopSet (fun _ : Ω ↦ (c : WithTop ℝ≥0))
  have hSc : MeasurableSet[ℱ.predictable] Sc := measurableSet_stopSet (const_stopping c)
  unfold finiteStochasticTerm
  rw [integral_finsetSum _ fun i _ ↦ (rowCont_martingale hB T _).integrable T |>.integrableOn,
    integral_finsetSum _ fun i _ ↦ (rowCont_martingale hB T _).integrable T |>.integrableOn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set Rτ := rowWeight T (stateGradientProcess F (fun s ω ↦ S.X (min s (τ ω)) ω) i)
    (stateGradient_predictable hF (stopped_predictable S hτ) i) (fun _ _ ↦ hC₁ _ i)
    (stopRows S τ hτ i)
  set Rc := rowWeight T (stateGradientProcess F (fun s ω ↦ S.X (min s c) ω) i)
    (stateGradient_predictable hF (stopped_predictable S (const_stopping c)) i)
    (fun _ _ ↦ hC₁ _ i) (stopRows S (fun _ ↦ c) (const_stopping c) i)
  rw [← (rowCont_martingale hB T Rτ).setIntegral_eq hcT hA,
    ← (rowCont_martingale hB T Rc).setIntegral_eq hcT hA]
  have hext : restrictRow T Sc hSc Rτ = restrictRow T Sc hSc Rc := by
    refine restrictRow_ext hSc fun j ↦ ?_
    have hτc := coeFn_mulWeight T _ (stateGradient_predictable hF (stopped_predictable S hτ) i)
      (fun _ _ ↦ hC₁ _ i) (stopRows S τ hτ i j)
    have hcc := coeFn_mulWeight T _
      (stateGradient_predictable hF (stopped_predictable S (const_stopping c)) i)
      (fun _ _ ↦ hC₁ _ i) (stopRows S (fun _ ↦ c) (const_stopping c) i j)
    have hrτ := restrictRow_coeFn (stopSet (fun ω ↦ (τ ω : WithTop ℝ≥0)))
      (measurableSet_stopSet hτ) (S.rows i) j
    have hrc := restrictRow_coeFn Sc hSc (S.rows i) j
    change Sc.indicator (mulWeight T _ _ _ (stopRows S τ hτ i j)) =ᵐ[predMeasure ℱ μ T]
      Sc.indicator (mulWeight T _ _ _ (stopRows S (fun _ ↦ c) (const_stopping c) i j))
    filter_upwards [hτc, hcc, hrτ, hrc] with z h1 h2 h3 h4
    by_cases hz : z ∈ Sc
    · have hzc : z.1 ≤ c := (mem_stopSet_iff (fun _ ↦ c) z).mp hz
      have hzτ : z ∈ stopSet (fun ω ↦ (τ ω : WithTop ℝ≥0)) :=
        (mem_stopSet_iff τ z).mpr (hzc.trans (hcτ z.2))
      rw [indicator_of_mem hz, indicator_of_mem hz, h1, h2]
      change _ * (stopRows S τ hτ i j) z = _ * (stopRows S (fun _ ↦ c) (const_stopping c) i j) z
      simp only [stopRows] at h3 h4 ⊢
      rw [h3, h4, indicator_of_mem hzτ, indicator_of_mem hz]
      simp only [stateGradientProcess, min_eq_left hzc, min_eq_left (hzc.trans (hcτ z.2))]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  refine setIntegral_congr_ae hAm ?_
  filter_upwards [rowCont_stopSet hB T Rτ (const_stopping c),
    rowCont_stopSet hB T Rc (const_stopping c)] with ω h1 h2 _
  have e1 := h1 c
  have e2 := h2 c
  rw [stopped_apply (rowCont hB T Rτ) (fun _ ↦ c), min_self] at e1
  rw [stopped_apply (rowCont hB T Rc) (fun _ ↦ c), min_self] at e2
  rw [← e1, ← e2]
  change rowCont hB T (restrictRow T Sc hSc Rτ) c ω = rowCont hB T (restrictRow T Sc hSc Rc) c ω
  rw [hext]

omit [Finite I] [Countable J] [IsProbabilityMeasure μ] in
theorem window_integrableOn {U : Set (I → ℝ)}
    {X : ℝ≥0 → I → ℝ} (hX : Continuous X) {c τ : ℝ≥0} (hU : ∀ s, c ≤ s → s ≤ τ → X s ∈ U)
    {φ : (I → ℝ) → ℝ} (hφ : ContinuousOn φ U) :
    IntegrableOn (fun r ↦ φ (X r)) (Ioc c τ) timeMeasure := by
  have hc : ContinuousOn (fun r ↦ φ (X r)) (Icc c τ) :=
    hφ.comp hX.continuousOn fun s hs ↦ hU s hs.1 hs.2
  exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

omit [Finite I] [Countable J] [IsProbabilityMeasure μ] in
theorem coord_continuousOn {U : Set (I → ℝ)} {β : (I → ℝ) → I → ℝ} (hβ : ContinuousOn β U)
    (i : I) : ContinuousOn (fun x ↦ β x i) U :=
  (continuous_apply i).comp_continuousOn hβ

omit [Finite I] [Countable J] [IsProbabilityMeasure μ] in
/-- The Stieltjes difference on one path. -/
theorem stj_window [Fintype I] [DecidableEq I] {c τ : ℝ≥0} (hcτ : c ≤ τ) (hτT : τ ≤ T)
    {X : ℝ≥0 → I → ℝ} (hX : Continuous X) {A K : I → ℝ≥0 → ℝ} (hA : ∀ i, Continuous (A i))
    (hAv : ∀ i, BoundedVariationOn (A i) (Icc 0 T)) (hK : ∀ i, Continuous (K i))
    {U : Set (I → ℝ)} {β : (I → ℝ) → I → ℝ} {floor : Set I} (hβ : ContinuousOn β U)
    (hfloorU : ∀ x ∈ U, ∀ i ∈ floor, 0 ≤ x i) {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hdom : ∀ x ∈ U, ∀ i ∈ floor, x i = 0 → stateFirst F x i = 0)
    (hU : c < τ → ∀ s, c ≤ s → s ≤ τ → X s ∈ U)
    (hfv : ∀ i s, c ≤ s → s ≤ τ → A i s - A i c =
      (∫ r in Ioc c s, β (X r) i ∂timeMeasure) + (K i s - K i c))
    (hmono : ∀ i, MonotoneOn (K i) (Icc c τ))
    (hoff : ∀ i ∉ floor, ∀ s, c ≤ s → s ≤ τ → K i s = K i c)
    (hsupp : ∀ i ∈ floor, ∀ u v, c ≤ u → u ≤ v → v ≤ τ → (∀ r ∈ Icc u v, 0 < X r i) →
      K i u = K i v) :
    finiteStieltjes F (fun s ↦ X (min s τ)) (fun s i ↦ A i (min s τ)) T -
        finiteStieltjes F (fun s ↦ X (min s c)) (fun s i ↦ A i (min s c)) T =
      ∑ i, ∫ r in Ioc c τ, stateFirst F (X r) i * β (X r) i ∂timeMeasure := by
  unfold finiteStieltjes
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb : ContinuousOn (fun r ↦ β (X r) i) (Icc c τ) := by
    rcases eq_or_lt_of_le hcτ with hce | hlt
    · rw [← hce, Icc_self]
      exact continuousOn_singleton _ _
    · exact (coord_continuousOn hβ i).comp hX.continuousOn fun s hs ↦ hU hlt s hs.1 hs.2
  refine stieltjes_cut (A := A i) (g := fun s ↦ stateFirst F (X s) i) (K := K i) hcτ hτT (hA i)
    (hAv i) ((stateFirst_continuous hF i).comp hX) hb (hK i) (hfv i) (hmono i) ?_
  intro u v hcu huv hvτ hne
  rcases eq_or_lt_of_le hcτ with hce | hlt
  · have hu : u = c := le_antisymm (hce ▸ (huv.trans hvτ)) hcu
    have hv : v = c := le_antisymm (hce ▸ hvτ) (hcu.trans huv)
    rw [hu, hv]
  by_cases hi : i ∈ floor
  · refine hsupp i hi u v hcu huv hvτ fun r hr ↦ ?_
    have hrU := hU hlt r (hcu.trans hr.1) (hr.2.trans hvτ)
    refine lt_of_le_of_ne (hfloorU _ hrU i hi) fun h0 ↦ hne r hr ?_
    exact hdom _ hrU i hi h0.symm
  · rw [hoff i hi u hcu (huv.trans hvτ), hoff i hi v (hcu.trans huv) hvτ]

omit [Finite I] [Countable J] [IsProbabilityMeasure μ] in
/-- The generator integral split into its two parts on one path. -/
theorem gen_window [Fintype I] [DecidableEq I] {c τ : ℝ≥0} {X : ℝ≥0 → I → ℝ}
    (hX : Continuous X) {U : Set (I → ℝ)} {β : (I → ℝ) → I → ℝ} {a : (I → ℝ) → I → I → ℝ}
    (hβ : ContinuousOn β U) (ha : ContinuousOn a U) {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hU : c < τ → ∀ s, c ≤ s → s ≤ τ → X s ∈ U) :
    (∫ r in Ioc c τ, gen β a F (X r) ∂timeMeasure) =
      (∑ i, ∫ r in Ioc c τ, stateFirst F (X r) i * β (X r) i ∂timeMeasure) +
        (1 / 2 : ℝ) * ∑ i, ∑ k, ∫ r in Ioc c τ,
          stateSecond F (X r) i k * a (X r) i k ∂timeMeasure := by
  by_cases hlt : c < τ
  swap
  · have he : Ioc c τ = ∅ := Ioc_eq_empty hlt
    simp only [he, Measure.restrict_empty, integral_zero_measure, Finset.sum_const_zero,
      mul_zero, add_zero]
  replace hU := hU hlt
  have h1 : ∀ i, IntegrableOn (fun r ↦ stateFirst F (X r) i * β (X r) i) (Ioc c τ)
      timeMeasure := fun i ↦
    window_integrableOn hX hU (φ := fun x ↦ stateFirst F x i * β x i)
      ((stateFirst_continuous hF i).continuousOn.mul (coord_continuousOn hβ i))
  have h2 : ∀ i k, IntegrableOn (fun r ↦ stateSecond F (X r) i k * a (X r) i k) (Ioc c τ)
      timeMeasure := fun i k ↦
    window_integrableOn hX hU (φ := fun x ↦ stateSecond F x i k * a x i k)
      ((stateSecond_continuous hF i k).continuousOn.mul
        ((continuous_apply k).comp_continuousOn ((continuous_apply i).comp_continuousOn ha)))
  have h2' : ∀ i, IntegrableOn (fun r ↦ ∑ k, stateSecond F (X r) i k * a (X r) i k)
      (Ioc c τ) timeMeasure := fun i ↦ integrable_finsetSum _ fun k _ ↦ h2 i k
  unfold gen
  rw [integral_add (integrable_finsetSum _ fun i _ ↦ h1 i)
    ((integrable_finsetSum _ fun i _ ↦ h2' i).const_mul _),
    integral_finsetSum _ fun i _ ↦ h1 i, integral_const_mul,
    integral_finsetSum _ fun i _ ↦ h2' i]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun k _ ↦ h2 i k

/-- The window identity path by path, with the two noise terms. -/
theorem path_identity [Fintype I] [DecidableEq I] (S : Semimartingale (I := I) hB T) {c : ℝ≥0}
    {τ : Ω → ℝ≥0} {U : Set (I → ℝ)} {β : (I → ℝ) → I → ℝ} {a : (I → ℝ) → I → I → ℝ}
    {floor : Set I} (W : Window S c τ U β a floor) (hcT : c ≤ T)
    (hfloorU : ∀ x ∈ U, ∀ i ∈ floor, 0 ≤ x i) (hβ : ContinuousOn β U) (ha : ContinuousOn a U)
    {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) {C₁ : ℝ}
    (hC₁ : ∀ x i, |stateFirst F x i| ≤ C₁) {C₂ : ℝ} (hC₂ : ∀ x i k, |stateSecond F x i k| ≤ C₂)
    (hdom : ∀ x ∈ U, ∀ i ∈ floor, x i = 0 → stateFirst F x i = 0) :
    ∀ᵐ ω ∂μ, F (S.X (τ ω) ω) - F (S.X c ω) =
      (∫ r in Ioc c (τ ω), gen β a F (S.X r ω) ∂timeMeasure) +
        (finiteStochasticTerm hB T hF (stopped_predictable S W.stopping) (fun i _ _ ↦ hC₁ _ i)
            (stopRows S τ W.stopping) ω -
          finiteStochasticTerm hB T hF (stopped_predictable S (const_stopping c))
            (fun i _ _ ↦ hC₁ _ i) (stopRows S (fun _ ↦ c) (const_stopping c)) ω) := by
  have hiτ := stopped_ito S W.stopping W.le_horizon hF hC₁
  have hic := stopped_ito S (τ := fun _ ↦ c) (const_stopping c) (fun _ ↦ hcT) hF hC₁
  have hrτ := fun i k ↦ restricted_cov τ W.stopping (S.rows i) (S.rows k)
  have hrc := fun i k ↦ restricted_cov (fun _ ↦ c) (const_stopping c) (S.rows i) (S.rows k)
  have hsec := fun i k ↦ ae_integrableOn_section (rowCovDensity_integrable (S.rows i) (S.rows k))
  filter_upwards [hiτ, hic, W.local_ae, W.cov, ae_all_iff.mpr fun i ↦ S.fv_bv i,
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ hrτ i k,
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ hrc i k,
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ hsec i k]
    with ω e1 e2 hloc hcov hbv hτR hcR hint
  obtain ⟨hU, hfv, hmono, hoff, hsupp⟩ := hloc
  have hcτ := W.cut_le ω
  have hτT := W.le_horizon ω
  have hXc : Continuous fun s ↦ S.X s ω := S.continuous ω
  have hstj := stj_window (X := fun s ↦ S.X s ω) (A := fun i s ↦ S.fv i s ω)
    (K := fun i s ↦ W.push i s ω) hcτ hτT hXc (fun i ↦ S.fv_continuous i ω) hbv
    (fun i ↦ W.push_continuous i ω) hβ hfloorU hF hdom hU hfv hmono hoff hsupp
  have hcovd : finiteCovarianceTerm F T (stopRows S τ W.stopping)
        (fun s ω ↦ S.X (min s (τ ω)) ω) ω -
      finiteCovarianceTerm F T (stopRows S (fun _ ↦ c) (const_stopping c))
        (fun s ω ↦ S.X (min s c) ω) ω =
      ∑ i, ∑ k, ∫ r in Ioc c (τ ω), stateSecond F (S.X r ω) i k * a (S.X r ω) i k
        ∂timeMeasure := by
    unfold finiteCovarianceTerm
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine cov_cut_path (g := fun s ↦ stateSecond F (S.X s ω) i k) hcτ hτT
      ((stateSecond_continuous hF i k).comp hXc) (fun s ↦ hC₂ _ i k) (hint i k)
      (hτR i k) (hcR i k) ?_
    filter_upwards [hcov] with s hs h1 h2 using hs h1 h2 i k
  rw [gen_window hXc hβ ha hF hU, ← hstj, ← hcovd]
  linarith

/-- The generator integral over the window is integrable. -/
theorem gen_integrable [Fintype I] [DecidableEq I] (S : Semimartingale (I := I) hB T) {c : ℝ≥0}
    {τ : Ω → ℝ≥0} {U : Set (I → ℝ)} {β : (I → ℝ) → I → ℝ} {a : (I → ℝ) → I → I → ℝ}
    {floor : Set I} (W : Window S c τ U β a floor) (hcT : c ≤ T)
    (hfloorU : ∀ x ∈ U, ∀ i ∈ floor, 0 ≤ x i) (hβ : ContinuousOn β U) (ha : ContinuousOn a U)
    {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) {M : ℝ} (hM : ∀ x, |F x| ≤ M) {C₁ : ℝ}
    (hC₁ : ∀ x i, |stateFirst F x i| ≤ C₁) {C₂ : ℝ} (hC₂ : ∀ x i k, |stateSecond F x i k| ≤ C₂)
    (hdom : ∀ x ∈ U, ∀ i ∈ floor, x i = 0 → stateFirst F x i = 0) :
    Integrable (fun ω ↦ ∫ r in Ioc c (τ ω), gen β a F (S.X r ω) ∂timeMeasure) μ := by
  have hpath := path_identity S W hcT hfloorU hβ ha hF hC₁ hC₂ hdom
  have hFτ : Integrable (fun ω ↦ F (S.X (τ ω) ω)) μ := by
    have hm : StronglyMeasurable[ℱ T] (fun ω ↦ S.X (min T (τ ω)) ω) :=
      stopped_adapted S W.stopping T
    refine Integrable.of_bound (C := M) ?_ (Eventually.of_forall fun ω ↦ ?_)
    · have := ((hF.continuous.comp_stronglyMeasurable hm).mono (ℱ.le T)).aestronglyMeasurable
        (μ := μ)
      refine this.congr (Eventually.of_forall fun ω ↦ ?_)
      simp only [min_eq_right (W.le_horizon ω)]
    · rw [Real.norm_eq_abs]; exact hM _
  have hFc : Integrable (fun ω ↦ F (S.X c ω)) μ := by
    refine Integrable.of_bound (C := M) ?_ (Eventually.of_forall fun ω ↦ ?_)
    · exact ((hF.continuous.comp_stronglyMeasurable (S.adapted c)).mono
        (ℱ.le c)).aestronglyMeasurable (μ := μ)
    · rw [Real.norm_eq_abs]; exact hM _
  have hSτ : Integrable (finiteStochasticTerm hB T hF (stopped_predictable S W.stopping)
      (fun i _ _ ↦ hC₁ _ i) (stopRows S τ W.stopping)) μ :=
    integrable_finsetSum _ fun i _ ↦ (rowCont_martingale hB T _).integrable T
  have hSc : Integrable (finiteStochasticTerm hB T hF (stopped_predictable S (const_stopping c))
      (fun i _ _ ↦ hC₁ _ i) (stopRows S (fun _ ↦ c) (const_stopping c))) μ :=
    integrable_finsetSum _ fun i _ ↦ (rowCont_martingale hB T _).integrable T
  have hgenI : Integrable (fun ω ↦ ∫ r in Ioc c (τ ω), gen β a F (S.X r ω) ∂timeMeasure) μ := by
    refine ((hFτ.sub hFc).sub (hSτ.sub hSc)).congr ?_
    filter_upwards [hpath] with ω hω
    simp only [Pi.sub_apply]
    linarith
  exact hgenI

/-- **Dynkin's identity on the window**: for every event `A` known at the cut,
`∫_A F(X_τ) − ∫_A F(X_c) = ∫_A ∫_{(c,τ]} (𝓛F)(X_r) dr`. -/
theorem dynkin [Fintype I] [DecidableEq I] (S : Semimartingale (I := I) hB T) {c : ℝ≥0}
    {τ : Ω → ℝ≥0} {U : Set (I → ℝ)} {β : (I → ℝ) → I → ℝ} {a : (I → ℝ) → I → I → ℝ}
    {floor : Set I} (W : Window S c τ U β a floor) (hcT : c ≤ T)
    (hfloorU : ∀ x ∈ U, ∀ i ∈ floor, 0 ≤ x i) (hβ : ContinuousOn β U) (ha : ContinuousOn a U)
    {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) {M : ℝ} (hM : ∀ x, |F x| ≤ M) {C₁ : ℝ}
    (hC₁ : ∀ x i, |stateFirst F x i| ≤ C₁) {C₂ : ℝ} (hC₂ : ∀ x i k, |stateSecond F x i k| ≤ C₂)
    (hdom : ∀ x ∈ U, ∀ i ∈ floor, x i = 0 → stateFirst F x i = 0)
    {A : Set Ω} (hA : MeasurableSet[ℱ c] A) :
    ∫ ω in A, F (S.X (τ ω) ω) ∂μ - ∫ ω in A, F (S.X c ω) ∂μ =
      ∫ ω in A, ∫ r in Ioc c (τ ω), gen β a F (S.X r ω) ∂timeMeasure ∂μ := by
  have hAm : MeasurableSet A := ℱ.le c A hA
  have hpath := path_identity S W hcT hfloorU hβ ha hF hC₁ hC₂ hdom
  have hFτ : Integrable (fun ω ↦ F (S.X (τ ω) ω)) μ := by
    have hm : StronglyMeasurable[ℱ T] (fun ω ↦ S.X (min T (τ ω)) ω) :=
      stopped_adapted S W.stopping T
    refine Integrable.of_bound (C := M) ?_ (Eventually.of_forall fun ω ↦ ?_)
    · have := ((hF.continuous.comp_stronglyMeasurable hm).mono (ℱ.le T)).aestronglyMeasurable
        (μ := μ)
      refine this.congr (Eventually.of_forall fun ω ↦ ?_)
      simp only [min_eq_right (W.le_horizon ω)]
    · rw [Real.norm_eq_abs]; exact hM _
  have hFc : Integrable (fun ω ↦ F (S.X c ω)) μ := by
    refine Integrable.of_bound (C := M) ?_ (Eventually.of_forall fun ω ↦ ?_)
    · exact ((hF.continuous.comp_stronglyMeasurable (S.adapted c)).mono
        (ℱ.le c)).aestronglyMeasurable (μ := μ)
    · rw [Real.norm_eq_abs]; exact hM _
  have hSτ : Integrable (finiteStochasticTerm hB T hF (stopped_predictable S W.stopping)
      (fun i _ _ ↦ hC₁ _ i) (stopRows S τ W.stopping)) μ :=
    integrable_finsetSum _ fun i _ ↦ (rowCont_martingale hB T _).integrable T
  have hSc : Integrable (finiteStochasticTerm hB T hF (stopped_predictable S (const_stopping c))
      (fun i _ _ ↦ hC₁ _ i) (stopRows S (fun _ ↦ c) (const_stopping c))) μ :=
    integrable_finsetSum _ fun i _ ↦ (rowCont_martingale hB T _).integrable T
  have hgenI : Integrable (fun ω ↦ ∫ r in Ioc c (τ ω), gen β a F (S.X r ω) ∂timeMeasure) μ := by
    refine ((hFτ.sub hFc).sub (hSτ.sub hSc)).congr ?_
    filter_upwards [hpath] with ω hω
    simp only [Pi.sub_apply]
    linarith
  rw [← integral_sub hFτ.integrableOn hFc.integrableOn,
    setIntegral_congr_ae hAm (by filter_upwards [hpath] with ω hω _ using hω),
    integral_add (g := fun ω ↦ finiteStochasticTerm hB T hF (stopped_predictable S W.stopping)
      (fun i _ _ ↦ hC₁ _ i) (stopRows S τ W.stopping) ω - finiteStochasticTerm hB T hF
        (stopped_predictable S (const_stopping c)) (fun i _ _ ↦ hC₁ _ i)
          (stopRows S (fun _ ↦ c) (const_stopping c)) ω) hgenI.integrableOn
      (hSτ.sub hSc).integrableOn,
    integral_sub hSτ.integrableOn hSc.integrableOn, stoch_cut S W.stopping W.cut_le hcT hF hC₁ hA,
    sub_self, add_zero]

end
end MindFormal.A783TwiceDynkin
