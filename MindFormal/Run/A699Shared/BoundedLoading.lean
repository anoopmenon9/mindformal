import MindFormal.Run.A699Shared.NormLoading
import MindFormal.Run.A699Shared.ScalarNative
import MindFormal.Tools.A699Shared.PredictableSections
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open GivenCompleteHistory
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def boundedNativeLoading (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (G : ℝ≥0)
    (t : ℝ≥0) (ω : Ω) : J → ℝ :=
  clampBox G (fun j ↦ (E.admitted a).nativeLoading.amp
    (E.observed.input t ω a, E.observed.rawMode t ω a, E.observed.path a t ω) c j)

theorem boundedNativeLoading_bound (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (G : ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    ‖boundedNativeLoading E a c G t ω‖ ≤ G :=
  mem_closedBall_zero_iff.mp (clampBox_mem G _)

theorem boundedNativeLoading_progressive (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (G : ℝ≥0) :
    Progressive ℱ (boundedNativeLoading E a c G) := by
  intro H
  have hi := (E.observed.input_progressive H).measurable
  have hq := (E.observed.rawMode_progressive H).measurable
  have hs := ((E.observed.adapted a).isStronglyProgressive_of_continuous
    (E.observed.continuous a)).isProgressive H
  have hf : Continuous (fun z : MindArguments (Fin (N a)) (n a) (V a) (Λ a) ↦
      clampBox G (fun j ↦ (E.admitted a).nativeLoading.amp z c j)) :=
    (clampBox_lipschitz G).continuous.comp (continuous_pi fun j ↦
      (hilbertLoading_coordinate_continuous c j).comp
        (E.admitted a).nativeLoading.regular.continuous)
  let : MeasurableSpace Ω := ℱ H
  exact (hf.measurable.comp (((measurable_pi_apply a).comp hi).prodMk
    (((measurable_pi_apply a).comp hq).prodMk hs))).stronglyMeasurable

omit [Fintype J] in
/-- Only the measurable extension off the actual physical path is clipped.
The native coordinates, amplitudes, inputs and continuing writers retain
all original values. The premise is a bound on one physical loading row. -/
theorem boundedNativeLoading_original [Finite J] (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (G : ℝ≥0)
    (hb : ∀ᵐ ω ∂μ, ∀ t j, |(E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j| ≤ G) :
    ∀ᵐ ω ∂μ, ∀ t, boundedNativeLoading E a c G t ω =
      fun j ↦ (E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j := by
  let := Fintype.ofFinite J
  filter_upwards [E.observed.physical, hb] with ω hp hb t
  have he (j : J) := (E.admitted a).nativeLoading_eq
    (E.observed.input t ω a) (E.observed.rawMode t ω a) (E.observed.path a t ω)
    (E.observed.input_nonnegative t ω a) (E.observed.rawMode_binary t ω a) (hp a t) c j
  unfold boundedNativeLoading
  simp_rw [he]
  apply clampBox_of_mem
  apply mem_closedBall_zero_iff.mpr
  exact (pi_norm_le_iff_of_nonneg G.coe_nonneg).mpr (hb t)

def boundedNativeRow (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (G T : ℝ≥0) :
    OriginalRow ℱ μ T J :=
  progressiveRow (boundedNativeLoading_progressive E a c G) G
    (boundedNativeLoading_bound E a c G) T

theorem boundedNativeRow_original (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (G H : ℝ≥0)
    (hb : ∀ᵐ ω ∂μ, ∀ t j, |(E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j| ≤ G)
    (j : J) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),
      boundedNativeRow E a c G H j (t, ω) = (E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j := by
  let hu := boundedNativeLoading_progressive E a c G
  let hU := boundedNativeLoading_bound E a c G
  filter_upwards [original_row_sections (progressiveRow_ae (μ := μ) hu G hU H j),
    boundedNativeLoading_original E a c G hb] with ω hr ho
  filter_upwards [hr, ae_restrict_of_ae
    (ae_boundedPredVersion_eq hU (measurable_progressive_path hu) ω)] with t ht hv
  exact ht.trans (congrFun (hv.trans (ho t)) j)

theorem native_bounded_row (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (G : ℝ≥0)
    (hb : ∀ᵐ ω ∂μ, ∀ t j, |(E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j| ≤ G)
    (k : ℕ) :
    (E.equations.window k).rows a c = restrictRow k
      (stopSet (fun ω ↦ ((E.equations.window k).time ω : WithTop ℝ≥0)))
      (measurableSet_stopSet (E.equations.window k).stopping) (boundedNativeRow E a c G k) := by
  let w := E.equations.window k
  let u := boundedNativeLoading E a c G
  have hu := boundedNativeLoading_progressive E a c G
  have hU := boundedNativeLoading_bound E a c G
  let S := stopSet (fun ω ↦ (w.time ω : WithTop ℝ≥0))
  have hS := measurableSet_stopSet w.stopping
  have hm := stronglyMeasurable_boundedPredVersion hu G hU (measurable_progressive_path hu)
  have he (j : J) : (w.rows a c j : ℝ≥0 × Ω → ℝ) =ᵐ[predMeasure ℱ μ k]
      S.indicator (fun p ↦ boundedPredVersion G u p j) := by
    have hf : Measurable[ℱ.predictable]
        (S.indicator (fun p ↦ boundedPredVersion G u p j)) :=
      ((measurable_pi_apply j).comp hm.measurable).indicator hS
    have hg := (Lp.stronglyMeasurable (w.rows a c j)).measurable
    have hme := measurableSet_eq_fun (hg.mono ℱ.predictable_le_prod le_rfl)
      (hf.mono ℱ.predictable_le_prod le_rfl)
    apply ae_eq_trim_of_measurable ℱ.predictable_le_prod hg hf
    apply (Measure.ae_prod_iff_ae_ae hme).mpr
    apply (Measure.ae_ae_comm hme).mpr
    filter_upwards [w.rows_native, boundedNativeLoading_original E a c G hb] with ω hw ho
    filter_upwards [hw, ae_restrict_of_ae
      (ae_boundedPredVersion_eq hU (measurable_progressive_path hu) ω)] with t ht hv
    rw [ht a c j]
    have hmS : (t, ω) ∈ S ↔ t ≤ w.time ω := WithTop.coe_le_coe
    by_cases hs : t ≤ w.time ω
    · rw [ite_eq_left hs, indicator_of_mem (hmS.mpr hs)]
      exact (congrFun (hv.trans (ho t)) j).symm
    · rw [ite_eq_right hs, indicator_of_notMem (hmS.not.mpr hs)]
  apply Subtype.ext
  funext j
  apply Lp.ext
  filter_upwards [he j, coeFn_indicatorCLM S hS (boundedNativeRow E a c G k j),
    progressiveRow_ae (μ := μ) hu G hU k j] with p hp hi hr
  change w.rows a c j p = restrictPred S hS (boundedNativeRow E a c G k j) p
  rw [hp, hi]
  by_cases h : p ∈ S
  · rw [indicator_of_mem h, indicator_of_mem h]
    exact hr.symm
  · rw [indicator_of_notMem h, indicator_of_notMem h]

/-- Glues every actual stopped native row to its bounded original-source
integral, then uses the experiment's exhausting windows to obtain one
simultaneous equation on any finite horizon. No global bound on the
physical state or on any other loading row is imposed. -/
theorem native_bounded_dynamics (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (G H : ℝ≥0)
    (hb : ∀ᵐ ω ∂μ, ∀ t j, |(E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j| ≤ G) :
    ∀ᵐ ω ∂μ, IntervalIntegrable (fun s : ℝ ↦ writer E a ω s.toNNReal c) volume 0 H ∧
      ∀ t ≤ H, E.observed.path a t ω c = E.observed.path a 0 ω c +
        (∫ s in (0 : ℝ)..(t : ℝ), writer E a ω s.toNNReal c) +
        E.observed.push a t ω c + rowCont hB H (boundedNativeRow E a c G H) t ω := by
  have hrows (k : ℕ) : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      t ≤ (E.equations.window k).time ω →
      innovation E k a c ω t =
        progressiveIntegral (boundedNativeLoading_progressive E a c G) G
          (boundedNativeLoading_bound E a c G) hB t ω := by
    let w := E.equations.window k
    filter_upwards [rowCont_stopSet hB k (boundedNativeRow E a c G k) w.stopping,
      progressiveIntegral_horizon (boundedNativeLoading_progressive E a c G) G
        (boundedNativeLoading_bound E a c G) hB k] with ω hs hi t ht
    change rowCont hB k (w.rows a c) (t : ℝ).toNNReal ω = _
    rw [Real.toNNReal_coe, native_bounded_row E a c G hb k, hs t]
    change rowCont hB k (boundedNativeRow E a c G k) (min t (w.time ω)) ω = _
    rw [min_eq_left ht]
    exact (hi t (ht.trans (w.time_le ω))).symm
  filter_upwards [coordinate_dynamics E, E.equations.coverage, ae_all_iff.mpr hrows,
    progressiveIntegral_horizon (boundedNativeLoading_progressive E a c G) G
      (boundedNativeLoading_bound E a c G) hB H] with ω he hc hr hi
  obtain ⟨k, hk⟩ := hc H
  refine ⟨(he k a H hk c).1, ?_⟩
  intro t ht
  have hh := (he k a H hk c).2 t ht
  rw [hr k t (ht.trans hk), hi t ht] at hh
  exact hh

end
end MindFormal.A699Shared
