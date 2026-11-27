import MindFormal.Run.A699Shared.NormInnovation
import MindFormal.Run.A699Shared.AdaptedNative

set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

/-! 11.11's deterministic-norm evaluation, its native row: the sought content's actual activity
loading, as one bounded progressive row on the original ground. Its integral is the content's
actual innovation on every covering window, with no normalization and no constant-norm premise. -/
namespace MindFormal.A753ReadRepairs
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open GivenCompleteHistory MindFormal.A699Shared
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- A bound on content `i`'s activity loading over the admitted domain. -/
def actBound (a : A) : ℝ≥0 := (E.admitted a).activity_amplitude_bounded.choose.toNNReal

/-- The content's native activity loading, clipped at the admitted bound off the physical path. -/
def actLoading (a : A) (i : Fin (N a)) (t : ℝ≥0) (ω : Ω) : J → ℝ :=
  clampBox (actBound E a) (fun j ↦ (E.admitted a).nativeLoading.amp
    (E.observed.input t ω a, E.observed.rawMode t ω a, E.observed.path a t ω) (.inr (.inl i)) j)

theorem actLoading_bound (a : A) (i : Fin (N a)) (t : ℝ≥0) (ω : Ω) :
    ‖actLoading E a i t ω‖ ≤ actBound E a :=
  mem_closedBall_zero_iff.mp (clampBox_mem _ _)

theorem actLoading_progressive (a : A) (i : Fin (N a)) :
    Progressive ℱ (actLoading E a i) := by
  intro H
  have hi := (E.observed.input_progressive H).measurable
  have hq := (E.observed.rawMode_progressive H).measurable
  have hs := ((E.observed.adapted a).isStronglyProgressive_of_continuous
    (E.observed.continuous a)).isProgressive H
  have hf : Continuous (fun z : MindArguments (Fin (N a)) (n a) (V a) (Λ a) ↦
      clampBox (actBound E a) (fun j ↦ (E.admitted a).nativeLoading.amp z (.inr (.inl i)) j)) :=
    (clampBox_lipschitz _).continuous.comp (continuous_pi fun j ↦
      (hilbertLoading_coordinate_continuous _ j).comp
        (E.admitted a).nativeLoading.regular.continuous)
  let : MeasurableSpace Ω := ℱ H
  exact (hf.measurable.comp (((measurable_pi_apply a).comp hi).prodMk
    (((measurable_pi_apply a).comp hq).prodMk hs))).stronglyMeasurable

/-- On the original physical paths the clipped loading is the literal native loading. -/
theorem actLoading_original (a : A) (i : Fin (N a)) :
    ∀ᵐ ω ∂μ, ∀ t, actLoading E a i t ω = fun j ↦ (E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) (.inr (.inl i)) j := by
  filter_upwards [E.observed.physical] with ω hp t
  have he (j : J) := (E.admitted a).nativeLoading_eq
    (E.observed.input t ω a) (E.observed.rawMode t ω a) (E.observed.path a t ω)
    (E.observed.input_nonnegative t ω a) (E.observed.rawMode_binary t ω a) (hp a t) (.inr (.inl i)) j
  unfold actLoading
  simp_rw [he]
  apply clampBox_of_mem
  apply mem_closedBall_zero_iff.mpr
  apply (pi_norm_le_iff_of_nonneg (actBound E a).coe_nonneg).mpr
  intro j
  have hK := (E.admitted a).activity_amplitude_bounded.choose_spec
    (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
    ⟨hp a t, E.observed.input_nonnegative t ω a, E.observed.rawMode_binary t ω a⟩ i
  have hc := (E.admitted a).coordinate
    (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) (.inr (.inl i)) j
  rw [← hc]
  refine (lp.norm_apply_le_norm (by norm_num) _ j).trans (hK.trans ?_)
  exact Real.le_coe_toNNReal _

/-- The native activity row on the horizon `T`. -/
def actRow (a : A) (i : Fin (N a)) (T : ℝ≥0) : OriginalRow ℱ μ T J :=
  progressiveRow (actLoading_progressive E a i) (actBound E a) (actLoading_bound E a i) T

/-- The global native activity integral. -/
def actIntegral (a : A) (i : Fin (N a)) : ℝ≥0 → Ω → ℝ :=
  progressiveIntegral (actLoading_progressive E a i) (actBound E a) (actLoading_bound E a i) hB

/-- On each covering window the native rows are the native activity row cut at the window time. -/
theorem window_actRow (a : A) (i : Fin (N a)) (k : ℕ) :
    (E.equations.window k).rows a (.inr (.inl i)) = restrictRow k
      (stopSet (fun ω ↦ ((E.equations.window k).time ω : WithTop ℝ≥0)))
      (measurableSet_stopSet (E.equations.window k).stopping) (actRow E a i k) := by
  let w := E.equations.window k
  let u := actLoading E a i
  have hu := actLoading_progressive E a i
  have hb := actLoading_bound E a i
  let S := stopSet (fun ω ↦ (w.time ω : WithTop ℝ≥0))
  have hS := measurableSet_stopSet w.stopping
  have hm := stronglyMeasurable_boundedPredVersion hu (actBound E a) hb
    (measurable_progressive_path hu)
  have he (j : J) : (w.rows a (.inr (.inl i)) j : ℝ≥0 × Ω → ℝ) =ᵐ[predMeasure ℱ μ k]
      S.indicator (fun p ↦ boundedPredVersion (actBound E a) u p j) := by
    have hf : Measurable[ℱ.predictable]
        (S.indicator (fun p ↦ boundedPredVersion (actBound E a) u p j)) :=
      ((measurable_pi_apply j).comp hm.measurable).indicator hS
    have hg := (Lp.stronglyMeasurable (w.rows a (.inr (.inl i)) j)).measurable
    have hme := measurableSet_eq_fun (hg.mono ℱ.predictable_le_prod le_rfl)
      (hf.mono ℱ.predictable_le_prod le_rfl)
    apply ae_eq_trim_of_measurable ℱ.predictable_le_prod hg hf
    apply (Measure.ae_prod_iff_ae_ae hme).mpr
    apply (Measure.ae_ae_comm hme).mpr
    filter_upwards [w.rows_native, actLoading_original E a i] with ω hw ho
    filter_upwards [hw, ae_restrict_of_ae
      (ae_boundedPredVersion_eq hb (measurable_progressive_path hu) ω)] with t ht hv
    rw [ht a (.inr (.inl i)) j]
    have hmS : (t, ω) ∈ S ↔ t ≤ w.time ω := WithTop.coe_le_coe
    by_cases hs : t ≤ w.time ω
    · rw [ite_eq_left hs, indicator_of_mem (hmS.mpr hs)]
      change _ = boundedPredVersion (actBound E a) (actLoading E a i) (t, ω) j
      rw [hv, ho t]
    · rw [ite_eq_right hs, indicator_of_notMem (hmS.not.mpr hs)]
  apply Subtype.ext
  funext j
  apply Lp.ext
  filter_upwards [he j, coeFn_indicatorCLM S hS (actRow E a i k j),
    progressiveRow_ae (μ := μ) hu (actBound E a) hb k j] with p hp hi hr
  change w.rows a (.inr (.inl i)) j p = restrictPred S hS (actRow E a i k j) p
  rw [hp, hi]
  by_cases h : p ∈ S
  · rw [indicator_of_mem h, indicator_of_mem h]
    exact hr.symm
  · rw [indicator_of_notMem h, indicator_of_notMem h]

/-- The content's actual innovation is the global native activity integral up to every window
time, on one probability-one set. -/
theorem innovation_actIntegral (a : A) (i : Fin (N a)) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ t : ℝ≥0, t ≤ (E.equations.window k).time ω →
      innovation E k a (.inr (.inl i)) ω t = actIntegral E a i t ω := by
  have he (k : ℕ) : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ (E.equations.window k).time ω →
      innovation E k a (.inr (.inl i)) ω t = actIntegral E a i t ω := by
    let w := E.equations.window k
    filter_upwards [rowCont_stopSet hB k (actRow E a i k) w.stopping,
      progressiveIntegral_horizon (actLoading_progressive E a i) (actBound E a)
        (actLoading_bound E a i) hB k] with ω ht hg t htw
    change rowCont hB k (w.rows a (.inr (.inl i))) (t : ℝ).toNNReal ω = _
    rw [Real.toNNReal_coe, window_actRow E a i k, ht t]
    change rowCont hB k (actRow E a i k) (min t (w.time ω)) ω = _
    rw [min_eq_left htw]
    exact (hg t (htw.trans (w.time_le ω))).symm
  exact ae_all_iff.mpr he

/-- On every finite horizon the native driver is the global native activity integral. -/
theorem nativeDriver_actIntegral (a : A) (i : Fin (N a)) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t : HorizonTime (H : ℝ),
      nativeDriver E a (.inr (.inl i)) H ω t = actIntegral E a i (t : ℝ).toNNReal ω := by
  filter_upwards [nativeDriver_original E a (.inr (.inl i)) H, innovation_actIntegral E a i]
    with ω ⟨k, hk, hw⟩ hi t
  rw [hw t]
  have ht : (t : ℝ).toNNReal ≤ (E.equations.window k).time ω :=
    (Real.toNNReal_le_iff_le_coe.mpr t.property.2).trans hk
  have h := hi k _ ht
  rwa [Real.coe_toNNReal _ t.property.1] at h

end
end MindFormal.A753ReadRepairs
