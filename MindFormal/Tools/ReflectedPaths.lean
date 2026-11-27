import MindFormal.Tools.Skorokhod
import MindFormal.Tools.BrownianMaximal
import MathFin.Foundations.ItoIntegralL2
import BrownianMotion.StochasticIntegral.Predictable
set_option linter.style.header false

/-!
Pathwise pieces of the reflected equation on nonnegative time. A reflection of paths
(`PathReflection`) is a map on continuous vector paths over each horizon, causal and Lipschitz in
the sup norm with a constant `lip`, fixing the zero path: the zero-floor product reflection
(`productReflection`, constant two) or the reflection at declared floors and caps
(`IntervalReflection`, constant four). A continuous vector path is restricted to `[0,T]`, reflected
there and read back on nonnegative time, frozen after `T`; the result is a continuous path, and the
reflection reads its input only up to the reading time, through a map continuous on paths. So the
reflection of an adapted process with almost surely continuous paths is adapted when every null
set is known at time `0`. The drift path `∫_{(0, t ∧ T]} β(s, ω) ds` of a
predictable `β` is adapted (the predictable σ-algebra read up to `t` lies in the product of the
Borel sets and the information at `t`) and continuous in `t` wherever `β(·, ω)` is integrable.
A coefficient predictable in `(s, ω)` and continuous in the state, composed with a predictable
state, is predictable.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-! ### The reflected path on nonnegative time -/

section Reflect

variable {I : Type*}

/-- A time of nonnegative time read in `[0,T]`, frozen after `T`. -/
def horizonPoint (T t : ℝ≥0) : HorizonTime (T : ℝ) :=
  ⟨(min t T : ℝ≥0), NNReal.coe_nonneg _, by exact_mod_cast min_le_right t T⟩

theorem continuous_horizonPoint (T : ℝ≥0) : Continuous (horizonPoint T) :=
  Continuous.subtype_mk (NNReal.continuous_coe.comp (continuous_id.min continuous_const)) _

/-- A continuous path on nonnegative time, restricted to `[0,T]`. -/
def toHorizon (T : ℝ≥0) (p : ℝ≥0 → I → ℝ) (hp : Continuous p) :
    C(HorizonTime (T : ℝ), I → ℝ) :=
  ⟨fun s ↦ p (Real.toNNReal s), hp.comp (continuous_real_toNNReal.comp continuous_subtype_val)⟩

theorem toHorizon_horizonPoint (T : ℝ≥0) (p : ℝ≥0 → I → ℝ) (hp : Continuous p) (t : ℝ≥0) :
    toHorizon T p hp (horizonPoint T t) = p (min t T) := by
  change p (Real.toNNReal ((min t T : ℝ≥0) : ℝ)) = p (min t T)
  rw [Real.toNNReal_coe]

/-- **A reflection of paths**: on continuous vector paths over every finite horizon, a map that is
causal and Lipschitz in the sup norm with constant `lip`, and fixes the zero path. The zero-floor
product reflection is one (`PathReflection.floor`, constant two); reflection at declared floors
and caps is another (`Boundary.pathReflection`, `IntervalReflection`). -/
structure PathReflection (I : Type*) [Fintype I] where
  map : ∀ {H : ℝ}, C(HorizonTime H, I → ℝ) → C(HorizonTime H, I → ℝ)
  lip : ℝ≥0
  error : ∀ {H : ℝ} (f g : C(HorizonTime H, I → ℝ)) (t : HorizonTime H) {δ : ℝ}, 0 ≤ δ →
    (∀ s, s ≤ t → ‖f s - g s‖ ≤ δ) → ‖map f t - map g t‖ ≤ lip * δ
  map_zero : ∀ {H : ℝ}, map (0 : C(HorizonTime H, I → ℝ)) = 0

/-- **The zero-floor product reflection** at the coordinates marked by `reflect`, with constant
two. -/
def PathReflection.floor [Fintype I] (reflect : I → Bool) : PathReflection I where
  map := productReflection reflect
  lip := 2
  error f g t _ hd h := by
    simpa using productReflection_error reflect f g t hd h
  map_zero := productReflection_zero reflect

variable [Fintype I]

open Classical in
/-- **The reflected path**: a reflection of a continuous path restricted to `[0,T]`, read on
nonnegative time and frozen after `T`; the zero path when the input is not continuous. -/
def reflectPath (R : PathReflection I) (T : ℝ≥0) (p : ℝ≥0 → I → ℝ) : ℝ≥0 → I → ℝ :=
  if hp : Continuous p then fun t ↦ R.map (toHorizon T p hp) (horizonPoint T t) else 0

theorem reflectPath_of_continuous (R : PathReflection I) (T : ℝ≥0) {p : ℝ≥0 → I → ℝ}
    (hp : Continuous p) (t : ℝ≥0) :
    reflectPath R T p t = R.map (toHorizon T p hp) (horizonPoint T t) := by
  simp [reflectPath, hp]

/-- The reflected path is continuous, whatever its input. -/
theorem continuous_reflectPath (R : PathReflection I) (T : ℝ≥0) (p : ℝ≥0 → I → ℝ) :
    Continuous (reflectPath R T p) := by
  by_cases hp : Continuous p
  · have h : reflectPath R T p = fun t ↦ R.map (toHorizon T p hp) (horizonPoint T t) :=
      funext (reflectPath_of_continuous R T hp)
    rw [h]
    exact (R.map (toHorizon T p hp)).continuous.comp (continuous_horizonPoint T)
  · simp only [reflectPath, hp, ↓reduceDIte]
    exact continuous_const

/-- The reflected path is frozen after `T`. -/
theorem reflectPath_min (R : PathReflection I) (T : ℝ≥0) (p : ℝ≥0 → I → ℝ) (t : ℝ≥0) :
    reflectPath R T p (min t T) = reflectPath R T p t := by
  by_cases hp : Continuous p
  · rw [reflectPath_of_continuous R T hp, reflectPath_of_continuous R T hp]
    congr 1
    simp [horizonPoint]
  · simp [reflectPath, hp]

/-- **The reflection is Lipschitz and causal**: if two continuous inputs differ by at most `δ` up
to `t`, their reflected paths differ by at most `lip · δ` at `t`. -/
theorem reflectPath_error (R : PathReflection I) (T : ℝ≥0) {p q : ℝ≥0 → I → ℝ}
    (hp : Continuous p) (hq : Continuous q) (t : ℝ≥0) {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ s ≤ t, ‖p s - q s‖ ≤ δ) :
    ‖reflectPath R T p t - reflectPath R T q t‖ ≤ R.lip * δ := by
  rw [reflectPath_of_continuous R T hp, reflectPath_of_continuous R T hq]
  refine R.error _ _ _ hd fun s hs ↦ ?_
  simp only [toHorizon, ContinuousMap.coe_mk]
  refine h _ ?_
  have hs' : (s : ℝ) ≤ (min t T : ℝ≥0) := hs
  have h1 : Real.toNNReal s ≤ min t T := Real.toNNReal_le_iff_le_coe.mpr hs'
  exact h1.trans (min_le_left t T)

/-- The reflected path of a continuous input that stays within `δ` up to `t` is within
`lip · δ` at `t`. -/
theorem reflectPath_norm_le (R : PathReflection I) (T : ℝ≥0) {p : ℝ≥0 → I → ℝ}
    (hp : Continuous p) (t : ℝ≥0) {δ : ℝ} (hd : 0 ≤ δ) (h : ∀ s ≤ t, ‖p s‖ ≤ δ) :
    ‖reflectPath R T p t‖ ≤ R.lip * δ := by
  have h0 : reflectPath R T (0 : ℝ≥0 → I → ℝ) t = 0 := by
    rw [reflectPath_of_continuous R T (continuous_zero : Continuous (0 : ℝ≥0 → I → ℝ))]
    have hz : toHorizon T (0 : ℝ≥0 → I → ℝ) continuous_zero = 0 := by ext; rfl
    rw [hz, R.map_zero]
    rfl
  have := reflectPath_error R T hp (continuous_zero : Continuous (0 : ℝ≥0 → I → ℝ)) t hd
    (fun s hs ↦ by simpa using h s hs)
  rwa [h0, sub_zero] at this

/-- A reflection is continuous on the continuous paths of a horizon. -/
theorem continuous_map_eval (R : PathReflection I) (T : ℝ≥0) (u : HorizonTime (T : ℝ)) :
    Continuous fun F : C(HorizonTime (T : ℝ), I → ℝ) ↦ R.map F u := by
  refine continuous_iff_continuousAt.mpr fun F ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / (R.lip + 1), by positivity, fun G hG ↦ ?_⟩
  have h := R.error G F u dist_nonneg fun s _ ↦ by
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist s
  rw [dist_eq_norm]
  refine h.trans_lt ?_
  have hl : (R.lip : ℝ) * dist G F ≤ (R.lip + 1) * dist G F :=
    mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  refine hl.trans_lt ?_
  rwa [lt_div_iff₀ (by positivity), mul_comm] at hG

/-- **The reflection of an adapted process is adapted**, when its paths are continuous almost surely
and every null set is known at time `0`: at each time the reflected path reads the input only up
to that time, through a map continuous on paths. -/
theorem stronglyAdapted_reflectPath {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (R : PathReflection I) (T : ℝ≥0) {U : ℝ≥0 → Ω → I → ℝ} (hU : StronglyAdapted ℱ U)
    (hcont : ∀ᵐ ω ∂μ, Continuous fun s ↦ U s ω) :
    StronglyAdapted ℱ fun t ω ↦ reflectPath R T (fun s ↦ U s ω) t := by
  classical
  intro t
  set G := {ω | Continuous fun s ↦ U s ω}
  have hG : MeasurableSet[ℱ t] G := by
    have h0 : MeasurableSet[ℱ 0] Gᶜ := hnull _ (ae_iff.mp hcont)
    exact ℱ.mono zero_le _ h0.of_compl
  set u := min t T
  -- the input stopped at `t ∧ T`, as a continuous path on the horizon
  have hcs : ∀ ω ∈ G, Continuous fun s ↦ U (min s u) ω := fun ω hω ↦
    (show Continuous fun s ↦ U s ω from hω).comp (continuous_id.min continuous_const)
  set V : Ω → C(HorizonTime (T : ℝ), I → ℝ) := fun ω ↦
    if hω : ω ∈ G then toHorizon T (fun s ↦ U (min s u) ω) (hcs ω hω) else 0
  have hV : Measurable[ℱ t] V := by
    let : MeasurableSpace Ω := ℱ t
    refine ContinuousMap.measurable_iff_eval.mpr fun r ↦ ?_
    have hm : Measurable fun ω ↦ U (min (Real.toNNReal r) u) ω :=
      ((hU _).mono (ℱ.mono ((min_le_right _ _).trans (min_le_left t T)))).measurable
    have he : (fun ω ↦ V ω r) = G.piecewise (fun ω ↦ U (min (Real.toNNReal r) u) ω) 0 := by
      funext ω
      by_cases hω : ω ∈ G
      · simp [V, hω, toHorizon]
      · simp [V, hω]
    rw [he]
    exact hm.piecewise hG measurable_const
  have heq : (fun ω ↦ reflectPath R T (fun s ↦ U s ω) t)
      = G.piecewise (fun ω ↦ R.map (V ω) (horizonPoint T t)) 0 := by
    funext ω
    by_cases hω : ω ∈ G
    · rw [Set.piecewise_eq_of_mem _ _ _ hω, reflectPath_of_continuous R T hω]
      have h0 := R.error (toHorizon T (fun s ↦ U s ω) hω) (V ω) (horizonPoint T t) le_rfl
        fun s hs ↦ by
          have hs' : Real.toNNReal s ≤ u := Real.toNNReal_le_iff_le_coe.mpr hs
          simp [V, hω, toHorizon, min_eq_left hs']
      rw [mul_zero] at h0
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
    · rw [Set.piecewise_eq_of_notMem _ _ _ hω]
      simp only [reflectPath, show ¬ Continuous fun s ↦ U s ω from hω, ↓reduceDIte]
      rfl
  change StronglyMeasurable[ℱ t] (fun ω ↦ reflectPath R T (fun s ↦ U s ω) t)
  rw [heq]
  let : MeasurableSpace Ω := ℱ t
  exact (((continuous_map_eval R T _).measurable.comp hV).piecewise hG
    measurable_const).stronglyMeasurable

end Reflect


/-! ### The drift path -/

section Drift

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}

open MathFin.ItoIntegralL2 (timeMeasure timeMeasure_singleton)

/-- Clamping time at `t` is measurable from the product of the Borel sets and the information at
`t` to the predictable σ-algebra: a predictable function read up to `t` is known at `t`. -/
theorem measurable_clampTime (ℱ : Filtration ℝ≥0 mΩ) (t : ℝ≥0) :
    @Measurable (ℝ≥0 × Ω) (ℝ≥0 × Ω) (@Prod.instMeasurableSpace ℝ≥0 Ω _ (ℱ t)) ℱ.predictable
      (fun z ↦ (min z.1 t, z.2)) := by
  let : MeasurableSpace Ω := ℱ t
  refine measurable_generateFrom ?_
  rintro S (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
  · have hpre : (fun z : ℝ≥0 × Ω ↦ (min z.1 t, z.2)) ⁻¹' ({⊥} ×ˢ A)
        = {s : ℝ≥0 | min s t = 0} ×ˢ A := by
      ext ⟨s, ω⟩
      simp
    rw [hpre]
    exact (measurableSet_eq_fun (by fun_prop) measurable_const).prod (ℱ.mono bot_le A hA)
  · by_cases hit : i < t
    · have hpre : (fun z : ℝ≥0 × Ω ↦ (min z.1 t, z.2)) ⁻¹' (Set.Ioi i ×ˢ A)
          = Set.Ioi i ×ˢ A := by
        ext ⟨s, ω⟩
        simp [lt_min_iff, hit]
      rw [hpre]
      exact measurableSet_Ioi.prod (ℱ.mono hit.le A hA)
    · have hpre : (fun z : ℝ≥0 × Ω ↦ (min z.1 t, z.2)) ⁻¹' (Set.Ioi i ×ˢ A) = ∅ := by
        ext ⟨s, ω⟩
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, lt_min_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨_, h⟩ _
        exact hit h
      rw [hpre]
      exact MeasurableSet.empty

/-- The drift path `∫_{(0, t ∧ T]} β(s, ω) ds`. -/
def driftPath [NormedAddCommGroup I] [NormedSpace ℝ I] (β : ℝ≥0 × Ω → I) (T t : ℝ≥0) (ω : Ω) : I :=
  ∫ s in Set.Ioc 0 (min t T), β (s, ω) ∂timeMeasure

/-- **The drift path of a predictable rate is adapted.** -/
theorem stronglyAdapted_driftPath [NormedAddCommGroup I] [NormedSpace ℝ I] {β : ℝ≥0 × Ω → I}
    (hβ : StronglyMeasurable[ℱ.predictable] β) (T : ℝ≥0) :
    StronglyAdapted ℱ (driftPath β T) := by
  intro t
  have hcomp : StronglyMeasurable[@Prod.instMeasurableSpace ℝ≥0 Ω _ (ℱ t)]
      (fun z : ℝ≥0 × Ω ↦ β (min z.1 t, z.2)) := hβ.comp_measurable (measurable_clampTime ℱ t)
  have heq : driftPath β T t
      = fun ω ↦ ∫ s, β (min s t, ω) ∂(timeMeasure.restrict (Set.Ioc 0 (min t T))) := by
    funext ω
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp only [min_eq_left (hs.2.trans (min_le_left t T))]
  rw [heq]
  let : MeasurableSpace Ω := ℱ t
  exact hcomp.integral_prod_left

omit mΩ in
/-- **The drift path is continuous** wherever the rate is integrable over `(0,T]`. -/
theorem continuous_driftPath [NormedAddCommGroup I] [NormedSpace ℝ I] {β : ℝ≥0 × Ω → I}
    (T : ℝ≥0) {ω : Ω} (hβ : IntegrableOn (fun s ↦ β (s, ω)) (Set.Ioc 0 T) timeMeasure) :
    Continuous fun t ↦ driftPath β T t ω := by
  have heq : (fun t ↦ driftPath β T t ω) = fun t ↦
      ∫ s in Set.Ioc 0 T, (Set.Iic t).indicator (fun s ↦ β (s, ω)) s ∂timeMeasure := by
    funext t
    rw [driftPath, ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    congr 1
    funext s
    by_cases h1 : s ∈ Set.Ioc 0 T <;> by_cases h2 : s ≤ t
    · have h3 : s ∈ Set.Ioc 0 (min t T) := ⟨h1.1, le_min h2 h1.2⟩
      rw [Set.indicator_of_mem h3, Set.indicator_of_mem h1,
        Set.indicator_of_mem (Set.mem_Iic.mpr h2)]
    · have h3 : s ∉ Set.Ioc 0 (min t T) := fun h ↦ h2 (h.2.trans (min_le_left t T))
      rw [Set.indicator_of_notMem h3, Set.indicator_of_mem h1,
        Set.indicator_of_notMem (fun h ↦ h2 (Set.mem_Iic.mp h))]
    · have h3 : s ∉ Set.Ioc 0 (min t T) :=
        fun h ↦ h1 ⟨h.1, h.2.trans (min_le_right t T)⟩
      rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem h1]
    · have h3 : s ∉ Set.Ioc 0 (min t T) := fun h ↦ h2 (h.2.trans (min_le_left t T))
      rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem h1]
  rw [heq]
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  refine continuousAt_of_dominated (bound := fun s ↦ ‖β (s, ω)‖)
    (Eventually.of_forall fun t ↦ hβ.aestronglyMeasurable.indicator measurableSet_Iic)
    (Eventually.of_forall fun t ↦ Eventually.of_forall fun s ↦ norm_indicator_le_norm_self _ _)
    hβ.norm ?_
  have hnull : ∀ᵐ s ∂(timeMeasure.restrict (Set.Ioc 0 T)), s ≠ t₀ := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simpa using timeMeasure_singleton t₀
  filter_upwards [hnull] with s hs
  rcases lt_or_gt_of_ne hs with h | h
  · refine (continuousAt_const (y := β (s, ω))).congr ?_
    filter_upwards [Ioi_mem_nhds h] with t ht
    rw [Set.indicator_of_mem (Set.mem_Iic.mpr (le_of_lt ht))]
  · refine (continuousAt_const (y := (0 : I))).congr ?_
    filter_upwards [Iio_mem_nhds h] with t ht
    rw [Set.indicator_of_notMem (fun hst ↦ absurd (Set.mem_Iic.mp hst) (not_le.mpr ht))]

omit mΩ in
/-- The drift path is at most the integral of the rate's size. -/
theorem enorm_driftPath_le [NormedAddCommGroup I] [NormedSpace ℝ I] (β : ℝ≥0 × Ω → I)
    (T t : ℝ≥0) (ω : Ω) :
    ‖driftPath β T t ω‖ₑ ≤ ∫⁻ s in Set.Ioc 0 (min t T), ‖β (s, ω)‖ₑ ∂timeMeasure :=
  enorm_integral_le_lintegral_enorm _

omit mΩ in
/-- Two drift paths differ by at most the integral of the size of the difference of the rates,
where both rates are integrable. -/
theorem enorm_driftPath_sub_le [NormedAddCommGroup I] [NormedSpace ℝ I] {β β' : ℝ≥0 × Ω → I}
    (T t : ℝ≥0) {ω : Ω} (hβ : IntegrableOn (fun s ↦ β (s, ω)) (Set.Ioc 0 T) timeMeasure)
    (hβ' : IntegrableOn (fun s ↦ β' (s, ω)) (Set.Ioc 0 T) timeMeasure) :
    ‖driftPath β T t ω - driftPath β' T t ω‖ₑ
      ≤ ∫⁻ s in Set.Ioc 0 (min t T), ‖β (s, ω) - β' (s, ω)‖ₑ ∂timeMeasure := by
  have hsub : Set.Ioc 0 (min t T) ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right (min_le_right t T)
  rw [driftPath, driftPath, ← integral_sub (hβ.mono_set hsub) (hβ'.mono_set hsub)]
  exact enorm_integral_le_lintegral_enorm _

/-- **A coefficient predictable in `(s, ω)` and continuous in the state, composed with a predictable
state, is predictable.** -/
theorem stronglyMeasurable_coeff_comp {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace.MetrizableSpace E] [MeasurableSpace E] [SecondCountableTopology E]
    [OpensMeasurableSpace E] [TopologicalSpace F] [TopologicalSpace.PseudoMetrizableSpace F]
    {c : ℝ≥0 × Ω → E → F} (hmeas : ∀ x, StronglyMeasurable[ℱ.predictable] fun z ↦ c z x)
    (hcont : ∀ z, Continuous (c z)) {X : ℝ≥0 × Ω → E}
    (hX : Measurable[ℱ.predictable] X) :
    StronglyMeasurable[ℱ.predictable] fun z ↦ c z (X z) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hu := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun x z ↦ c z x) (fun z ↦ hcont z) hmeas
  exact hu.comp_measurable (hX.prodMk measurable_id)

end Drift

end
end MindFormal
