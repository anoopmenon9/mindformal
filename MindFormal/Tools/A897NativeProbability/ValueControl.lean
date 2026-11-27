import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod
import MindFormal.Tools.A695LearningValue.ProgressiveChangePrice
import MindFormal.Tools.A695LearningValue.BrownianPathBall
import MindFormal.Tools.A617Settling.PathDensity
set_option linter.style.header false

/-! Joint independence, not pairwise independence, gives the product ground
used when freezing the entire nonvalue primitive environment. No conditional
probability kernel or standard Borel structure on that environment is needed.
These lemmas do not supply a native output support event. -/

namespace MindFormal.A897NativeProbability
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

variable {Ω E V : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace V]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The value path vector is independent of the *combined* other primitives.
The environment can itself be a product, or an arbitrary measurable space. -/
theorem joint_value_product {env : Ω → E} {value : Ω → V}
    (he : Measurable env) (hv : Measurable value) (hi : IndepFun env value μ)
    {Q : Measure V} (hlaw : μ.map value = Q) :
    μ.map (fun ω ↦ (env ω, value ω)) = (μ.map env).prod Q := by
  rw [hi.map_prod_eq_prod_map_map he.aemeasurable hv.aemeasurable, hlaw]

/-- Freezing the jointly generated environment preserves the full value
law. This is an integral over sections, with no regular conditional law. -/
theorem joint_value_event {env : Ω → E} {value : Ω → V}
    (he : Measurable env) (hv : Measurable value) (hi : IndepFun env value μ)
    {Q : Measure V} [SFinite Q] (hlaw : μ.map value = Q)
    {S : Set (E × V)} (hS : MeasurableSet S) :
    μ {ω | (env ω, value ω) ∈ S} =
      ∫⁻ e, Q {v | (e, v) ∈ S} ∂μ.map env := by
  change μ ((fun ω ↦ (env ω, value ω)) ⁻¹' S) = _
  rw [← Measure.map_apply (he.prodMk hv) hS,
    joint_value_product he hv hi hlaw, Measure.prod_apply hS]
  rfl

/-- Strictly positive almost-everywhere sections have positive product mass.
The lower bound need not be uniform over environments. -/
theorem positive_joint_value_event {env : Ω → E} {value : Ω → V}
    (he : Measurable env) (hv : Measurable value) (hi : IndepFun env value μ)
    {Q : Measure V} [SFinite Q] (hlaw : μ.map value = Q)
    {S : Set (E × V)} (hS : MeasurableSet S)
    (hpos : ∀ᵐ e ∂μ.map env, 0 < Q {v | (e, v) ∈ S}) :
    0 < μ {ω | (env ω, value ω) ∈ S} := by
  have : IsProbabilityMeasure (μ.map env) := ⟨by
    rw [Measure.map_apply he MeasurableSet.univ]
    simp⟩
  rw [joint_value_event he hv hi hlaw hS]
  by_contra hn
  have hz : (∫⁻ e, Q {v | (e, v) ∈ S} ∂μ.map env) = 0 :=
    le_antisymm (le_of_not_gt hn) bot_le
  have ha := (lintegral_eq_zero_iff (measurable_measure_prodMk_left hS)).mp hz
  obtain ⟨e, hp, hz⟩ := (hpos.and ha).exists
  exact (ne_of_gt hp) hz

omit [IsProbabilityMeasure μ] in
/-- A positive event covered almost surely by countably many localization
levels survives some finite level. No common deterministic bound is required. -/
theorem positive_finite_localization {S : Set Ω} (hS : 0 < μ S)
    (C : ℕ → Set Ω) (hcover : ∀ᵐ ω ∂μ, ω ∈ S → ∃ k, ω ∈ C k) :
    ∃ k, 0 < μ (S ∩ C k) := by
  by_contra hn
  have hz : ∀ k, μ (S ∩ C k) = 0 := by
    intro k
    exact le_antisymm (le_of_not_gt (fun hk ↦ hn ⟨k, hk⟩)) bot_le
  have hu : μ (⋃ k, S ∩ C k) = 0 := measure_iUnion_null hz
  have he : S =ᵐ[μ] ⋃ k, S ∩ C k := by
    filter_upwards [hcover] with ω hω
    apply propext
    simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun hs ↦ let ⟨k, hk⟩ := hω hs; ⟨k, hs, hk⟩, fun ⟨_, hs, _⟩ ↦ hs⟩
  exact (ne_of_gt hS) ((measure_congr he).trans hu)

omit [IsProbabilityMeasure μ] in
/-- Equivalence transfers positivity in both directions, including the
bounded stopped Brownian changes supplied by the installed Girsanov tool. -/
theorem positive_of_equivalent {ν : Measure Ω} (hνμ : ν ≪ μ) {S : Set Ω}
    (hS : 0 < ν S) : 0 < μ S := by
  exact pos_iff_ne_zero.mpr fun hz ↦ (ne_of_gt hS) (hνμ hz)

section Wiener
open DeterministicBrownianShift.Joint
variable {J : Type*} [Fintype J] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
  {B : J → ℝ≥0 → Ω → ℝ}

omit [Fintype J] [IsProbabilityMeasure μ] in
/-- Independence of the whole primitive value vector passes to its joint
continuous-path version. The environment is one combined random element. -/
theorem value_paths_environment_indep [Finite J] (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    {env : Ω → E} (hi : IndepFun env (fun ω j t ↦ B j t ω) μ) :
    IndepFun env (sourcePaths hB H) μ := by
  have hi' : IndepFun env (fun ω j t ↦ continuousSource hB j t ω) μ := by
    apply hi.congr (.of_forall fun _ ↦ rfl)
    filter_upwards [common_source_version hB] with ω hω
    exact funext fun j ↦ funext fun t ↦ (hω j t).symm
  rw [IndepFun_iff_Indep] at hi' ⊢
  apply indep_of_indep_of_le_right hi'
  let X := fun ω j t ↦ continuousSource hB j t ω
  change MeasurableSpace.comap (sourcePaths hB H) inferInstance ≤
    MeasurableSpace.comap X inferInstance
  let : MeasurableSpace Ω := MeasurableSpace.comap X inferInstance
  apply Measurable.comap_le
  apply Measurable.of_eval
  intro j
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable fun ω ↦ X ω j (t : ℝ≥0)
  exact (measurable_pi_apply (t : ℝ≥0)).comp
    ((measurable_pi_apply j).comp (comap_measurable X))

omit [IsProbabilityMeasure μ] in
/-- Every joint value-Wiener ball about a continuous zero-start control
has positive mass. This is the installed Brownian tube theorem, applied to
all coordinates together, not a supplied native success probability. -/
theorem value_wiener_ball_positive (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (w : J → C(Icc (0 : ℝ≥0) H, ℝ))
    (hw : ∀ j, w j ⟨0, bot_le, bot_le⟩ = 0) {ε : ℝ} (hε : 0 < ε) :
    0 < μ {ω | ‖sourcePaths hB H ω - w‖ < ε} := by
  let A := fun j ↦ {ω | ‖sourcePaths hB H ω j - w j‖ < ε}
  have hA : ∀ j, MeasurableSet[MeasurableSpace.comap
      (fun ω ↦ sourcePaths hB H ω j) inferInstance] (A j) := fun j ↦
    (isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const).measurableSet.preimage
      (Measurable.of_comap_le le_rfl)
  have he : {ω | ‖sourcePaths hB H ω - w‖ < ε} = ⋂ j, A j := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, pi_norm_lt_iff hε, Pi.sub_apply, A]
  rw [he, (A617Settling.sourcePaths_independent hB H).meas_iInter hA]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  have hp := A695LearningValue.brownian_path_ball_pos hB H j (w j) (hw j) hε
  simpa only [Metric.mem_ball, dist_eq_norm, A] using hp.ne'

omit [Fintype J] in
/-- The corrected joint-independence premise gives the full frozen
environment/value-Wiener product law without a conditional kernel. -/
theorem value_wiener_product [Finite J] (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    {env : Ω → E} (he : Measurable env)
    (hi : IndepFun env (fun ω j t ↦ B j t ω) μ) :
    μ.map (fun ω ↦ (env ω, sourcePaths hB H ω)) =
      (μ.map env).prod (μ.map (sourcePaths hB H)) :=
  joint_value_product he (sourcePaths_measurable hB H)
    (value_paths_environment_indep hB H hi) rfl

/-- Random strict margins and random control centers may depend on the
entire combined nonvalue environment. No uniform positive radius is needed.
This proves a Wiener tube, not yet a native output word or silence event. -/
theorem frozen_value_tube_positive (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    {env : Ω → E} (he : Measurable env)
    (hi : IndepFun env (fun ω j t ↦ B j t ω) μ)
    (w : E → J → C(Icc (0 : ℝ≥0) H, ℝ)) (hw : Measurable w)
    (hw0 : ∀ᵐ e ∂μ.map env, ∀ j, w e j ⟨0, bot_le, bot_le⟩ = 0)
    (ε : E → ℝ) (hε : Measurable ε) (hε0 : ∀ᵐ e ∂μ.map env, 0 < ε e) :
    0 < μ {ω | ‖sourcePaths hB H ω - w (env ω)‖ < ε (env ω)} := by
  let Q := μ.map (sourcePaths hB H)
  have : IsProbabilityMeasure Q := ⟨by
    rw [Measure.map_apply (sourcePaths_measurable hB H) MeasurableSet.univ]
    simp⟩
  let S : Set (E × (J → C(Icc (0 : ℝ≥0) H, ℝ))) :=
    {p | ‖p.2 - w p.1‖ < ε p.1}
  have hS : MeasurableSet S :=
    measurableSet_lt (measurable_snd.sub (hw.comp measurable_fst)).norm
      (hε.comp measurable_fst)
  have hp : ∀ᵐ e ∂μ.map env, 0 < Q {v | (e, v) ∈ S} := by
    filter_upwards [hw0, hε0] with e h0 hpos
    change 0 < (μ.map (sourcePaths hB H)) {v | ‖v - w e‖ < ε e}
    have hball : MeasurableSet {v : J → C(Icc (0 : ℝ≥0) H, ℝ) |
        ‖v - w e‖ < ε e} :=
      measurableSet_lt (measurable_id.sub_const (w e)).norm measurable_const
    rw [Measure.map_apply (sourcePaths_measurable hB H) hball]
    exact value_wiener_ball_positive hB H (w e) h0 hpos
  exact positive_joint_value_event he (sourcePaths_measurable hB H)
    (value_paths_environment_indep hB H hi) (Q := Q) rfl hS hp

end Wiener

end
end MindFormal.A897NativeProbability
