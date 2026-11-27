import MindFormal.Run.A617Judgment.FloorSupport
import MindFormal.Run.GroupsWorld.FiniteAdmission
import MindFormal.Tools.GroupsWorld.InitialRowAgreement
import MindFormal.Tools.GroupsWorld.RowLinearity
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! A constructed native group continuation is a complete native experiment.

For any primitive group (any members, admissions, entering state of any size, both remaining
releases and live pulses, any causal world) whose received input is bounded on each finite
horizon, the constructed continuation with its regulator satisfies the original stopped native
equations on countably many windows covering all time (`equations`), the normal floor push and
the causal receipts: it is a `CompleteExperiment` (`complete`). The entering state enters by its
level bands known at time zero; on each band the installed cutoff solution of that level gives
the stopped equation, and the band rows are pasted on the original ground. -/

namespace MindFormal.A784CutWellPosed.Builder
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld A617Judgment
open scoped NNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {G : PrimitiveGroup μ ℱ A N n V Λ J}
  {r : PrimitiveGroup.NativeContinuation G hB}

abbrev input (L : r.Regulator) (p : ℕ) (a : A) (k : ℕ) :=
  ((L.equation a).finite k).bounded p
abbrev localRun (L : r.Regulator) (p U : ℕ) (a : A) (k : ℕ) :=
  (input L p a k).bounded U
abbrev localPush (L : r.Regulator) (p U : ℕ) (a : A) (k : ℕ) :=
  (((L.normal a).finite k).bounded p).bounded U
abbrev cutoff (L : r.Regulator) (p U : ℕ) (a : A) (k : ℕ) :=
  (localRun L p U a k).cutoffs k
abbrev solution (L : r.Regulator) (p U : ℕ) (a : A) (k : ℕ) :=
  (localRun L p U a k).solves k

/-- The band of a member's entering state at level `p`, known at time zero. -/
def band (G : PrimitiveGroup μ ℱ A N n V Λ J) (a : A) (p : ℕ) : Set Ω :=
  {ω | startLevel (G.start a) ω = p}

omit [Countable J] [IsProbabilityMeasure μ] in
theorem band_measurable (a : A) (p : ℕ) : MeasurableSet[ℱ 0] (band G a p) :=
  startLevel_measurable (G.start_measurable a) (measurableSet_singleton p)

variable (L : r.Regulator)

theorem bounded_identifies (p U : ℕ) (a : A) (k : ℕ)
    (hu : ∀ t ≤ (k : ℝ≥0), ∀ ω, ‖r.rawInput t ω a‖ ≤ (U : ℝ≥0)) :
    ∀ᵐ ω ∂μ, ω ∈ band G a p → ∀ t ≤ (k : ℝ≥0),
      L.observed.path a t ω = (localRun L p U a k).path t ω ∧
      L.observed.push a t ω = (localPush L p U a k).path t ω := by
  have hp := progressive_group_apply r.rawInput_progressive a
  filter_upwards [L.identifies, (L.equation a).identifies, (L.normal a).identifies,
    (input L p a k).identifies, (((L.normal a).finite k).bounded p).identifies]
    with ω he hs hk hi hki hlevel t ht
  have hocc := le_occupationStop_of_bound hp U ω (H := (k : ℝ≥0))
    (fun t ht ↦ hu t ht ω)
  have hlevel' : startLevel (G.start a) ω = p := hlevel
  constructor
  · change r.path a t ω = _
    rw [← he a t, hs k t ht, ((L.equation a).finite k).identifies ω t, hlevel']
    exact hi U t ((WithTop.coe_le_coe.mpr ht).trans hocc)
  · change (L.normal a).path t ω = _
    rw [hk k t ht, ((L.normal a).finite k).identifies ω t, hlevel']
    exact hki U t ((WithTop.coe_le_coe.mpr ht).trans hocc)

theorem cutoff_identifies (p U : ℕ) (a : A) (k : ℕ)
    (hu : ∀ t ≤ (k : ℝ≥0), ∀ ω, ‖r.rawInput t ω a‖ ≤ (U : ℝ≥0)) :
    ∀ᵐ ω ∂μ, ω ∈ band G a p → ∀ t ≤ (k : ℝ≥0),
      (t : WithTop ℝ≥0) ≤ exitTime (cutoff L p U a k) k ω →
        L.observed.path a t ω = cutoff L p U a k t ω ∧
        L.observed.push a t ω = (solution L p U a k).regulator t ω := by
  filter_upwards [bounded_identifies L p U a k hu, (localRun L p U a k).identifies,
    (localPush L p U a k).identifies] with ω he hx hk hb t ht hτ
  exact ⟨((he hb) t ht).1.trans (hx k t hτ), ((he hb) t ht).2.trans (hk k t hτ)⟩

/-- Window `k`: up to the first exit of every member's path from the ball of radius `k`,
and at most `k`. -/
def time (k : ℕ) (ω : Ω) : ℝ≥0 :=
  stopTime (⨅ a, exitTime (L.observed.path a) k ω) k

theorem time_le_cutoff (p U : ℕ) (a : A) (k : ℕ)
    (hu : ∀ t ≤ (k : ℝ≥0), ∀ ω, ‖r.rawInput t ω a‖ ≤ (U : ℝ≥0)) :
    ∀ᵐ ω ∂μ, ω ∈ band G a p →
      (time L k ω : WithTop ℝ≥0) ≤ exitTime (cutoff L p U a k) k ω := by
  filter_upwards [cutoff_identifies L p U a k hu] with ω he hb
  have hi := bounded_exit_le_of_agrees (L.observed.continuous a ω)
    ((solution L p U a k).1 ω) (fun t ht hτ ↦ (he hb t ht hτ).1)
  apply le_trans ?_ hi
  rw [time, coe_stopTime, coe_stopTime]
  exact min_le_min le_rfl (iInf_le _ a)

variable [ℱ.IsRightContinuous]

theorem stopping (k : ℕ) : IsStoppingTime ℱ (fun ω ↦ (time L k ω : WithTop ℝ≥0)) :=
  isStoppingTime_stopTime
    (IsStoppingTime.iInf fun a ↦
      isStoppingTime_exitTime (L.observed.adapted a) (L.observed.continuous a) k) k

abbrev bandDrift (p U : ℕ) (a : A) (k : ℕ) :=
  CutoffEquation.drift (solution L p U a k) (fun ω ↦ (time L k ω : WithTop ℝ≥0))
abbrev bandRows (p U : ℕ) (a : A) (k : ℕ) :=
  CutoffEquation.rows (solution L p U a k) (stopping L k)

theorem band_equation (p U : ℕ) (a : A) (k : ℕ)
    (hu : ∀ t ≤ (k : ℝ≥0), ∀ ω, ‖r.rawInput t ω a‖ ≤ (U : ℝ≥0)) :
    ∀ᵐ ω ∂μ, ω ∈ band G a p → ∀ t : ℝ≥0, t ≤ k →
      L.observed.path a (min t (time L k ω)) ω = L.observed.path a 0 ω +
        driftPath (bandDrift L p U a k) k t ω + L.observed.push a (min t (time L k ω)) ω +
        fun i ↦ rowCont hB k (bandRows L p U a k i) t ω := by
  filter_upwards [CutoffEquation.equation (solution L p U a k) (stopping L k),
    cutoff_identifies L p U a k hu, time_le_cutoff L p U a k hu, r.initial]
    with ω he hi hτ h0 hb t ht
  have htk : min t (time L k ω) ≤ (k : ℝ≥0) := (min_le_left _ _).trans ht
  have hte : ((min t (time L k ω) : ℝ≥0) : WithTop ℝ≥0) ≤
      exitTime (cutoff L p U a k) k ω :=
    (WithTop.coe_le_coe.mpr (min_le_right _ _)).trans (hτ hb)
  have h := he t ht
  have hst : stopTime (time L k ω : WithTop ℝ≥0) t = min t (time L k ω) := by
    rw [stopTime, ← WithTop.coe_min]
    rfl
  rw [hst] at h
  have hlevel : startLevel (G.start a) ω = p := hb
  have hstart : clampBox (p : ℝ≥0) (G.start a ω) = L.observed.path a 0 ω := by
    change clampBox (p : ℝ≥0) (G.start a ω) = r.path a 0 ω
    rw [h0 a, ← hlevel]
    exact startLevel_identifies (G.start a) ω
  have hi1 := (hi hb _ htk hte).1
  change L.observed.path a (min t (time L k ω)) ω =
    (localRun L p U a k).cutoffs k (min t (time L k ω)) ω at hi1
  rw [← hi1, ← (hi hb _ htk hte).2] at h
  simpa only [hstart] using h

theorem band_coefficients (p U : ℕ) (a : A) (k : ℕ)
    (hu : ∀ t ≤ (k : ℝ≥0), ∀ ω, ‖r.rawInput t ω a‖ ≤ (U : ℝ≥0)) :
    ∀ᵐ ω ∂μ, ω ∈ band G a p →
    ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 (k : ℝ≥0))),
      bandDrift L p U a k (t, ω) = (if t ≤ time L k ω then
        assembledDrift (G.member a).drift (r.rawInput t ω a) (r.rawMode t ω a)
          (L.observed.path a t ω) else 0) ∧
      ∀ i j, bandRows L p U a k i j (t, ω) = (if t ≤ time L k ω then
        (G.member a).amplitude
          (L.observed.path a t ω, r.rawInput t ω a, r.rawMode t ω a) i j else 0) := by
  have hup := progressive_group_apply r.rawInput_progressive a
  have hqp := progressive_group_apply r.rawMode_progressive a
  have huc : ∀ t ω, ‖clampBox (U : ℝ≥0) (r.rawInput t ω a)‖ ≤ (U : ℝ≥0) :=
    fun _ _ ↦ mem_closedBall_zero_iff.mp (clampBox_mem _ _)
  have hqb : ∀ t ω, ‖r.rawMode t ω a‖ ≤ (1 : ℝ≥0) :=
    fun t ω ↦ binary_mode_norm (r.rawMode_binary t ω a)
  have hum := measurable_progressive_path (progressive_clampBox hup U)
  have hqm := measurable_progressive_path hqp
  filter_upwards [CutoffEquation.coefficients_time (solution L p U a k) (stopping L k),
    cutoff_identifies L p U a k hu, time_le_cutoff L p U a k hu,
    r.physical_member_coefficients] with ω he hi hτ hp hb
  filter_upwards [he, ae_restrict_of_ae (ae_boundedPredVersion_eq huc hum ω),
    ae_restrict_of_ae (ae_boundedPredVersion_eq hqb hqm ω),
    ae_restrict_mem measurableSet_Ioc] with t he hv hq ht
  have hraw : boundedPredVersion (U : ℝ≥0)
      (fun t ω ↦ clampBox (U : ℝ≥0) (r.rawInput t ω a)) (t, ω) = r.rawInput t ω a :=
    hv.trans (clampBox_of_mem (mem_closedBall_zero_iff.mpr (hu t ht.2 ω)))
  by_cases hstop : t ≤ time L k ω
  · have hte : (t : WithTop ℝ≥0) ≤ exitTime (cutoff L p U a k) k ω :=
      (WithTop.coe_le_coe.mpr hstop).trans (hτ hb)
    have hn := norm_le_of_le_exitTime ((solution L p U a k).1 ω) ht.1 hte
    have htr := (input L p a k).coeff U |>.truncate_eq hn (t, ω)
    have hi' := (hi hb t ht.2 hte).1
    change L.observed.path a t ω = (localRun L p U a k).cutoffs k t ω at hi'
    constructor
    · have h := he.1
      simp only [WithTop.coe_le_coe, ite_eq_left hstop] at h ⊢
      rw [htr.1, (input L p a k).drift_eq U, hraw, hq, ← hi'] at h
      exact h.trans (hp a t).1
    · intro i j
      have h := he.2 i j
      simp only [WithTop.coe_le_coe, ite_eq_left hstop] at h ⊢
      rw [htr.2, (input L p a k).amp_eq U, hraw, hq, ← hi'] at h
      exact h.trans ((hp a t).2 i j)
  · constructor
    · simpa only [bandDrift, WithTop.coe_le_coe, ite_eq_right hstop] using he.1
    · intro i j
      simpa only [bandRows, WithTop.coe_le_coe, ite_eq_right hstop] using he.2 i j

end
end MindFormal.A784CutWellPosed.Builder
