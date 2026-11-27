import MindFormal.Run.A617Judgment.FloorSupport
import MindFormal.Run.GroupsWorld.FiniteAdmission
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! A source constructor adapter for a single native mind with a fixed entering
start level and a bounded causal stream. Its stopped original equations are derived
from installed cutoff witnesses. No requested state enclosure or answer is data. -/
namespace MindFormal.A617Judgment.PreparedNative
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld
open scoped NNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.propDecidable

variable {Ω V Λ J : Type*} {N n : ℕ} [mΩ : MeasurableSpace Ω]
  [Fintype V] [Fintype Λ] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {G : PrimitiveGroup μ ℱ Unit (fun _ ↦ N) (fun _ ↦ n) (fun _ ↦ V) (fun _ ↦ Λ) J}
  {r : PrimitiveGroup.NativeContinuation G hB}

abbrev input (L : r.Regulator) (p k : ℕ) := ((L.equation ()).finite k).bounded p
abbrev localRun (L : r.Regulator) (p U k : ℕ) := (input L p k).bounded U
abbrev localPush (L : r.Regulator) (p U k : ℕ) := (((L.normal ()).finite k).bounded p).bounded U
abbrev cutoff (L : r.Regulator) (p U k : ℕ) := (localRun L p U k).cutoffs k
abbrev solution (L : r.Regulator) (p U k : ℕ) := (localRun L p U k).solves k

variable (L : r.Regulator) (p U : ℕ)
  (hz : ∀ ω, startLevel (G.start ()) ω = p)
  (hu : ∀ t ω, ‖r.rawInput t ω ()‖ ≤ (U : ℝ≥0))

include hz hu in
theorem bounded_identifies (k : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ (k : ℝ≥0),
    L.observed.path () t ω = (localRun L p U k).path t ω ∧
    L.observed.push () t ω = (localPush L p U k).path t ω := by
  have hp := progressive_group_apply r.rawInput_progressive ()
  filter_upwards [L.identifies, (L.equation ()).identifies, (L.normal ()).identifies,
    (input L p k).identifies, (((L.normal ()).finite k).bounded p).identifies]
    with ω he hs hk hi hki t ht
  have hocc := le_occupationStop_of_bound hp U ω (H := (k : ℝ≥0))
    (fun t _ ↦ hu t ω)
  have hlevel := hz ω
  constructor
  · change r.path () t ω = _
    rw [← he () t, hs k t ht, ((L.equation ()).finite k).identifies ω t, hlevel]
    exact hi U t ((WithTop.coe_le_coe.mpr ht).trans hocc)
  · change (L.normal ()).path t ω = _
    rw [hk k t ht, ((L.normal ()).finite k).identifies ω t, hlevel]
    exact hki U t ((WithTop.coe_le_coe.mpr ht).trans hocc)

include hz hu in
theorem cutoff_identifies (k : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ (k : ℝ≥0),
    (t : WithTop ℝ≥0) ≤ exitTime (cutoff L p U k) k ω →
      L.observed.path () t ω = cutoff L p U k t ω ∧
      L.observed.push () t ω = (solution L p U k).regulator t ω := by
  filter_upwards [bounded_identifies L p U hz hu k, (localRun L p U k).identifies,
    (localPush L p U k).identifies] with ω he hx hk t ht hτ
  exact ⟨(he t ht).1.trans (hx k t hτ), (he t ht).2.trans (hk k t hτ)⟩

def time (k : ℕ) (ω : Ω) : ℝ≥0 :=
  stopTime (exitTime (L.observed.path ()) k ω) k

include hz hu in
theorem time_le_cutoff (k : ℕ) : ∀ᵐ ω ∂μ,
    (time L k ω : WithTop ℝ≥0) ≤ exitTime (cutoff L p U k) k ω := by
  filter_upwards [cutoff_identifies L p U hz hu k] with ω he
  exact bounded_exit_le_of_agrees (L.observed.continuous () ω) ((solution L p U k).1 ω)
    (fun t ht hτ ↦ (he t ht hτ).1)

variable [ℱ.IsRightContinuous]

omit [ℱ.IsRightContinuous] in
theorem stopping (k : ℕ) : IsStoppingTime ℱ (fun ω ↦ (time L k ω : WithTop ℝ≥0)) :=
  isStoppingTime_stopTime
    (isStoppingTime_exitTime (L.observed.adapted ()) (L.observed.continuous ()) k) k

abbrev drift (k : ℕ) := CutoffEquation.drift (solution L p U k) (fun ω ↦ (time L k ω : WithTop ℝ≥0))
abbrev rows (k : ℕ) := CutoffEquation.rows (solution L p U k) (stopping L k)

include hz hu in
omit [ℱ.IsRightContinuous] in
theorem equation (k : ℕ) : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ k →
    L.observed.path () (min t (time L k ω)) ω = L.observed.path () 0 ω +
      driftPath (drift L p U k) k t ω + L.observed.push () (min t (time L k ω)) ω +
      fun i ↦ rowCont hB k (rows L p U k i) t ω := by
  filter_upwards [CutoffEquation.equation (solution L p U k) (stopping L k),
    cutoff_identifies L p U hz hu k, time_le_cutoff L p U hz hu k, r.initial]
    with ω he hi hτ h0 t ht
  have htk : min t (time L k ω) ≤ (k : ℝ≥0) := (min_le_left _ _).trans ht
  have hte : ((min t (time L k ω) : ℝ≥0) : WithTop ℝ≥0) ≤
      exitTime (cutoff L p U k) k ω :=
    (WithTop.coe_le_coe.mpr (min_le_right _ _)).trans hτ
  have h := he t ht
  have hst : stopTime (time L k ω : WithTop ℝ≥0) t = min t (time L k ω) := by
    rw [stopTime, ← WithTop.coe_min]
    rfl
  rw [hst] at h
  have hstart : clampBox (p : ℝ≥0) (G.start () ω) =
      L.observed.path () 0 ω := by
    change clampBox (p : ℝ≥0) (G.start () ω) = r.path () 0 ω
    rw [h0 (),← hz ω]
    exact startLevel_identifies (G.start ()) ω
  have hi1 := (hi _ htk hte).1
  change L.observed.path () (min t (time L k ω)) ω =
    (localRun L p U k).cutoffs k (min t (time L k ω)) ω at hi1
  rw [← hi1, ← (hi _ htk hte).2] at h
  simpa only [hstart] using h

include hz hu in
omit [ℱ.IsRightContinuous] in
theorem coefficients (k : ℕ) : ∀ᵐ ω ∂μ,
    ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 (k : ℝ≥0))),
      drift L p U k (t, ω) = (if t ≤ time L k ω then
        assembledDrift (G.member ()).drift (r.rawInput t ω ()) (r.rawMode t ω ())
          (L.observed.path () t ω) else 0) ∧
      ∀ i j, rows L p U k i j (t, ω) = (if t ≤ time L k ω then
        (G.member ()).amplitude
          (L.observed.path () t ω, r.rawInput t ω (), r.rawMode t ω ()) i j else 0) := by
  have hup := progressive_group_apply r.rawInput_progressive ()
  have hqp := progressive_group_apply r.rawMode_progressive ()
  have huc : ∀ t ω, ‖clampBox (U : ℝ≥0) (r.rawInput t ω ())‖ ≤ (U : ℝ≥0) :=
    fun _ _ ↦ mem_closedBall_zero_iff.mp (clampBox_mem _ _)
  have hqb : ∀ t ω, ‖r.rawMode t ω ()‖ ≤ (1 : ℝ≥0) :=
    fun t ω ↦ binary_mode_norm (r.rawMode_binary t ω ())
  have hum := measurable_progressive_path (progressive_clampBox hup U)
  have hqm := measurable_progressive_path hqp
  filter_upwards [CutoffEquation.coefficients_time (solution L p U k) (stopping L k),
    cutoff_identifies L p U hz hu k, time_le_cutoff L p U hz hu k,
    r.physical_member_coefficients] with ω he hi hτ hp
  filter_upwards [he, ae_restrict_of_ae (ae_boundedPredVersion_eq huc hum ω),
    ae_restrict_of_ae (ae_boundedPredVersion_eq hqb hqm ω),
    ae_restrict_mem measurableSet_Ioc] with t he hv hq ht
  have hraw : boundedPredVersion (U : ℝ≥0)
      (fun t ω ↦ clampBox (U : ℝ≥0) (r.rawInput t ω ())) (t, ω) = r.rawInput t ω () :=
    hv.trans (clampBox_of_mem (mem_closedBall_zero_iff.mpr (hu t ω)))
  by_cases hstop : t ≤ time L k ω
  · have hte : (t : WithTop ℝ≥0) ≤ exitTime (cutoff L p U k) k ω :=
      (WithTop.coe_le_coe.mpr hstop).trans hτ
    have hn := norm_le_of_le_exitTime ((solution L p U k).1 ω) ht.1 hte
    have htr := (input L p k).coeff U |>.truncate_eq hn (t, ω)
    have hi' := (hi t ht.2 hte).1
    change L.observed.path () t ω = (localRun L p U k).cutoffs k t ω at hi'
    constructor
    · have h := he.1
      simp only [WithTop.coe_le_coe, ite_eq_left hstop] at h ⊢
      rw [htr.1, (input L p k).drift_eq U, hraw, hq, ← hi'] at h
      exact h.trans (hp () t).1
    · intro i j
      have h := he.2 i j
      simp only [WithTop.coe_le_coe, ite_eq_left hstop] at h ⊢
      rw [htr.2, (input L p k).amp_eq U, hraw, hq, ← hi'] at h
      exact h.trans ((hp () t).2 i j)
  · constructor
    · simpa only [drift, WithTop.coe_le_coe, ite_eq_right hstop] using he.1
    · intro i j
      simpa only [rows, WithTop.coe_le_coe, ite_eq_right hstop] using he.2 i j

def window (k : ℕ) : L.observed.EquationWindow hB k where
  time := time L k
  stopping := stopping L k
  time_le _ := stopTime_le _ _
  drift _ := drift L p U k
  drift_predictable _ := CutoffEquation.drift_predictable (solution L p U k) (stopping L k)
  drift_square _ := CutoffEquation.drift_square (solution L p U k) (stopping L k)
  rows _ := rows L p U k
  drift_native := by
    filter_upwards [coefficients L p U hz hu k] with ω he
    filter_upwards [he] with t ht a
    cases a
    exact ht.1
  rows_native := by
    filter_upwards [coefficients L p U hz hu k] with ω he
    filter_upwards [he] with t ht a i j
    cases a
    exact ht.2 i j
  equation := by
    filter_upwards [equation L p U hz hu k] with ω he a t ht
    cases a
    exact he t ht

def equations : L.observed.NativeEquations hB where
  window := window L p U hz hu
  coverage := .of_forall fun ω T ↦ by
    obtain ⟨m, hm⟩ := exists_nat_ge T
    obtain ⟨k, hk, he⟩ := ((eventually_ge_atTop m).and
      (eventually_lt_exitTime (L.observed.continuous () ω) T)).exists
    refine ⟨k, ?_⟩
    apply WithTop.coe_le_coe.mp
    change (T : WithTop ℝ≥0) ≤ (time L k ω : WithTop ℝ≥0)
    rw [time, coe_stopTime]
    exact le_min (WithTop.coe_le_coe.mpr (hm.trans (by exact_mod_cast hk))) he.le

def complete : CompleteExperiment (A := Unit) (N := fun _ ↦ N) (n := fun _ ↦ n)
    (V := fun _ ↦ V) (Λ := fun _ ↦ Λ) hB where
  observed := L.observed
  admitted := G.admission
  equations := equations L p U hz hu
  normal := primitive_normal L
  receipts := L.causalReceipts

end
end MindFormal.A617Judgment.PreparedNative
