import MindFormal.Run.A897NativeProbability.AllHorizon
import MindFormal.Run.A897NativeProbability.ValueSupport
import MindFormal.Run.A881NativeLaw.OwnNoiseRestart
import MindFormal.Tools.GroupsWorld.OccupationAgreement
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Reifying the original native continuation using state AND input
occupation stops. Entering-state bands and the installed cutoff equations
are reused; no bound uniform over world histories is assumed. -/

namespace MindFormal.A897NativeProbability.LocalComplete
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld A617Judgment
open A784CutWellPosed.Builder
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {G : PrimitiveGroup μ ℱ A N n V Λ J}
  {r : PrimitiveGroup.NativeContinuation G hB}
  (L : r.Regulator)

private theorem bounded_identifies (p U : ℕ) (a : A) (k : ℕ) :
    ∀ᵐ ω ∂μ, ω ∈ band G a p → ∀ t ≤ (k : ℝ≥0),
      (t : WithTop ℝ≥0) ≤ occupationStop (fun t ω ↦ r.rawInput t ω a) U ω →
      L.observed.path a t ω = (localRun L p U a k).path t ω ∧
      L.observed.push a t ω = (localPush L p U a k).path t ω := by
  filter_upwards [L.identifies, (L.equation a).identifies, (L.normal a).identifies,
    (input L p a k).identifies, (((L.normal a).finite k).bounded p).identifies]
    with ω he hs hk hi hki hlevel t ht hocc
  have hlevel' : startLevel (G.start a) ω = p := hlevel
  constructor
  · change r.path a t ω = _
    rw [← he a t, hs k t ht, ((L.equation a).finite k).identifies ω t, hlevel']
    exact hi U t hocc
  · change (L.normal a).path t ω = _
    rw [hk k t ht, ((L.normal a).finite k).identifies ω t, hlevel']
    exact hki U t hocc

private theorem cutoff_identifies (p U : ℕ) (a : A) (k : ℕ) :
    ∀ᵐ ω ∂μ, ω ∈ band G a p → ∀ t ≤ (k : ℝ≥0),
      (t : WithTop ℝ≥0) ≤ occupationStop (fun t ω ↦ r.rawInput t ω a) U ω →
      (t : WithTop ℝ≥0) ≤ exitTime (cutoff L p U a k) k ω →
      L.observed.path a t ω = cutoff L p U a k t ω ∧
      L.observed.push a t ω = (solution L p U a k).regulator t ω := by
  filter_upwards [bounded_identifies L p U a k, (localRun L p U a k).identifies,
    (localPush L p U a k).identifies] with ω he hx hk hb t ht ho hτ
  exact ⟨((he hb) t ht ho).1.trans (hx k t hτ),
    ((he hb) t ht ho).2.trans (hk k t hτ)⟩

def time (k : ℕ) (ω : Ω) : ℝ≥0 :=
  stopTime (min (⨅ a, exitTime (L.observed.path a) k ω)
    (⨅ a, occupationStop (fun t ω ↦ r.rawInput t ω a) k ω)) k

private theorem time_le_occupation (k : ℕ) (ω : Ω) (a : A) :
    (time L k ω : WithTop ℝ≥0) ≤
      occupationStop (fun t ω ↦ r.rawInput t ω a) k ω := by
  rw [time, coe_stopTime]
  exact (min_le_right _ _).trans ((min_le_right _ _).trans (iInf_le _ a))

private theorem time_le_exit (k : ℕ) (ω : Ω) (a : A) :
    (time L k ω : WithTop ℝ≥0) ≤ exitTime (L.observed.path a) k ω := by
  rw [time, coe_stopTime]
  exact (min_le_right _ _).trans ((min_le_left _ _).trans (iInf_le _ a))

private theorem time_le_old (k : ℕ) (ω : Ω) :
    time L k ω ≤ A784CutWellPosed.Builder.time L k ω := by
  apply WithTop.coe_le_coe.mp
  rw [time, A784CutWellPosed.Builder.time, coe_stopTime, coe_stopTime]
  exact min_le_min le_rfl (min_le_left _ _)

private theorem time_le_cutoff (p : ℕ) (a : A) (k : ℕ) :
    ∀ᵐ ω ∂μ, ω ∈ band G a p →
      (time L k ω : WithTop ℝ≥0) ≤ exitTime (cutoff L p k a k) k ω := by
  filter_upwards [cutoff_identifies L p k a k] with ω he hb
  have hi := bounded_exit_le_of_agrees (H := time L k ω) (L.observed.continuous a ω)
    ((solution L p k a k).1 ω) (fun t ht hτ ↦ (he hb t
      (ht.trans (stopTime_le _ _))
      ((WithTop.coe_le_coe.mpr ht).trans (time_le_occupation L k ω a)) hτ).1)
  rw [coe_stopTime, min_eq_left (time_le_exit L k ω a)] at hi
  exact hi

variable [ℱ.IsRightContinuous]

theorem stopping (k : ℕ) : IsStoppingTime ℱ (fun ω ↦ (time L k ω : WithTop ℝ≥0)) :=
  isStoppingTime_stopTime
    ((IsStoppingTime.iInf fun a ↦
      isStoppingTime_exitTime (L.observed.adapted a) (L.observed.continuous a) k).min
      (IsStoppingTime.iInf fun a ↦ isStoppingTime_occupationStop
        (progressive_group_apply r.rawInput_progressive a) k)) k

private abbrev bandDrift (p : ℕ) (a : A) (k : ℕ) :=
  CutoffEquation.drift (solution L p k a k) (fun ω ↦ (time L k ω : WithTop ℝ≥0))
private abbrev bandRows (p : ℕ) (a : A) (k : ℕ) :=
  CutoffEquation.rows (solution L p k a k) (stopping L k)

private theorem band_equation (p : ℕ) (a : A) (k : ℕ) :
    ∀ᵐ ω ∂μ, ω ∈ band G a p → ∀ t : ℝ≥0, t ≤ k →
      L.observed.path a (min t (time L k ω)) ω = L.observed.path a 0 ω +
        driftPath (bandDrift L p a k) k t ω + L.observed.push a (min t (time L k ω)) ω +
        fun i ↦ rowCont hB k (bandRows L p a k i) t ω := by
  filter_upwards [CutoffEquation.equation (solution L p k a k) (stopping L k),
    cutoff_identifies L p k a k, time_le_cutoff L p a k, r.initial]
    with ω he hi hτ h0 hb t ht
  have htk : min t (time L k ω) ≤ (k : ℝ≥0) := (min_le_left _ _).trans ht
  have hte : ((min t (time L k ω) : ℝ≥0) : WithTop ℝ≥0) ≤
      exitTime (cutoff L p k a k) k ω :=
    (WithTop.coe_le_coe.mpr (min_le_right _ _)).trans (hτ hb)
  have hto : ((min t (time L k ω) : ℝ≥0) : WithTop ℝ≥0) ≤
      occupationStop (fun t ω ↦ r.rawInput t ω a) k ω :=
    (WithTop.coe_le_coe.mpr (min_le_right _ _)).trans (time_le_occupation L k ω a)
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
  have hi1 := (hi hb _ htk hto hte).1
  change L.observed.path a (min t (time L k ω)) ω =
    (localRun L p k a k).cutoffs k (min t (time L k ω)) ω at hi1
  rw [← hi1, ← (hi hb _ htk hto hte).2] at h
  simpa only [hstart] using h

private theorem band_coefficients (p : ℕ) (a : A) (k : ℕ) :
    ∀ᵐ ω ∂μ, ω ∈ band G a p →
    ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 (k : ℝ≥0))),
      bandDrift L p a k (t, ω) = (if t ≤ time L k ω then
        assembledDrift (G.member a).drift (r.rawInput t ω a) (r.rawMode t ω a)
          (L.observed.path a t ω) else 0) ∧
      ∀ i j, bandRows L p a k i j (t, ω) = (if t ≤ time L k ω then
        (G.member a).amplitude
          (L.observed.path a t ω, r.rawInput t ω a, r.rawMode t ω a) i j else 0) := by
  have hup := progressive_group_apply r.rawInput_progressive a
  have hqp := progressive_group_apply r.rawMode_progressive a
  have huc : ∀ t ω, ‖clampBox (k : ℝ≥0) (r.rawInput t ω a)‖ ≤ (k : ℝ≥0) :=
    fun _ _ ↦ mem_closedBall_zero_iff.mp (clampBox_mem _ _)
  have hqb : ∀ t ω, ‖r.rawMode t ω a‖ ≤ (1 : ℝ≥0) :=
    fun t ω ↦ binary_mode_norm (r.rawMode_binary t ω a)
  have hum := measurable_progressive_path (progressive_clampBox hup k)
  have hqm := measurable_progressive_path hqp
  filter_upwards [CutoffEquation.coefficients_time (solution L p k a k) (stopping L k),
    cutoff_identifies L p k a k, time_le_cutoff L p a k,
    r.physical_member_coefficients] with ω he hi hτ hp hb
  filter_upwards [he, ae_restrict_of_ae (ae_boundedPredVersion_eq huc hum ω),
    ae_restrict_of_ae (ae_boundedPredVersion_eq hqb hqm ω),
    ae_restrict_of_ae (ae_input_le_on_occupationStop hup k k ω),
    ae_restrict_mem measurableSet_Ioc] with t he hv hq ho ht
  by_cases hstop : t ≤ time L k ω
  · have hto : (t : WithTop ℝ≥0) ≤ occupationStop (fun t ω ↦ r.rawInput t ω a) k ω :=
      (WithTop.coe_le_coe.mpr hstop).trans (time_le_occupation L k ω a)
    have hraw : boundedPredVersion (k : ℝ≥0)
        (fun t ω ↦ clampBox (k : ℝ≥0) (r.rawInput t ω a)) (t, ω) = r.rawInput t ω a :=
      hv.trans (clampBox_of_mem (mem_closedBall_zero_iff.mpr (ho ht hto)))
    have hte : (t : WithTop ℝ≥0) ≤ exitTime (cutoff L p k a k) k ω :=
      (WithTop.coe_le_coe.mpr hstop).trans (hτ hb)
    have hn := norm_le_of_le_exitTime ((solution L p k a k).1 ω) ht.1 hte
    have htr := (input L p a k).coeff k |>.truncate_eq hn (t, ω)
    have hi' := (hi hb t ht.2 hto hte).1
    change L.observed.path a t ω = (localRun L p k a k).cutoffs k t ω at hi'
    constructor
    · have h := he.1
      simp only [WithTop.coe_le_coe, ite_eq_left hstop] at h ⊢
      rw [htr.1, (input L p a k).drift_eq k, hraw, hq, ← hi'] at h
      exact h.trans (hp a t).1
    · intro i j
      have h := he.2 i j
      simp only [WithTop.coe_le_coe, ite_eq_left hstop] at h ⊢
      rw [htr.2, (input L p a k).amp_eq k, hraw, hq, ← hi'] at h
      exact h.trans ((hp a t).2 i j)
  · constructor
    · simpa only [bandDrift, WithTop.coe_le_coe, ite_eq_right hstop] using he.1
    · intro i j
      simpa only [bandRows, WithTop.coe_le_coe, ite_eq_right hstop] using he.2 i j

/-- The pasted drift of window `k`: each band's on its band, zero beyond level `k`. -/
private def drift (a : A) (k : ℕ) : ℝ≥0 × Ω → MindState (Fin (N a)) (n a) (V a) (Λ a) :=
  fun z ↦ ∑ p ∈ Finset.range (k + 1),
    {z : ℝ≥0 × Ω | startLevel (G.start a) z.2 = p}.indicator (bandDrift L p a k) z

/-- The pasted original rows of window `k`. -/
private def rows (a : A) (k : ℕ) (i : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) :
    OriginalRow ℱ μ k J :=
  ∑ p ∈ Finset.range (k + 1),
    initialRow k (band G a p) (band_measurable a p) (bandRows L p a k i)

omit [ℱ.IsRightContinuous] in
private theorem drift_on_band {a : A} {k p : ℕ} (hpk : p ≤ k) {ω : Ω} (hb : ω ∈ band G a p)
    (s : ℝ≥0) : drift L a k (s, ω) = bandDrift L p a k (s, ω) :=
  sum_band_on (fun z : ℝ≥0 × Ω ↦ startLevel (G.start a) z.2) hpk
    (fun p ↦ bandDrift L p a k) (x := (s, ω)) hb

omit [ℱ.IsRightContinuous] in
private theorem drift_off_band {a : A} {k : ℕ} {ω : Ω} (hb : k < startLevel (G.start a) ω)
    (s : ℝ≥0) : drift L a k (s, ω) = 0 :=
  sum_band_off (fun z : ℝ≥0 × Ω ↦ startLevel (G.start a) z.2)
    (fun p ↦ bandDrift L p a k) (x := (s, ω)) hb

private theorem rowCont_rows (a : A) (k : ℕ) (i : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) :
    ∀ᵐ ω ∂μ, ∀ t, rowCont hB k (rows L a k i) t ω = ∑ p ∈ Finset.range (k + 1),
      (band G a p).indicator (rowCont hB k (bandRows L p a k i) t) ω := by
  filter_upwards [rowCont_finset_sum hB _ _, ae_all_iff.mpr fun p ↦
    rowCont_initialRow hB k (band G a p) (band_measurable a p) (bandRows L p a k i)]
    with ω hs hp t
  rw [rows, hs t]
  exact Finset.sum_congr rfl fun p _ ↦ hp p t

private theorem rowCont_on_band {a : A} {k p : ℕ} (hpk : p ≤ k) {ω : Ω} (hb : ω ∈ band G a p)
    {i : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)} {t : ℝ≥0}
    (h : rowCont hB k (rows L a k i) t ω = ∑ p ∈ Finset.range (k + 1),
      (band G a p).indicator (rowCont hB k (bandRows L p a k i) t) ω) :
    rowCont hB k (rows L a k i) t ω = rowCont hB k (bandRows L p a k i) t ω :=
  h.trans (sum_band_on (startLevel (G.start a)) hpk
    (fun p ↦ rowCont hB k (bandRows L p a k i) t) hb)

private theorem rowCont_off_band {a : A} {k : ℕ} {ω : Ω} (hb : k < startLevel (G.start a) ω)
    {i : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)} {t : ℝ≥0}
    (h : rowCont hB k (rows L a k i) t ω = ∑ p ∈ Finset.range (k + 1),
      (band G a p).indicator (rowCont hB k (bandRows L p a k i) t) ω) :
    rowCont hB k (rows L a k i) t ω = 0 :=
  h.trans (sum_band_off (startLevel (G.start a))
    (fun p ↦ rowCont hB k (bandRows L p a k i) t) hb)

/-- The pasted rows read, at almost every time, as the band rows on each band and zero beyond
level `k`. -/
private theorem rows_read (a : A) (k : ℕ) (i : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 (k : ℝ≥0))), ∀ j,
      rows L a k i j (t, ω) = ∑ p ∈ Finset.range (k + 1),
        (band G a p).indicator (fun ω ↦ bandRows L p a k i j (t, ω)) ω := by
  have hz : ∀ᵐ z ∂(predMeasure ℱ μ k), ∀ j,
      rows L a k i j z = ∑ p ∈ Finset.range (k + 1),
        {z : ℝ≥0 × Ω | z.2 ∈ band G a p}.indicator (bandRows L p a k i j) z := by
    have hj : ∀ j, ∀ᵐ z ∂(predMeasure ℱ μ k),
        rows L a k i j z = ∑ p ∈ Finset.range (k + 1),
          {z : ℝ≥0 × Ω | z.2 ∈ band G a p}.indicator (bandRows L p a k i j) z := by
      intro j
      have hs : rows L a k i j = ∑ p ∈ Finset.range (k + 1),
          initialRow k (band G a p) (band_measurable a p) (bandRows L p a k i) j := by
        simp only [rows, lp.coeFn_sum, Finset.sum_apply]
      filter_upwards [coeFn_finset_sum_ae (Finset.range (k + 1)) (fun p ↦
          initialRow k (band G a p) (band_measurable a p) (bandRows L p a k i) j),
        ae_all_iff.mpr fun p ↦ initialRow_ae k (band G a p) (band_measurable a p)
          (bandRows L p a k i)] with z h1 h2
      rw [hs, h1]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [h2 p j]
      by_cases hzp : z.2 ∈ band G a p
      · rw [indicator_of_mem hzp, indicator_of_mem (show z ∈ {z : ℝ≥0 × Ω | z.2 ∈ band G a p}
          from hzp)]
      · rw [indicator_of_notMem hzp, indicator_of_notMem (show z ∉ {z : ℝ≥0 × Ω |
          z.2 ∈ band G a p} from hzp)]
    exact ae_all_iff.mpr hj
  have hP : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | ∀ j,
      rows L a k i j z = ∑ p ∈ Finset.range (k + 1),
        {z : ℝ≥0 × Ω | z.2 ∈ band G a p}.indicator (bandRows L p a k i j) z} := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun j ↦ ?_
    refine measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable ?_
    refine Finset.measurable_sum _ fun p _ ↦ ?_
    exact (Lp.stronglyMeasurable _).measurable.indicator
      (measurableSet_initial_event (band G a p) (band_measurable a p))
  filter_upwards [ae_ae_of_ae_predMeasure hP hz] with ω hω
  filter_upwards [hω] with t ht j
  rw [ht j]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hzp : ω ∈ band G a p
  · rw [indicator_of_mem (show (t, ω) ∈ {z : ℝ≥0 × Ω | z.2 ∈ band G a p} from hzp),
      indicator_of_mem hzp]
  · rw [indicator_of_notMem (show (t, ω) ∉ {z : ℝ≥0 × Ω | z.2 ∈ band G a p} from hzp),
      indicator_of_notMem hzp]


omit [ℱ.IsRightContinuous] in
/-- A high entering band closes the smaller state/input window too. -/
private theorem time_eq_zero (k : ℕ) : ∀ᵐ ω ∂μ, ∀ a,
    k < startLevel (G.start a) ω → time L k ω = 0 := by
  filter_upwards [A784CutWellPosed.Builder.time_eq_zero L k] with ω hω a ha
  exact le_antisymm ((time_le_old L k ω).trans (hω a ha).le) bot_le

private theorem drift_native (k : ℕ) : ∀ᵐ ω ∂μ, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 (k : ℝ≥0))), ∀ a,
    drift L a k (t, ω) = if t ≤ time L k ω then
      assembledDrift (L.observed.member a).drift (L.observed.input t ω a)
        (L.observed.rawMode t ω a) (L.observed.path a t ω) else 0 := by
  have hc (a : A) (p : ℕ) := band_coefficients L p a k
  filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun p ↦ hc a p, time_eq_zero L k]
    with ω hω hz
  have ha : ∀ a, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 (k : ℝ≥0))),
      drift L a k (t, ω) = if t ≤ time L k ω then
        assembledDrift (L.observed.member a).drift (L.observed.input t ω a)
          (L.observed.rawMode t ω a) (L.observed.path a t ω) else 0 := by
    intro a
    by_cases hk : startLevel (G.start a) ω ≤ k
    · have hb : ω ∈ band G a (startLevel (G.start a) ω) := rfl
      filter_upwards [hω a _ hb] with t ht
      rw [drift_on_band L hk hb]
      exact ht.1
    · have h0 := hz a (not_le.mp hk)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [drift_off_band L (not_le.mp hk), h0, ite_eq_right (not_le.mpr ht.1)]
  filter_upwards [ae_all_iff.mpr ha] with t ht a
  exact ht a

private theorem rows_native (k : ℕ) : ∀ᵐ ω ∂μ, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 (k : ℝ≥0))),
    ∀ a i j, rows L a k i j (t, ω) = if t ≤ time L k ω then
      (L.observed.member a).amplitude (L.observed.path a t ω, L.observed.input t ω a,
        L.observed.rawMode t ω a) i j else 0 := by
  have hc (a : A) (p : ℕ) := band_coefficients L p a k
  filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun p ↦ hc a p, time_eq_zero L k,
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ rows_read L a k i] with ω hω hz hr
  have ha : ∀ a, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 (k : ℝ≥0))), ∀ i j,
      rows L a k i j (t, ω) = if t ≤ time L k ω then
        (L.observed.member a).amplitude (L.observed.path a t ω, L.observed.input t ω a,
          L.observed.rawMode t ω a) i j else 0 := by
    intro a
    by_cases hk : startLevel (G.start a) ω ≤ k
    · have hb : ω ∈ band G a (startLevel (G.start a) ω) := rfl
      filter_upwards [ae_all_iff.mpr (hr a), hω a _ hb] with t ht hcf i j
      rw [ht i j]
      exact (sum_band_on (startLevel (G.start a)) hk
        (fun p ω ↦ bandRows L p a k i j (t, ω)) hb).trans (hcf.2 i j)
    · have h0 := hz a (not_le.mp hk)
      filter_upwards [ae_all_iff.mpr (hr a), ae_restrict_mem measurableSet_Ioc] with t ht hti i j
      rw [ht i j, h0, ite_eq_right (not_le.mpr hti.1)]
      exact sum_band_off (startLevel (G.start a)) (fun p ω ↦ bandRows L p a k i j (t, ω))
        (not_le.mp hk)
  filter_upwards [ae_all_iff.mpr ha] with t ht a
  exact ht a

private theorem window_equation (k : ℕ) : ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), t ≤ k →
    L.observed.path a (min t (time L k ω)) ω = L.observed.path a 0 ω +
      driftPath (drift L a k) k t ω + L.observed.push a (min t (time L k ω)) ω +
      fun i ↦ rowCont hB k (rows L a k i) t ω := by
  have he (a : A) (p : ℕ) := band_equation L p a k
  filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun p ↦ he a p, time_eq_zero L k,
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ rowCont_rows L a k i,
    primitive_floor_support L] with ω hω hz hr hs a t ht
  by_cases hk : startLevel (G.start a) ω ≤ k
  · have hb : ω ∈ band G a (startLevel (G.start a) ω) := rfl
    have hd : driftPath (drift L a k) k t ω =
        driftPath (bandDrift L (startLevel (G.start a) ω) a k) k t ω := by
      unfold driftPath
      exact congrArg (fun f : ℝ≥0 → MindState (Fin (N a)) (n a) (V a) (Λ a) ↦
        ∫ s in Ioc 0 (min t (k : ℝ≥0)), f s ∂timeMeasure)
        (funext fun s ↦ drift_on_band L hk hb s)
    have hrw : (fun i ↦ rowCont hB k (rows L a k i) t ω) =
        fun i ↦ rowCont hB k (bandRows L (startLevel (G.start a) ω) a k i) t ω :=
      funext fun i ↦ rowCont_on_band L hk hb (hr a i t)
    rw [hd, hrw]
    exact hω a _ hb t ht
  · have h0 := hz a (not_le.mp hk)
    have hd : driftPath (drift L a k) k t ω = 0 := by
      unfold driftPath
      simp only [drift_off_band L (not_le.mp hk), integral_zero]
    have hrw : (fun i ↦ rowCont hB k (rows L a k i) t ω) = 0 :=
      funext fun i ↦ rowCont_off_band L (not_le.mp hk) (hr a i t)
    have hp0 : L.observed.push a 0 ω = 0 := (hs a 0).zero
    rw [h0, show min t (0 : ℝ≥0) = 0 from min_eq_right zero_le, hd, hrw, hp0]
    simp

private theorem drift_predictable (a : A) (k : ℕ) :
    StronglyMeasurable[ℱ.predictable] (drift L a k) := by
  have hp : ∀ p ∈ Finset.range (k + 1), StronglyMeasurable[ℱ.predictable]
      ({z : ℝ≥0 × Ω | startLevel (G.start a) z.2 = p}.indicator (bandDrift L p a k)) :=
    fun p _ ↦ (CutoffEquation.drift_predictable (solution L p k a k) (stopping L k)).indicator
      (measurableSet_initial_event (band G a p) (band_measurable a p))
  exact Finset.stronglyMeasurable_fun_sum _ hp

private theorem drift_square (a : A) (k : ℕ) :
    MemLp (drift L a k) 2 (predMeasure ℱ μ k) := by
  refine memLp_finsetSum _ fun p _ ↦ ?_
  exact (CutoffEquation.drift_square (solution L p k a k) (stopping L k)).indicator
    (measurableSet_initial_event (band G a p) (band_measurable a p))

/-- Window `k` of the constructed continuation: the original stopped native equation. -/
def window (k : ℕ) : L.observed.EquationWindow hB k where
  time := time L k
  stopping := stopping L k
  time_le _ := stopTime_le _ _
  drift a := drift L a k
  drift_predictable a := drift_predictable L a k
  drift_square a := drift_square L a k
  rows a := rows L a k
  drift_native := drift_native L k
  rows_native := rows_native L k
  equation := window_equation L k

/-- Local boundedness along the actual feedback run suffices for coverage;
there is no deterministic bound over the world's counterfactual histories. -/
def equations : L.observed.NativeEquations hB where
  window := window L
  coverage := by
    filter_upwards [observedLocalization_eventually L.observed] with ω hω T
    obtain ⟨k, hk, hx⟩ := ((eventually_ge_atTop ⌈T⌉₊).and (hω T)).exists
    refine ⟨k, ?_⟩
    apply WithTop.coe_le_coe.mp
    change (T : WithTop ℝ≥0) ≤ (time L k ω : WithTop ℝ≥0)
    rw [time, coe_stopTime]
    refine le_min (WithTop.coe_le_coe.mpr ((Nat.le_ceil T).trans
      (by exact_mod_cast hk))) (le_min ?_ ?_)
    · exact le_iInf fun a ↦ (hx a).1.le
    · exact le_iInf fun a ↦ (hx a).2.le

/-- Reification of this already constructed original-noise continuation.
The equation windows, floor regulator and causal receipts are proved above. -/
def complete : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB where
  observed := L.observed
  admitted := G.admission
  equations := equations L
  normal := primitive_normal L
  receipts := L.causalReceipts

theorem complete_floorOnly : A674GeneralNoise.FloorOnly (complete L) where
  activity _ _ := rfl
  upper _ _ := rfl
  links _ _ _ := rfl
  values _ _ _ _ := rfl

/-- No supplied solver is needed to obtain the complete all-horizon run. -/
def completeRun (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (G : PrimitiveGroup μ ℱ A N n V Λ J) :
    CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB :=
  complete (A784CutWellPosed.canonicalReg (hB := hB) hnull G)

theorem completeRun_observed
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (G : PrimitiveGroup μ ℱ A N n V Λ J) :
    (completeRun (hB := hB) hnull G).observed = allHorizonObserved (hB := hB) hnull G := rfl

open A699Shared A759CompleteRestart

/-- The first consumer of the new reification reuses the INSTALLED restart
theorem. CutNative, future independence/law and strict-past record joining
are conclusions; no learned state, pulse debt or discovery prefix is reset. -/
theorem original_noise_restart [Finite J]
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    {D : Type*} [MeasurableSpace D] (discovery : Ω → D)
    (hd : Measurable[hτ.measurableSpace] discovery) :
    CutNative hB L.observed.member hτ (cutObserved L.observed hτ)
        (cutEmit L.observed L.causalReceipts τ) ∧
    Measurable[hτ.measurableSpace]
      (fun ω ↦ (A881NativeLaw.carriedNativeState (complete L) τ ω, discovery ω)) ∧
    IndepFun (BrownianFiltration.futureAt B τ)
      (fun ω ↦ (A881NativeLaw.carriedNativeState (complete L) τ ω, discovery ω)) μ ∧
    μ.map (BrownianFiltration.futureAt B τ) = μ.map (fun ω j t ↦ B j t ω) ∧
    ∀ H ω a c, joinHistory (τ ω)
      (actionPast (τ ω) (L.observed.records (τ ω) ω a c).val)
      ((cutObserved L.observed hτ).records H ω a c).val =
      (L.observed.records (τ ω + H) ω a c).val :=
  A881NativeLaw.same_run_restart (complete L) (complete_floorOnly L) hτ discovery hd

end
end MindFormal.A897NativeProbability.LocalComplete
