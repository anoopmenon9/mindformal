import MindFormal.Run.CoupledMeasurability
import MindFormal.Run.PhysicalCoupledUniqueness
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory

/-- 02.12: identical guards, scores, horizon and positive pause yield
identical whole typed native histories, regardless of the search constructor
or release values after deferral. Finite labels and the native rules suffice;
no stochastic or coupled-history agreement is assumed. -/
theorem native_history_congr_data {N : ℕ} {g f v w : ℝ → Fin N → ℝ}
    {H pause pause' : ℝ} (s : NativeSchedule g v H pause)
    (s' : NativeSchedule f w H pause') (hp : pause = pause') (hg : g = f) (hv : v = w) :
    nativeActionHistory s = nativeActionHistory s' := by
  subst pause'
  subst f
  subst w
  apply Subtype.ext
  funext j
  simp only [nativeActionHistory, native_schedule_events_unique s s' j]

/-- 02.12, B3: every native schedule on a measurable compact guard path
and jointly measurable parameter/time scores has a measurable whole typed
history, with fixed nonnegative H, finite labels and fixed positive pause.
It need not use the particular measurable constructor: native uniqueness
identifies its records. No stochastic path or stopping-time claim is assumed. -/
theorem native_history_measurable_of_schedule {Ω : Type*} [MeasurableSpace Ω]
    {H pause : ℝ} {N : ℕ} (hH : 0 ≤ H) (hp : 0 < pause)
    (guard : Ω → C(HorizonTime H, Fin N → ℝ)) (score : Ω → ℝ → Fin N → ℝ)
    (hg : Measurable guard) (hs : Measurable (fun p : Ω × ℝ ↦ score p.1 p.2))
    (s : ∀ z, NativeSchedule (fun t ↦ (guard z).IccExtend hH t) (score z) H pause) :
    Measurable (fun z ↦ nativeActionHistory (s z)) := by
  convert nativeActionHistory_measurable hH hp guard score hg hs using 1
  funext z
  apply Subtype.ext
  funext j
  simp only [nativeActionHistory, native_schedule_events_unique (s z)
    (measurableNativeSchedule hH hp (guard z) (score z)) j]

/-- 02.12, B3: extending a compact continuous physical path and then
reading it is jointly continuous in that path and real time. Only continuity
of the fixed read and H>=0 are needed; the stochastic application has constant
additive loading. This supplies score measurability without assuming it. -/
theorem native_read_extend_continuous {E : Type*} [TopologicalSpace E]
    {H : ℝ} {N : ℕ} (hH : 0 ≤ H) (read : C(E, Fin N → ℝ)) :
    Continuous (fun p : C(HorizonTime H, E) × ℝ ↦ read (p.1.IccExtend hH p.2)) := by
  change Continuous (fun p : C(HorizonTime H, E) × ℝ ↦
    read (p.1 (Set.projIcc 0 H hH p.2)))
  fun_prop

variable {Ω : Type*} [MeasurableSpace Ω] {H : ℝ} {N n : ℕ}
    {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.12, B3: native observations on prescribed physical responses are
jointly measurable once the physical response map is jointly measurable.
The parameter family supplies full PhysicalCouplingData at a fixed H>=0,
with fixed positive pauses and fixed continuous guards and scores on physical
states. Start, driver and world may all vary. No coupled-history or coupled-
path measurability is assumed. The solver-measurability premise remains to be
proved from primitive inputs for the constant-additive stochastic application. -/
theorem physical_prescribed_records_measurable (D : Ω → PhysicalCouplingData H N n T Λ)
    (hH : 0 ≤ H) (pause : Bool → ℝ) (hp : ∀ c, 0 < pause c)
    (guards scores : Bool → C(PhysicalState N n T Λ, Fin N → ℝ))
    (hpa : ∀ z c, (D z).pause c = pause c)
    (hg : ∀ z c, (D z).guard c = guards c)
    (hs : ∀ z c, (D z).score c = scores c)
    (hresponse : Measurable (fun p : Ω × ClockHistories N ↦ (D p.1).physicalPath p.2)) :
    ∀ c, Measurable (fun p : Ω × ClockHistories N ↦
      nativeActionHistory ((D p.1).flow.schedule p.2 c)) := by
  intro c
  let g := fun p : Ω × ClockHistories N ↦ (guards c).comp ((D p.1).physicalPath p.2)
  let v := fun p : Ω × ClockHistories N ↦ fun t : ℝ ↦
    scores c (((D p.1).physicalPath p.2).IccExtend hH t)
  have hgm : Measurable g :=
    (ContinuousMap.continuous_postcomp (guards c)).measurable.comp hresponse
  have hvm : Measurable (fun p : (Ω × ClockHistories N) × ℝ ↦ v p.1 p.2) :=
    (native_read_extend_continuous hH (scores c)).measurable.comp
      ((hresponse.comp measurable_fst).prodMk measurable_snd)
  let he (p : Ω × ClockHistories N) :
      NativeSchedule (fun t ↦ (g p).IccExtend hH t) (v p) H (pause c) :=
    nativeScheduleOfPaths (fun t ↦ (g p).IccExtend hH t) (v p) H (pause c) (hp c)
      (fun _ ↦ by fun_prop)
  have hm := native_history_measurable_of_schedule hH (hp c) g v hgm hvm he
  convert hm using 1
  funext p
  apply native_history_congr_data _ _ (hpa p.1 c)
  · funext t
    exact congrArg (fun g ↦ g (((D p.1).physicalPath p.2).IccExtend hH t)) (hg p.1 c)
  · funext t
    exact congrArg (fun v ↦ v (((D p.1).physicalPath p.2).IccExtend hH t)) (hs p.1 c)

/-- 02.12, B3: the actual uniquely assembled physical path and both
native histories are measurable under joint measurability of the prescribed-
history physical solver. Full physical data may vary over any measurable
parameter space, with a common finite horizon and fixed continuous native
guards/scores and positive pauses. These include the actual continuous IV/V
reads. The proof constructs measurable native observations, the merged step,
finite iteration and terminal selection; none is a supplied coupled conclusion.
Proving the solver premise from primitive driver/start/world data and proving
adaptation/stopping times remain separate constant-additive obligations. -/
theorem physical_coupled_measurable (D : Ω → PhysicalCouplingData H N n T Λ)
    (hH : 0 ≤ H) (pause : Bool → ℝ) (hp : ∀ c, 0 < pause c)
    (guards scores : Bool → C(PhysicalState N n T Λ, Fin N → ℝ))
    (hpa : ∀ z c, (D z).pause c = pause c)
    (hg : ∀ z c, (D z).guard c = guards c)
    (hs : ∀ z c, (D z).score c = scores c)
    (hresponse : Measurable (fun p : Ω × ClockHistories N ↦ (D p.1).physicalPath p.2)) :
    Measurable (fun z ↦ (D z).coupledHistory) ∧
      Measurable (fun z ↦ (D z).coupledPath) := by
  have hrecords := physical_prescribed_records_measurable D hH pause hp guards scores
    hpa hg hs hresponse
  have hpm : ∀ c, Measurable (fun z ↦ (D z).flow.pause c) := by
    intro c
    change Measurable (fun z ↦ (D z).pause c)
    simpa only [hpa] using (measurable_const (a := pause c) : Measurable (fun _ : Ω ↦ pause c))
  exact ⟨coupled_chosen_history_measurable (fun z ↦ (D z).flow) hpm hrecords,
    coupled_chosen_path_measurable (fun z ↦ (D z).flow) hpm hrecords hresponse⟩

end
end MindFormal
