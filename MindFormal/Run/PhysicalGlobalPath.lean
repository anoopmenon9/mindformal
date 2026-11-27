import MindFormal.Tools.HorizonGluing
import MindFormal.Run.CoupledHorizon
import MindFormal.Equations.NativeReads
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

/-- 02.12: one realization of primitive physical data on all nonnegative
times. Only the input's fixed-history bounds quantify over horizons; paths,
records, regulators and their compatibility are constructed below. Activity
and traces start nonnegative, W/v are signed, rates are nonnegative, the
continuous additive driver starts at zero with zero trace loading, and the
native IV/V reads and positive pauses are fixed. Constant amplitudes and the
ordinary activity floor are the stochastic scope. -/
structure PhysicalGlobalData (N n : ℕ) (T Λ : Type*) [Fintype T] [Fintype Λ] where
  data : MindDriftData (Fin N) n T Λ
  regular : PhysicalCoefficientRegularity data
  rate_nonneg : ∀ l, 0 ≤ data.rate l
  start : PhysicalState N n T Λ
  driver : C(ℝ≥0, MindState (Fin N) n T Λ)
  driver_zero : driver 0 = 0
  driver_trace : ∀ t i l, mindTrace (driver t) i l = 0
  read : ℝ → FiniteActionHistory (Fin N) → Fin N → ℝ
  measurable : ∀ h, ChronologicalHistory h →
    Measurable (fun t : ℝ ↦ read (max t 0) (actionPast (max t 0) h))
  nonnegative : ∀ h, ChronologicalHistory h → ∀ t, 0 ≤ t →
    0 ≤ read t (actionPast t h)
  bounded : ∀ h, ChronologicalHistory h → ∀ H : ℝ, 0 ≤ H →
    ∃ U : ℝ, 0 ≤ U ∧ ∀ t ∈ Icc 0 H, ‖read t (actionPast t h)‖ ≤ U
  pause : Bool → ℝ
  pause_pos : ∀ c, 0 < pause c
  reads : PhysicalNativeReads N n T

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.12: finite-horizon physical data derived from one global realization. -/
def PhysicalGlobalData.toFinite (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) :
    PhysicalCouplingData (H : ℝ) N n T Λ where
  horizon_nonneg := H.property
  data := G.data
  regular := G.regular
  rate_nonneg := G.rate_nonneg
  start := G.start
  driver := ⟨fun t ↦ G.driver ⟨t, t.property.1⟩, by fun_prop⟩
  driver_zero := G.driver_zero
  driver_trace := fun t ↦ G.driver_trace ⟨t, t.property.1⟩
  world := {
    read := G.read
    measurable := G.measurable
    nonnegative := fun h hh t ht ↦ G.nonnegative h hh t ht.1
    bounded := fun h hh ↦ G.bounded h hh H H.property }
  pause := G.pause
  pause_pos := G.pause_pos
  guard := G.reads.guards
  score := fun c ↦ G.reads.scores c

/-- 02.12, constant-additive global path: the independently solved physical
paths from one global realization agree under every closed-horizon restriction.
All regularity, sign, strict-past world, driver and native-read hypotheses are
the primitive fields of PhysicalGlobalData; coupled uniqueness proves this. -/
theorem physicalGlobal_finite_path_compatible (G : PhysicalGlobalData N n T Λ)
    (H K : ℝ≥0) (h : H ≤ K) :
    prefixPath ⟨H, H.property, h⟩ (G.toFinite K).coupledPath =
      (G.toFinite H).coupledPath := by
  exact (physical_coupled_horizon (G.toFinite K) ⟨H, H.property, h⟩).1

/-- 02.12: the actual global continuous physical path, constructed from
the unique finite native coupled solutions. -/
def PhysicalGlobalData.path (G : PhysicalGlobalData N n T Λ) :
    C(ℝ≥0, PhysicalState N n T Λ) :=
  horizonGluedPath (fun H ↦ (G.toFinite H).coupledPath)
    (physicalGlobal_finite_path_compatible G)

/-- 02.12, constant-additive global identification: the constructed global
physical path restricts exactly to the unique native coupled path on every
finite nonnegative horizon. In particular its original equations and activity/
trace invariance hold there. All assumptions are PhysicalGlobalData, and no
probability-one intersection over uncountably many horizons is taken. -/
theorem physicalGlobal_path_eq (G : PhysicalGlobalData N n T Λ)
    (H t : ℝ≥0) (ht : t ≤ H) :
    G.path t = (G.toFinite H).coupledPath ⟨t, t.property, ht⟩ := by
  exact horizonGluedValue_eq _ (physicalGlobal_finite_path_compatible G) H t ht

/-- 02.12, constant-additive global regulator: the actual minimal pushes
from one global physical realization agree under every closed-horizon
restriction. Primitive data alone are supplied; state/record/free-input
agreement and the running-floor formula prove the push agreement. -/
theorem physicalGlobal_finite_regulator_compatible (G : PhysicalGlobalData N n T Λ)
    (H K : ℝ≥0) (h : H ≤ K) :
    prefixPath ⟨H, H.property, h⟩ ((G.toFinite K).regulator (G.toFinite K).coupledHistory) =
      (G.toFinite H).regulator (G.toFinite H).coupledHistory := by
  exact (physical_coupled_horizon_regulator (G.toFinite K) ⟨H, H.property, h⟩).symm

/-- 02.12: the global continuous minimal activity regulator. -/
def PhysicalGlobalData.push (G : PhysicalGlobalData N n T Λ) : C(ℝ≥0, Fin N → ℝ) :=
  horizonGluedPath (fun H ↦ (G.toFinite H).regulator (G.toFinite H).coupledHistory)
    (physicalGlobal_finite_regulator_compatible G)

/-- 02.12, constant-additive global push identification: for primitive
PhysicalGlobalData, the constructed continuous global regulator restricts to
the actual finite minimal regulator on every horizon, including both endpoints.
No regulator or agreement certificate is an input. -/
theorem physicalGlobal_push_eq (G : PhysicalGlobalData N n T Λ)
    (H t : ℝ≥0) (ht : t ≤ H) :
    G.push t = (G.toFinite H).regulator (G.toFinite H).coupledHistory
      ⟨t, t.property, ht⟩ := by
  exact horizonGluedValue_eq _ (physicalGlobal_finite_regulator_compatible G) H t ht

/-- 02.12: the native optional timed event on a finite horizon. -/
def PhysicalGlobalData.finiteEvent (G : PhysicalGlobalData N n T Λ)
    (H : ℝ≥0) (c : Bool) (j : ℕ) : Option (ℝ × Fin N) :=
  (((G.toFinite H).observe (G.toFinite H).coupledPath c).search j).event

/-- 02.12, constant-additive global records: the native event on H<=K is
exactly the event on K censored at H, retaining an event exactly at H. This
follows from independently constructed physical horizon agreement under the
primitive global data, without assuming common endogenous records. -/
theorem physicalGlobal_event_censor (G : PhysicalGlobalData N n T Λ)
    (H K : ℝ≥0) (h : H ≤ K) (c : Bool) (j : ℕ) :
    G.finiteEvent H c j = censorNativeEvent H (G.finiteEvent K c j) := by
  exact physical_coupled_horizon_records (G.toFinite K) ⟨H, H.property, h⟩ c j

/-- 02.12: the optional global event in a clock's j-th slot. An event is
present precisely when some finite horizon contains it. Censoring proves the
chosen event is independent of the witnessing horizon. -/
def PhysicalGlobalData.event (G : PhysicalGlobalData N n T Λ)
    (c : Bool) (j : ℕ) : Option (ℝ × Fin N) :=
  if h : ∃ p, ∃ H : ℝ≥0, G.finiteEvent H c j = some p then some h.choose else none

/-- 02.12, constant-additive global record identification: each finite
native record is exactly the global record censored at its horizon. All
assumptions are primitive PhysicalGlobalData; the optional global event's
choice is eliminated by the proved compatibility of finite native records. -/
theorem physicalGlobal_event_eq (G : PhysicalGlobalData N n T Λ)
    (H : ℝ≥0) (c : Bool) (j : ℕ) :
    G.finiteEvent H c j = censorNativeEvent H (G.event c j) := by
  unfold PhysicalGlobalData.event
  split_ifs with he
  · obtain ⟨K, hK⟩ := he.choose_spec
    rcases le_total H K with h | h
    · rw [physicalGlobal_event_censor G H K h c j, hK]
    · have hp : he.choose.1 ≤ (K : ℝ) :=
        (((G.toFinite K).observe (G.toFinite K).coupledPath c).search j).attained
          _ _ hK |>.2.1
      have hc := physicalGlobal_event_censor G K H h c j
      rw [hK] at hc
      cases hf : G.finiteEvent H c j with
      | none => simp [hf, censorNativeEvent] at hc
      | some q =>
        rw [hf] at hc
        by_cases hq : q.1 ≤ (K : ℝ)
        · have heq : he.choose = q := by simpa [censorNativeEvent, hq] using hc
          rw [← heq]
          change some he.choose =
            if he.choose.1 ≤ (H : ℝ) then some he.choose else none
          split_ifs with ht
          · rfl
          · exact False.elim (ht (hp.trans h))
        · simp [censorNativeEvent, hq] at hc
  · cases hf : G.finiteEvent H c j with
    | none => rfl
    | some p => exact False.elim (he ⟨p, H, hf⟩)

/-- 02.12, constant-additive global refractory counts: for each primitive
global realization, every nonnegative finite horizon and either native clock,
the set of its global events at or before H is finite with count at most
1+floor(H/pause). These are the actual native records, with endpoint hits
included, not a supplied sequence satisfying a separate spacing assumption. -/
theorem physicalGlobal_event_count (G : PhysicalGlobalData N n T Λ)
    (H : ℝ≥0) (c : Bool) :
    Set.Finite {j | censorNativeEvent H (G.event c j) ≠ none} ∧
      Set.ncard {j | censorNativeEvent H (G.event c j) ≠ none} ≤
        1 + ⌊(H : ℝ) / G.pause c⌋₊ := by
  simp only [← physicalGlobal_event_eq]
  exact native_schedule_finite_count ((G.toFinite H).observe (G.toFinite H).coupledPath c)

/-- 02.12, constant-additive global event domain: every recorded global
event has a nonnegative real time. The statement follows from attainment in
one native finite horizon under primitive PhysicalGlobalData. -/
theorem physicalGlobal_event_nonneg (G : PhysicalGlobalData N n T Λ)
    (c : Bool) (j : ℕ) (p : ℝ × Fin N) (he : G.event c j = some p) : 0 ≤ p.1 := by
  unfold PhysicalGlobalData.event at he
  split_ifs at he with hx
  · have hp : hx.choose = p := Option.some.inj he
    obtain ⟨H, hH⟩ := hx.choose_spec
    rw [hp] at hH
    have h := native_event_time_lower
      ((G.toFinite H).observe (G.toFinite H).coupledPath c) j p.1 p.2 hH
    exact (mul_nonneg (Nat.cast_nonneg j) (G.pause_pos c).le).trans h

end
end MindFormal
