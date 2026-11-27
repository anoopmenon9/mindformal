import MindFormal.Run.PhysicalCausality
import MindFormal.Run.CoupledAssembly
import MindFormal.Run.HistoryPulse
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

/-- 02.12: physical states carry only activity/trace sign restrictions;
the complete relation and value arrays remain signed. -/
abbrev PhysicalState (N n : ℕ) (T Λ : Type*) :=
  {s : MindState (Fin N) n T Λ // PhysicalMindState s}

/-- 02.12: one realization of the strict-past world on a finite horizon.
Each valid prescribed history has its own finite bound. No uniform bound over
histories, endogenous history, solution, or compatibility is assumed. The
common probability-one world hypothesis supplies these data simultaneously. -/
structure PhysicalWorld (H : ℝ) (N : ℕ) where
  read : ℝ → FiniteActionHistory (Fin N) → Fin N → ℝ
  measurable : ∀ h, ChronologicalHistory h →
    Measurable (fun t : ℝ ↦ read (max t 0) (actionPast (max t 0) h))
  nonnegative : ∀ h, ChronologicalHistory h → ∀ t ∈ Icc 0 H,
    0 ≤ read t (actionPast t h)
  bounded : ∀ h, ChronologicalHistory h → ∃ U : ℝ, 0 ≤ U ∧
    ∀ t ∈ Icc 0 H, ‖read t (actionPast t h)‖ ≤ U

/-- 02.12: the real-time measurable extension of a prescribed-history input. -/
def PhysicalWorld.input {H : ℝ} {N : ℕ} (W : PhysicalWorld H N)
    (h : FiniteActionHistory (Fin N)) (t : ℝ) : Fin N → ℝ :=
  W.read (max t 0) (actionPast (max t 0) h)

/-- 02.12: strict-past agreement of two finite histories gives input
agreement on [0,a) for any PhysicalWorld, without continuity of the world in
time or history. The inputs are the actual fixed-history continuations used
by the constant-amplitude physical solver. -/
theorem physicalWorld_input_before {H a : ℝ} {N : ℕ} (W : PhysicalWorld H N)
    (h k : FiniteActionHistory (Fin N)) (he : actionPast a h = actionPast a k) :
    EqOn (W.input h) (W.input k) (Ico 0 a) := by
  intro t ht
  have hp := congrArg (actionPast t) he
  simp only [actionPast_comp, min_eq_left ht.2.le] at hp
  simp only [PhysicalWorld.input, max_eq_left ht.1, hp]

/-- 02.12: data for the physical coupled constructor. All original drift
terms are retained. Regularity is on physical domains; rates are nonnegative;
the start is physical; the continuous additive driver starts at zero and has
zero trace loading. This is the constant-amplitude class. Two positive pauses
and continuous physical-state qualification reads define the native clocks;
the paper's particular reads are instantiated separately. Scores determine
maximality and fixed finite-index priority and need no continuity here. -/
structure PhysicalCouplingData (H : ℝ) (N n : ℕ) (T Λ : Type*)
    [Fintype T] [Fintype Λ] where
  horizon_nonneg : 0 ≤ H
  data : MindDriftData (Fin N) n T Λ
  regular : PhysicalCoefficientRegularity data
  rate_nonneg : ∀ l, 0 ≤ data.rate l
  start : PhysicalState N n T Λ
  driver : C(HorizonTime H, MindState (Fin N) n T Λ)
  driver_zero : driver ⟨0, le_rfl, horizon_nonneg⟩ = 0
  driver_trace : ∀ t i l, mindTrace (driver t) i l = 0
  world : PhysicalWorld H N
  pause : Bool → ℝ
  pause_pos : ∀ c, 0 < pause c
  guard : Bool → C(PhysicalState N n T Λ, Fin N → ℝ)
  score : Bool → PhysicalState N n T Λ → Fin N → ℝ

variable {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.12: for every PhysicalCouplingData and pair of prescribed valid
finite histories, the original reflected equation has a unique continuous
physical solution. The histories supply only world input and half-open pulse;
their native consistency is neither assumed nor needed. Full physical-domain
regularity and constant-additive-driver hypotheses are exactly the data fields. -/
theorem physical_response_exists (D : PhysicalCouplingData H N n T Λ)
    (h : ClockHistories N) :
    ∃! x : C(HorizonTime H, MindState (Fin N) n T Λ),
      PhysicalFixedSolution D.horizon_nonneg D.data (D.world.input (h false).val)
        (historyPulse (D.pause true) (h true).val) D.start.val D.driver x := by
  obtain ⟨U,hU,hb⟩ := D.world.bounded (h false).val (h false).property
  exact physicalDrift_nonexplosion D.data D.regular D.rate_nonneg D.horizon_nonneg hU
    _ _ (D.world.measurable _ (h false).property) (historyPulse_measurable _ _)
    (fun t ht ↦ by simpa only [PhysicalWorld.input,max_eq_left ht.1] using hb t ht)
    (fun t ht ↦ by simpa only [PhysicalWorld.input,max_eq_left ht.1] using
      D.world.nonnegative _ (h false).property t ht)
    (fun t _ i ↦ historyPulse_binary _ _ t i) D.start.val D.start.property
    D.driver D.driver_zero D.driver_trace

/-- 02.12: the unique actual given-history physical response, selected from
the proved existence theorem. It includes all I--III/D4 coordinates. -/
def PhysicalCouplingData.response (D : PhysicalCouplingData H N n T Λ)
    (h : ClockHistories N) : C(HorizonTime H, MindState (Fin N) n T Λ) :=
  Classical.choose (physical_response_exists D h)

/-- 02.12: the constructed response satisfies the original physical
equation for any pair of valid finite histories and all the explicit physical
constant-amplitude data hypotheses. This specification follows from existence,
not an oracle field or a postulated coupled solution. -/
theorem physical_response_spec (D : PhysicalCouplingData H N n T Λ) (h : ClockHistories N) :
    PhysicalFixedSolution D.horizon_nonneg D.data (D.world.input (h false).val)
      (historyPulse (D.pause true) (h true).val) D.start.val D.driver (D.response h) := by
  exact (Classical.choose_spec (physical_response_exists D h)).1

/-- 02.12: the response as a continuous physical-state-valued path. -/
def PhysicalCouplingData.physicalPath (D : PhysicalCouplingData H N n T Λ)
    (h : ClockHistories N) : C(HorizonTime H, PhysicalState N n T Λ) :=
  ⟨fun t ↦ ⟨D.response h t, (physical_response_spec D h).2.1 t⟩,
    (D.response h).continuous.subtype_mk _⟩

/-- 02.12: strict-past agreement of both prescribed records implies
agreement of their actual physical responses through a. All assumptions are
the physical constant-amplitude data, valid finite histories and a in [0,H].
The world and pulse agreements are proved, then original-equation uniqueness
on [0,a] is applied. No path/record compatibility is an input. -/
theorem physical_response_causal (D : PhysicalCouplingData H N n T Λ)
    (h k : ClockHistories N) (a : HorizonTime H)
    (he : ∀ c, actionPast a (h c).val = actionPast a (k c).val) :
    ∀ t : HorizonTime H, t ≤ a → D.physicalPath h t = D.physicalPath k t := by
  obtain ⟨U,hU,hb⟩ := D.world.bounded (k false).val (k false).property
  have heq := physicalSolution_prefix_causal D.data D.regular D.rate_nonneg
    D.horizon_nonneg hU a
    (D.world.input (h false).val) (historyPulse (D.pause true) (h true).val)
    (D.world.input (k false).val) (historyPulse (D.pause true) (k true).val)
    (D.world.measurable _ (k false).property) (historyPulse_measurable _ _)
    (fun t ht ↦ by
      simpa only [PhysicalWorld.input,max_eq_left ht.1] using
        (hb t ⟨ht.1,ht.2.trans a.property.2⟩))
    (fun t ht ↦ by
      simpa only [PhysicalWorld.input,max_eq_left ht.1] using
        (D.world.nonnegative _ (k false).property t ⟨ht.1,ht.2.trans a.property.2⟩))
    (fun t _ i ↦ historyPulse_binary _ _ t i)
    (physicalWorld_input_before D.world _ _ (he false))
    (fun t ht ↦ historyPulse_before _ _ _ (he true) ht.2)
    D.start.val D.start.property D.driver (D.response h) (D.response k)
    D.driver_zero D.driver_trace (physical_response_spec D h) (physical_response_spec D k)
  intro t ht
  apply Subtype.ext
  exact congrArg (fun f : C(HorizonTime (a : ℝ), MindState (Fin N) n T Λ) ↦
    f ⟨t,t.property.1,ht⟩) heq

/-- 02.12: the abstract induction's flow is supplied by the original
physical equation, with its causality PROVED. No coupled run is a field. -/
def PhysicalCouplingData.flow (D : PhysicalCouplingData H N n T Λ) :
    CoupledFlow H N (PhysicalState N n T Λ) where
  horizon_nonneg := D.horizon_nonneg
  pause := D.pause
  pause_pos := D.pause_pos
  guard := D.guard
  score := D.score
  path := D.physicalPath
  causal := physical_response_causal D

end
end MindFormal
