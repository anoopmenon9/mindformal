import MindFormal.Run.CoupledUniqueness
import MindFormal.Run.PhysicalNativeReads
import MindFormal.Run.PhysicalEndpointInvariance
import MindFormal.Run.CoupledEquations
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory

variable {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.12: forget only the sign proofs of a continuous physical path. -/
def physicalPathValue (x : C(HorizonTime H, PhysicalState N n T Λ)) :
    C(HorizonTime H, MindState (Fin N) n T Λ) :=
  ⟨fun t ↦ (x t).val, continuous_subtype_val.comp x.continuous⟩

/-- 02.12: the actual native schedules observed on any candidate path,
without assuming that path solves the physical equation. -/
def PhysicalCouplingData.observe (D : PhysicalCouplingData H N n T Λ)
    (x : C(HorizonTime H, PhysicalState N n T Λ)) (c : Bool) :=
  nativeScheduleOfPaths (fun t ↦ D.guard c (x.IccExtend D.horizon_nonneg t))
    (fun t ↦ D.score c (x.IccExtend D.horizon_nonneg t)) H (D.pause c)
    (D.pause_pos c) (fun _ ↦ by fun_prop)

/-- 02.12: the predicate for an arbitrary finite coupled solution: the
original reflected I--III/D4 equation with its own histories, and both histories
are its own native timed records. This defines candidates, not a uniqueness axiom. -/
def PhysicalCoupledSolution (D : PhysicalCouplingData H N n T Λ)
    (x : C(HorizonTime H, PhysicalState N n T Λ)) (h : ClockHistories N) : Prop :=
  PhysicalFixedSolution D.horizon_nonneg D.data (D.world.input (h false).val)
    (historyPulse (D.pause true) (h true).val) D.start.val D.driver (physicalPathValue x) ∧
  ∀ c, (h c).val = nativeActionHistory (D.observe x c)

/-- 02.12: the actual uniquely constructed pair of endogenous histories. -/
def PhysicalCouplingData.coupledHistory (D : PhysicalCouplingData H N n T Λ) :
    ClockHistories N := Classical.choose (coupled_assembly_unique D.flow)

/-- 02.12: the unique coupled physical path, selected from the proved
terminating construction. Measurability of this selection is separate. -/
def PhysicalCouplingData.coupledPath (D : PhysicalCouplingData H N n T Λ) :
    C(HorizonTime H, PhysicalState N n T Λ) := D.physicalPath D.coupledHistory

/-- 02.12: the selected histories are their response's own native records.
All PhysicalCouplingData hypotheses are used: finite coordinates, physical
primitive regularity/nonnegative rates and start, strict-past world with each
valid history's measurable bounded nonnegative input, continuous guards,
positive pauses and continuous zero-start additive driver with zero trace
loading. There is no history-consistency premise. -/
theorem physical_coupled_history_spec (D : PhysicalCouplingData H N n T Λ) :
    ∀ c, (D.coupledHistory c).val = nativeActionHistory (D.flow.schedule D.coupledHistory c) := by
  exact (Classical.choose_spec (coupled_assembly_unique D.flow)).1

/-- 02.12: for every full PhysicalCouplingData in the constant-additive
class, the selected path and history satisfy the original reflected equation
and both native record rules. This constructs the finite coupled solution;
it assumes neither a candidate solution nor native consistency. -/
theorem physical_coupled_solution (D : PhysicalCouplingData H N n T Λ) :
    PhysicalCoupledSolution D D.coupledPath D.coupledHistory := by
  exact ⟨physical_response_spec D D.coupledHistory, physical_coupled_history_spec D⟩

/-- 02.12: any continuous physical candidate satisfying the original
fixed-history equation equals the response to those histories. Assumptions
are the full physical constant-additive data, valid finite histories and the
candidate equation; native consistency is not needed for this local step. -/
theorem physical_candidate_response (D : PhysicalCouplingData H N n T Λ)
    (x : C(HorizonTime H, PhysicalState N n T Λ)) (h : ClockHistories N)
    (hx : PhysicalFixedSolution D.horizon_nonneg D.data (D.world.input (h false).val)
      (historyPulse (D.pause true) (h true).val) D.start.val D.driver (physicalPathValue x)) :
    x = D.physicalPath h := by
  have he := (Classical.choose_spec (physical_response_exists D h)).2 _ hx
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  exact congrArg (fun f : C(HorizonTime H, MindState (Fin N) n T Λ) ↦ f t) he

/-- 02.12: every arbitrary continuous physical solution with its own
native histories equals the assembled run, including the whole timed history
pair. Full PhysicalCouplingData assumptions and the candidate's original
equation/native rules are the premises. Fixed-history uniqueness first
identifies its response, then the earliest differing event induction proves
history equality. No cross-run path, record, input or mode agreement is
assumed. This theorem covers constant additive amplitudes and the ordinary floor. -/
theorem physical_coupled_unique (D : PhysicalCouplingData H N n T Λ)
    (x : C(HorizonTime H, PhysicalState N n T Λ)) (h : ClockHistories N)
    (hx : PhysicalCoupledSolution D x h) :
    h = D.coupledHistory ∧ x = D.coupledPath := by
  have hresponse := physical_candidate_response D x h hx.1
  have hr : ∀ c, (h c).val = nativeActionHistory (D.flow.schedule h c) := by
    have hr : ∀ c, (h c).val = nativeActionHistory (D.observe x c) := hx.2
    rw [hresponse] at hr
    exact hr
  have hh := coupled_history_unique D.flow h D.coupledHistory hr
    (physical_coupled_history_spec D)
  exact ⟨hh, hresponse.trans (congrArg D.physicalPath hh)⟩

/-- 02.12: arbitrary finite coupled solutions with the same full
constant-additive physical data have identical paths, timed records and
canonical minimal regulators. Each candidate supplies only its own equation
and native rules; equality of different endogenous histories is concluded.
The regulator is the running floor push of the candidate's integrated free
input, identified through physical_candidate_response. -/
theorem physical_coupled_pair_unique (D : PhysicalCouplingData H N n T Λ)
    (x y : C(HorizonTime H, PhysicalState N n T Λ)) (h k : ClockHistories N)
    (hx : PhysicalCoupledSolution D x h) (hy : PhysicalCoupledSolution D y k) :
    x = y ∧ h = k ∧ D.regulator h = D.regulator k := by
  have hx' := physical_coupled_unique D x h hx
  have hy' := physical_coupled_unique D y k hy
  have hh := hx'.1.trans hy'.1.symm
  exact ⟨hx'.2.trans hy'.2.symm, hh, congrArg D.regulator hh⟩

/-- 02.12: a candidate using any of the four endpoint conventions is
a standard coupled solution. Full physical constant-additive data, its own
native records and its original equation with that endpoint pulse suffice.
Time-null mode transfer is derived on the candidate's own record, before
any comparison with another run; no equality of independent records is assumed. -/
theorem physical_endpoint_candidate (D : PhysicalCouplingData H N n T Λ)
    (x : C(HorizonTime H, PhysicalState N n T Λ)) (h : ClockHistories N) (l r : Bool)
    (hr : ∀ c, (h c).val = nativeActionHistory (D.observe x c))
    (hx : PhysicalFixedSolution D.horizon_nonneg D.data (D.world.input (h false).val)
      (nativeEndpointPulse (D.observe x true) l r) D.start.val D.driver (physicalPathValue x)) :
    PhysicalCoupledSolution D x h := by
  refine ⟨?_, hr⟩
  have hs := physicalSolution_mode_ae_transfer D.horizon_nonneg D.data _ _ _
    (nativeEndpointPulse_ae (D.observe x true) l r) D.start.val D.driver _ hx
  have hq : historyPulse (D.pause true) (h true).val = nativeFocusPulse (D.observe x true) := by
    rw [hr true]
    exact historyPulse_native _
  rwa [← hq] at hs

/-- 02.12: independently supplied coupled solutions using any two of the
four endpoint conventions have identical state, native histories and minimal
regulators. Both candidates obey their own original physical equation and
native rules under the same full PhysicalCouplingData; their endpoint choices
are arbitrary. No shared-record assumption enters. Constant additive loading
and the ordinary activity floor are the restriction. -/
theorem physical_coupled_endpoint_unique (D : PhysicalCouplingData H N n T Λ)
    (x y : C(HorizonTime H, PhysicalState N n T Λ)) (h k : ClockHistories N)
    (l r l' r' : Bool)
    (hr : ∀ c, (h c).val = nativeActionHistory (D.observe x c))
    (hk : ∀ c, (k c).val = nativeActionHistory (D.observe y c))
    (hx : PhysicalFixedSolution D.horizon_nonneg D.data (D.world.input (h false).val)
      (nativeEndpointPulse (D.observe x true) l r) D.start.val D.driver (physicalPathValue x))
    (hy : PhysicalFixedSolution D.horizon_nonneg D.data (D.world.input (k false).val)
      (nativeEndpointPulse (D.observe y true) l' r') D.start.val D.driver (physicalPathValue y)) :
    x = y ∧ h = k ∧ D.regulator h = D.regulator k := by
  exact physical_coupled_pair_unique D x y h k
    (physical_endpoint_candidate D x h l r hr hx)
    (physical_endpoint_candidate D y k l' r' hk hy)

end
end MindFormal
