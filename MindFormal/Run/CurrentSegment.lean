import MindFormal.Run.ResidualState
import Mathlib.Probability.Kernel.Composition.Prod
set_option linter.style.header false

/-! A constructed current-state segment kernel. A segment world supplies
primitive future inputs and its endpoint memory update. This file does not
assert that every homogeneous world has been represented this way, or that
the resulting segments splice to the previously constructed global run. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

structure CurrentSegmentProgram (A : Type*) (H : ℝ) (N n : A → ℕ) (T Λ : A → Type*)
    (Memory Source : Type*) [MeasurableSpace Memory] [MeasurableSpace Source]
    [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)] where
  horizon_nonneg : 0 ≤ H
  data : (a : A) → MindDriftData (Fin (N a)) (n a) (T a) (Λ a)
  regular : ∀ a, PhysicalCoefficientRegularity (data a)
  rate_nonneg : ∀ a l, 0 ≤ (data a).rate l
  driver : Source → (a : A) → C(HorizonTime H, MindState (Fin (N a)) (n a) (T a) (Λ a))
  driver_measurable : ∀ a, Measurable (fun ξ ↦ driver ξ a)
  driver_zero : ∀ ξ a, driver ξ a ⟨0, le_rfl, horizon_nonneg⟩ = 0
  driver_trace : ∀ ξ a t i l, mindTrace (driver ξ a t) i l = 0
  pause : A × Bool → ℝ
  pause_pos : ∀ c, 0 < pause c
  guard : (c : A × Bool) →
    C(PhysicalState (N c.1) (n c.1) (T c.1) (Λ c.1), Fin (N c.1) → ℝ)
  score : (c : A × Bool) →
    C(PhysicalState (N c.1) (n c.1) (T c.1) (Λ c.1), Fin (N c.1) → ℝ)
  world : Memory → Source → PhysicalGroupWorld A H N
  input_measurable : ∀ a, Measurable
    (fun p : ((Memory × Source) × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) ×
        HorizonTime H ↦
      (world p.1.1.1 p.1.1.2).read p.2 (fun b ↦ actionPast p.2 (p.1.2 (b,false)).val) a)
  nextMemory : (Memory × Source) × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) → Memory
  nextMemory_measurable : Measurable nextMemory

variable {A : Type*} [Fintype A] [Nonempty A] {H : ℝ} {N n : A → ℕ}
  {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {Memory Source : Type*} [MeasurableSpace Memory] [MeasurableSpace Source]

namespace CurrentSegmentProgram

abbrev State (_P : CurrentSegmentProgram A H N n T Λ Memory Source) :=
  CurrentGroupState A N n T Λ Memory

/-- Install the current physical arrays and durations as initial data.
Fresh drivers and future world inputs use only the displayed arguments. -/
def residual (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (p : P.State × Source) : ResidualGroupData A H N n T Λ where
  equations :=
    { horizon_nonneg := P.horizon_nonneg
      member := fun a ↦
        { data := P.data a
          regular := P.regular a
          rate_nonneg := P.rate_nonneg a
          start := (p.1.1 a).1
          driver := P.driver p.2 a
          driver_zero := P.driver_zero p.2 a
          driver_trace := P.driver_trace p.2 a
          pause := fun c ↦ P.pause (a,c)
          pause_pos := fun c ↦ P.pause_pos (a,c)
          guard := fun c ↦ P.guard (a,c)
          score := fun c ↦ P.score (a,c) }
      world := P.world p.1.2 p.2 }
  pulseRemaining := fun a ↦ (p.1.1 a).2.1
  releaseRemaining := fun c ↦ (p.1.1 c.1).2.2 c.2

omit [Fintype A] [Nonempty A] in
theorem response_measurable [Finite A]
    (P : CurrentSegmentProgram A H N n T Λ Memory Source) :
    Measurable (fun p : (P.State × Source) ×
      FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) ↦ (P.residual p.1).response p.2) := by
  apply residual_group_response_measurable P.residual P.horizon_nonneg P.data P.regular
    (fun _ _ ↦ rfl) P.pause (fun _ _ ↦ rfl)
  · intro a
    exact measurable_subtype_coe.comp (((measurable_pi_apply a).comp measurable_fst.fst).fst)
  · intro a
    exact (P.driver_measurable a).comp measurable_snd
  · intro a
    exact ((measurable_pi_apply a).comp measurable_fst.fst).snd.fst
  · intro a
    have hm : Measurable (fun p : ((P.State × Source) ×
        FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) × HorizonTime H ↦
        (P.world p.1.1.1.2 p.1.1.2).read p.2
          (fun b ↦ actionPast p.2 (p.1.2 (b,false)).val) a) :=
      (P.input_measurable a).comp
        (((measurable_fst.fst.fst.snd.prodMk measurable_fst.fst.snd).prodMk
          measurable_fst.snd).prodMk measurable_snd)
    convert hm using 1
    funext p
    rw [ResidualGroupData.input, physical_group_input, max_eq_left p.2.property.1]
    rfl

omit [Fintype A] [Nonempty A] in
theorem records_measurable [Finite A]
    (P : CurrentSegmentProgram A H N n T Λ Memory Source) :
    ∀ c, Measurable (fun p : (P.State × Source) ×
      FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) ↦
        nativeActionHistory ((P.residual p.1).flow.schedule p.2 c)) := by
  apply residual_group_prescribed_records_measurable P.residual P.horizon_nonneg
    P.pause P.pause_pos P.guard P.score (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    ?_ P.response_measurable
  intro c
  exact (measurable_pi_apply c.2).comp
    (((measurable_pi_apply c.1).comp measurable_fst.fst).snd.snd)

theorem constructed_measurable (P : CurrentSegmentProgram A H N n T Λ Memory Source) :
    Measurable (fun p ↦ (P.residual p).history) ∧
      Measurable (fun p ↦ (P.residual p).response (P.residual p).history) :=
  residual_group_constructed_measurable P.residual P.response_measurable P.records_measurable

/-- The computed endpoint retains arrays, pulse durations, release
durations and world memory. Complete records are outputs, never state fields. -/
def update (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (p : P.State × Source) : P.State :=
  (fun a ↦
    ((P.residual p).path a ⟨H, P.horizon_nonneg, le_rfl⟩,
      RetainedClock.remainingPulse H (P.pause (a,true)) (p.1.1 a).2.1
        ((P.residual p).history (a,true)).val,
      fun c ↦ RetainedClock.remainingRelease H (P.pause (a,c)) ((p.1.1 a).2.2 c)
        ((P.residual p).history (a,c)).val),
    P.nextMemory ((p.1.2, p.2), (P.residual p).history))

theorem update_measurable (P : CurrentSegmentProgram A H N n T Λ Memory Source) :
    Measurable P.update := by
  have hh := P.constructed_measurable.1
  have hx := P.constructed_measurable.2
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro a
    refine ((measurable_pi_apply a).comp
      ((ContinuousMap.measurable_eval ⟨H, P.horizon_nonneg, le_rfl⟩).comp hx)).prodMk
      (Measurable.prodMk ?_ ?_)
    · exact (RetainedClock.remainingPulse_measurable H (P.pause (a,true))).comp
        ((((measurable_pi_apply a).comp measurable_fst.fst).snd.fst).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply (a,true)).comp hh)))
    · apply Measurable.of_eval
      intro c
      exact (RetainedClock.remainingRelease_measurable H (P.pause (a,c))).comp
        (((measurable_pi_apply c).comp
          (((measurable_pi_apply a).comp measurable_fst.fst).snd.snd)).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply (a,c)).comp hh)))
  · exact P.nextMemory_measurable.comp ((measurable_fst.snd.prodMk measurable_snd).prodMk hh)

/-- A transition is computed from equations and the primitive source law;
no transition measure is a field of the program. This is a segment kernel.
Its identification as the original encounter chain is still a separate task. -/
def kernel (P : CurrentSegmentProgram A H N n T Λ Memory Source) (ν : Measure Source) :
    Kernel P.State P.State :=
  ((Kernel.id : Kernel P.State P.State).prod (Kernel.const P.State ν)).map P.update

instance kernel_markov (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (ν : Measure Source) [IsProbabilityMeasure ν] : IsMarkovKernel (P.kernel ν) :=
  Kernel.IsMarkovKernel.map _ P.update_measurable

theorem kernel_apply (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (ν : Measure Source) [SFinite ν] (s : P.State) :
    P.kernel ν s = ν.map (fun ξ ↦ P.update (s,ξ)) := by
  rw [kernel, Kernel.map_apply _ P.update_measurable, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map P.update_measurable measurable_prodMk_left]
  rfl

end CurrentSegmentProgram
end
end MindFormal
