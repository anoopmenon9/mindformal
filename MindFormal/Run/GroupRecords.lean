import MindFormal.Run.EncounterKernel
import MindFormal.Run.NativeRecordSpace
set_option linter.style.header false

namespace MindFormal
noncomputable section
open MeasureTheory
variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [DecidableEq A] [Nonempty A]
  {H : ℝ} {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]

/-- The actual joint focus or action slot of the constructed finite group. -/
def PhysicalGroupData.record (D : PhysicalGroupData A H N n T Λ) (c : Bool)
    (k : ℕ) : (a : A) → ActionSlot (Fin (N a)) := fun a ↦ (D.history (a,c)).val.val k

omit [DecidableEq A] in
/-- Once the prescribed-history native response is jointly measurable,
the finite causal assembly proves measurability of the actual joint record.
The hypothesis concerns prescribed records, never a coupled fixed point. -/
theorem physical_group_record_measurable
    (D : Ω → PhysicalGroupData A H N n T Λ)
    (prescribedRecordMeasurable : ∀ c, Measurable
      (fun p : Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) ↦
        nativeActionHistory ((D p.1).flow.schedule p.2 c))) (c : Bool) (k : ℕ) :
    Measurable (fun ω ↦ (D ω).record c k) := by
  have hm := FiniteClocks.finite_chosen_history_measurable
    (fun ω ↦ (D ω).flow) prescribedRecordMeasurable
  apply Measurable.of_eval
  intro a
  exact (measurable_pi_apply k).comp (measurable_subtype_coe.comp
    (measurable_subtype_coe.comp ((measurable_pi_apply (a,c)).comp hm)))

/-- Push the constructed group through the joint native labels, retaining
the no-act label in every member. This law makes no product assumption. -/
def PhysicalGroupData.labelLaw (D : Ω → PhysicalGroupData A H N n T Λ)
    (prescribedRecordMeasurable : ∀ c, Measurable
      (fun p : Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) ↦
        nativeActionHistory ((D p.1).flow.schedule p.2 c)))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Bool) (k : ℕ) :
    MarkedMass ((a : A) → Fin (N a) ⊕ Unit) :=
  MarkedMass.ofLaw μ (fun ω a ↦ ((D ω).record c k a).2)
    (Measurable.of_eval (fun a ↦
      (measurable_pi_apply a |>.comp (physical_group_record_measurable D
        prescribedRecordMeasurable c k)).snd))

end
end MindFormal
