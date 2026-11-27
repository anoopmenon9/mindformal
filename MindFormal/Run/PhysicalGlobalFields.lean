import MindFormal.Run.PhysicalBrownianRun
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.12: real-time global physical state, constant at zero before time zero. -/
def PhysicalGlobalData.realPath (G : PhysicalGlobalData N n T Λ) :
    C(ℝ, PhysicalState N n T Λ) :=
  ⟨fun t ↦ G.path t.toNNReal, G.path.continuous.comp (by fun_prop)⟩

/-- 02.12: real-time global state arrays, including signed W and v. -/
def PhysicalGlobalData.state (G : PhysicalGlobalData N n T Λ) :
    C(ℝ, MindState (Fin N) n T Λ) :=
  ⟨fun t ↦ (G.realPath t).val, continuous_subtype_val.comp G.realPath.continuous⟩

/-- 02.12: real-time global minimal activity push. -/
def PhysicalGlobalData.realPush (G : PhysicalGlobalData N n T Λ) : C(ℝ, Fin N → ℝ) :=
  ⟨fun t ↦ G.push t.toNNReal, G.push.continuous.comp (by fun_prop)⟩

/-- 02.12, constant-additive CompleteRun.continuous and nonnegative:
for the constructed global state arrays from primitive PhysicalGlobalData,
all activity/relation/value/trace coordinates are continuous on Ici 0 and
activity/traces are nonnegative there. W/v retain their signs. Global path
construction, not assumed compatible candidate paths, discharges these fields. -/
theorem physicalGlobal_coordinate_fields (G : PhysicalGlobalData N n T Λ) :
    ((∀ i, ContinuousOn (fun t ↦ mindActivity (G.state t) i) (Ici 0)) ∧
      (∀ i j, ContinuousOn (fun t ↦ mindRelation (G.state t) i j) (Ici 0)) ∧
      (∀ i b a, ContinuousOn (fun t ↦ mindValue (G.state t) i b a) (Ici 0)) ∧
      (∀ i l, ContinuousOn (fun t ↦ mindTrace (G.state t) i l) (Ici 0))) ∧
    (∀ t : ℝ, 0 ≤ t →
      (∀ i, 0 ≤ mindActivity (G.state t) i) ∧
      (∀ i l, 0 ≤ mindTrace (G.state t) i l)) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact (continuous_apply _ |>.comp G.state.continuous).continuousOn
  · intro i j
    exact (continuous_apply _ |>.comp G.state.continuous).continuousOn
  · intro i b a
    exact (continuous_apply _ |>.comp G.state.continuous).continuousOn
  · intro i l
    exact (continuous_apply _ |>.comp G.state.continuous).continuousOn
  · intro t _
    exact (G.realPath t).property

/-- 02.12, constant-additive global reflection: from primitive global
physical data, the actual continuous global push starts at zero, is monotone,
and is flat on every closed interval of strictly positive activity. Restrict
to the right endpoint and use the independently constructed finite regulator;
no global regulator property is an assumption. -/
theorem physicalGlobal_push_properties (G : PhysicalGlobalData N n T Λ) (i : Fin N) :
    G.push 0 i = 0 ∧ Monotone (fun t ↦ G.push t i) ∧
      ∀ a b : ℝ≥0, a ≤ b →
        (∀ t ∈ Icc a b, 0 < mindActivity (G.path t).val i) →
        G.push a i = G.push b i := by
  refine ⟨?_, ?_, ?_⟩
  · rw [physicalGlobal_push_eq G 0 0 le_rfl]
    exact (physical_regulator_properties (G.toFinite 0) (G.toFinite 0).coupledHistory i).1
  · intro a b hab
    change G.push a i ≤ G.push b i
    rw [physicalGlobal_push_eq G b a hab, physicalGlobal_push_eq G b b le_rfl]
    exact (physical_regulator_properties (G.toFinite b) (G.toFinite b).coupledHistory i).2.2.1 hab
  · intro a b hab hp
    rw [physicalGlobal_push_eq G b a hab, physicalGlobal_push_eq G b b le_rfl]
    apply (physical_regulator_properties (G.toFinite b)
      (G.toFinite b).coupledHistory i).2.2.2 _ _ hab
    intro t ht
    have h := hp (⟨t, t.property.1⟩ : ℝ≥0) ⟨ht.1, ht.2⟩
    rw [physicalGlobal_path_eq G b ⟨t, t.property.1⟩ t.property.2] at h
    exact h

/-- 02.12, constant-additive CompleteRun.reflection: the constructed real
push and activity arrays satisfy precisely zero start, continuous/monotone on
Ici 0 and flatness on positive-activity intervals. The only hypotheses are
PhysicalGlobalData. Time extension to negatives has no effect on this field. -/
theorem physicalGlobal_reflection_field (G : PhysicalGlobalData N n T Λ) (i : Fin N) :
    G.realPush 0 i = 0 ∧ ContinuousOn (fun t ↦ G.realPush t i) (Ici 0) ∧
      MonotoneOn (fun t ↦ G.realPush t i) (Ici 0) ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        (∀ t ∈ Icc a b, 0 < mindActivity (G.state t) i) →
        G.realPush a i = G.realPush b i := by
  have h := physicalGlobal_push_properties G i
  refine ⟨?_, (continuous_apply _ |>.comp G.realPush.continuous).continuousOn, ?_, ?_⟩
  · simpa [PhysicalGlobalData.realPush] using h.1
  · intro a _ b _ hab
    exact h.2.1 (Real.toNNReal_le_toNNReal hab)
  · intro a b ha hab hp
    apply h.2.2 a.toNNReal b.toNNReal (Real.toNNReal_le_toNNReal hab)
    intro t ht
    have hreal : (t : ℝ) ∈ Icc a b := by
      constructor
      · simpa only [Real.coe_toNNReal a ha] using (show (a.toNNReal : ℝ) ≤ (t : ℝ) from ht.1)
      · simpa only [Real.coe_toNNReal b (ha.trans hab)] using
          (show (t : ℝ) ≤ (b.toNNReal : ℝ) from ht.2)
    simpa only [PhysicalGlobalData.state, PhysicalGlobalData.realPath,
      ContinuousMap.coe_mk, Real.toNNReal_coe] using hp t hreal

/-- 02.12, constant-additive CompleteRun.native_action's actual field:
positive action pause and continuity of the masked output qualification read
on the constructed global physical path follow from primitive positive pauses
and continuous physical IV/V reads. Native record existence, censoring and
stopping are additional proved outputs, not hidden in this continuity field. -/
theorem physicalGlobal_native_action_field (G : PhysicalGlobalData N n T Λ) :
    0 < G.pause false ∧ ∀ i, ContinuousOn
      (fun t ↦ if G.reads.outputs i then
        G.reads.output (physicalReadState i (G.realPath t)) - G.reads.actionBar else -1)
      (Ici 0) := by
  refine ⟨G.pause_pos false, ?_⟩
  intro i
  exact ((continuous_apply i).comp ((G.reads.guards false).continuous.comp
    G.realPath.continuous)).continuousOn

end
end MindFormal
