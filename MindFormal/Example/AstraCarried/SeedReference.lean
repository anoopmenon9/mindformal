import MindFormal.Example.AstraCarried.ReferenceEquation
import MindFormal.Example.AstraCarried.BlankState

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N : ℕ}

/-- An ideal comparison seed. Physical pulses approximate its activity;
the trace in comparisons is always the actual carried reference trace. -/
def seedState (W : RelationBank N) (a r : Fin N → ℝ) : CoholdingExample.State N
  | .inl ij => W ij
  | .inr (.inl i) => a i
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr il)) => r il.1

theorem seedState_physical (W : RelationBank N) (a r : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, 0 ≤ r i) : PhysicalMindState (seedState W a r) :=
  ⟨ha,fun i _ ↦ hr i⟩

theorem activityLift_zero (P : Parameters) (W : RelationBank N) (r : Fin N → ℝ)
    (x : ℝ → Fin N → ℝ) : activityLift P W r x 0 = seedState W (x 0) r := by
  ext c
  rcases c with ij | (i | (iba | il)) <;> simp [activityLift, seedState, expConv_zero]

/-- The comparison's activity is independent of its carried trace. D4
is still solved with that trace in the full state; the proof embeds the
derived activity integral and invokes full physical uniqueness. -/
theorem reference_activity_trace (P : Parameters) (W : RelationBank N)
    (U : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i) (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i)
    (r : Fin N → ℝ) (hr : ∀ i, 0 ≤ r i) (H : ℝ≥0) (t : HorizonTime (H : ℝ)) :
    mindActivity (referencePath (Calendar.constant U hU) P
      ⟨seedState W a r,seedState_physical W a r ha hr⟩ H t) =
    mindActivity (referencePath (Calendar.constant U hU) P
      ⟨seedState W a 0,seedState_physical W a 0 ha (fun _ ↦ le_rfl)⟩ H t) := by
  let C := Calendar.constant U hU
  let z0 : PhysicalState N 1 Unit Unit :=
    ⟨seedState W a 0,seedState_physical W a 0 ha (fun _ ↦ le_rfl)⟩
  let R := C.reference P z0
  let x := fun s ↦ mindActivity (R.state s)
  have hx : Continuous x := by
    apply continuous_pi
    intro i
    exact (continuous_apply _).comp R.state.continuous
  have hxn : ∀ s, 0 ≤ s → ∀ i, 0 ≤ x s i :=
    fun s hs ↦ ((physicalGlobal_coordinate_fields R).2 s hs).1
  have hx0 : x 0 = a := by
    dsimp only [x]
    rw [physicalGlobal_state_zero]
    rfl
  have he : ∀ s, 0 ≤ s → ∀ i, x s i = x 0 i +
      ∫ q in (0 : ℝ)..s, (P.ν : ℝ) * (heldTarget W U (x q) i - x q i) := by
    intro s hs i
    rw [hx0]
    exact reference_activity_integral C P z0 i hs
  have hlift := referencePath_eq_activityLift P W r hr hx hxn U hU he H
  have hz : (⟨activityLift P W r x 0,
      activityLift_physical P W r hr hx hxn le_rfl⟩ : PhysicalState N 1 Unit Unit) =
      ⟨seedState W a r,seedState_physical W a r ha hr⟩ := by
    apply Subtype.ext
    change activityLift P W r x 0 = seedState W a r
    rw [activityLift_zero,hx0]
  dsimp only at hlift
  rw [hz] at hlift
  rw [hlift t,referencePath_eval]
  rfl

theorem reference_activity_trace_global (P : Parameters) (W : RelationBank N)
    (U : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i) (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i)
    (r : Fin N → ℝ) (hr : ∀ i, 0 ≤ r i) {t : ℝ} (ht : 0 ≤ t) :
    mindActivity (((Calendar.constant U hU).reference P
      ⟨seedState W a r,seedState_physical W a r ha hr⟩).state t) =
    mindActivity (((Calendar.constant U hU).reference P
      ⟨seedState W a 0,seedState_physical W a 0 ha (fun _ ↦ le_rfl)⟩).state t) := by
  have hh := reference_activity_trace P W U hU a ha r hr ⟨t,ht⟩ ⟨t,ht,le_rfl⟩
  simpa only [referencePath_eval] using hh

end
end MindFormal.AstraCarried
