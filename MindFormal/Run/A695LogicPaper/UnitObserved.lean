import MindFormal.Run.A695LogicPaper.UnitAdmission
import MindFormal.Run.GroupsWorld.CompleteNative

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Units
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- The same original-ground paths in new hidden units. Every entering
release and every still-active pulse is retained literally. -/
def observed (r : ObservedContinuation μ ℱ A N n V Λ J) (a : ℝ) (ha : 0 < a) :
    ObservedContinuation μ ℱ A N n V Λ J where
  member b := UnitTransport.rescale (r.member b) a ha
  pause_positive := r.pause_positive
  release := r.release
  release_measurable := r.release_measurable
  pulseRemaining := r.pulseRemaining
  pulse_measurable := r.pulse_measurable
  path b t ω := UnitTransport.state a (r.path b t ω)
  adapted b t := (UnitTransport.stateLinear a).continuous.comp_stronglyMeasurable
    (r.adapted b t)
  continuous b ω := (UnitTransport.stateLinear a).continuous.comp (r.continuous b ω)
  physical := by
    filter_upwards [r.physical] with ω hp b t
    exact (UnitTransport.state_physical a _).mpr (hp b t)
  push b t ω := UnitTransport.state a (r.push b t ω)
  push_adapted b t := (UnitTransport.stateLinear a).continuous.comp_stronglyMeasurable
    (r.push_adapted b t)
  push_continuous b ω := (UnitTransport.stateLinear a).continuous.comp (r.push_continuous b ω)
  input := r.input
  input_progressive := r.input_progressive
  input_locallyBounded := r.input_locallyBounded
  input_nonnegative := r.input_nonnegative
  input_sensed := r.input_sensed

/-- Carried searches preserve every full slot and every absence marker,
including ties, inherited first releases and all subsequent releases. -/
theorem records (r : ObservedContinuation μ ℱ A N n V Λ J)
    (a : ℝ) (ha : 0 < a) (H : ℝ≥0) (ω : Ω) (b : A) :
    (observed r a ha).records H ω b = r.records H ω b := by
  funext c
  apply Subtype.ext
  symm
  apply native_history_order_eq
    (carriedPathSchedule (UnitTransport.rescale (r.member b) a ha).reads
      (r.member b).pause (r.pause_positive b) (r.release b ω) H.property
      (processPath ((observed r a ha).continuous b) H ω) c)
    (carriedPathSchedule (r.member b).reads (r.member b).pause
      (r.pause_positive b) (r.release b ω) H.property
      (processPath (r.continuous b) H ω) c)
  · intro t ht i
    have he (z : C(HorizonTime (H : ℝ), MindState (Fin (N b)) (n b) (V b) (Λ b))) :
        (retractPath z).IccExtend H.property t = retractPath z ⟨t, ht⟩ :=
      Set.IccExtend_val H.property (retractPath z) ⟨t, ht⟩
    change 0 ≤ min ((_ : Fin (N b) → ℝ) i) (t-r.release b ω c) ↔
      0 ≤ min ((_ : Fin (N b) → ℝ) i) (t-r.release b ω c)
    erw [he _, he _]
    change 0 ≤ min ((UnitTransport.rescale (r.member b) a ha).reads.guards c
      (physicalRetract (UnitTransport.state a (r.path b t.toNNReal ω))) i) _ ↔ _
    rw [UnitTransport.guards]
    rfl
  · intro t ht i j
    have he (z : C(HorizonTime (H : ℝ), MindState (Fin (N b)) (n b) (V b) (Λ b))) :
        (retractPath z).IccExtend H.property t = retractPath z ⟨t, ht⟩ :=
      Set.IccExtend_val H.property (retractPath z) ⟨t, ht⟩
    change _ ≤ _ ↔ _ ≤ _
    erw [he _, he _]
    change (UnitTransport.rescale (r.member b) a ha).reads.scores c
      (physicalRetract (UnitTransport.state a (r.path b t.toNNReal ω))) i ≤
      (UnitTransport.rescale (r.member b) a ha).reads.scores c
      (physicalRetract (UnitTransport.state a (r.path b t.toNNReal ω))) j ↔ _
    rw [UnitTransport.scores]
    rfl

theorem mode (r : ObservedContinuation μ ℱ A N n V Λ J)
    (a : ℝ) (ha : 0 < a) (t : ℝ≥0) (ω : Ω) :
    (observed r a ha).rawMode t ω = r.rawMode t ω := by
  funext b
  unfold ObservedContinuation.rawMode
  rw [records]
  rfl

/-- A history-dependent world has the identical receipt specification;
this is an actual strict-past identity, not a fresh world draw. -/
def receipts (r : ObservedContinuation μ ℱ A N n V Λ J)
    (a : ℝ) (ha : 0 < a) (C : r.CausalReceipts) :
    (observed r a ha).CausalReceipts where
  emit := C.emit
  progressive := C.progressive
  actual := by
    intro t ω
    change r.input t ω = C.emit t
      (fun b ↦ actionPast t ((observed r a ha).records ⌈t⌉₊ ω b false).val) ω
    simp only [records]
    exact C.actual t ω

end
end MindFormal.A695LogicPaper.Units
