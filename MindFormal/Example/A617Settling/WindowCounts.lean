import MindFormal.Example.A617Settling.NativeShift
import MindFormal.Run.A617Settling.ClockBounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! The actual IV/V counts are measurable and bounded by their native refractory times. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

theorem native_count_cap {N : ℕ} {g v : ℝ → Fin N → ℝ} {H pause : ℝ}
    (S : NativeSchedule g v H pause) :
    nextIndex (nativeActionHistory S) ≤ ⌊H/pause⌋₊+1 := by
  apply native_prefix_count_bound S
  intro k hk
  have hh := nextIndex_minimal (nativeActionHistory S) hk
  cases he : (S.search k).event with
  | none => simp [nativeActionHistory, he, emptyActionSlot] at hh
  | some p => exact ⟨p, rfl⟩

def windowCount (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℝ≥0) (a : A) (c : Bool) (p : NativeSample A) : ℝ :=
  nextIndex ((residualSegment ε hε G complete H p.1 p.2).history (a,c)).val

def countCap (H : ℝ≥0) (c : Bool) : ℝ := (⌊(H : ℝ)/clockPause c⌋₊+1 : ℕ)

theorem windowCount_measurable (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℝ≥0) (a : A) (c : Bool) : Measurable (windowCount ε hε G complete H a c) := by
  let P := A595Continuing.groupProgram .settling ε hε G complete H
  exact (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
    (nextIndex_measurable.comp (measurable_subtype_coe.comp
      ((measurable_pi_apply (a,c)).comp P.constructed_measurable.1)))

theorem windowCount_bounds (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℝ≥0) (a : A) (c : Bool) (p : NativeSample A) :
    0 ≤ windowCount ε hε G complete H a c p ∧
      |windowCount ε hε G complete H a c p| ≤ countCap H c := by
  let D := residualSegment ε hε G complete H p.1 p.2
  have hhist : (D.history (a,c)).val = nativeActionHistory (D.observe D.path (a,c)) :=
    (residual_group_full_solution D).2 (a,c)
  have hcap := native_count_cap (D.observe D.path (a,c))
  constructor
  · exact Nat.cast_nonneg _
  · change |(nextIndex (D.history (a,c)).val : ℝ)| ≤ _
    rw [abs_of_nonneg (Nat.cast_nonneg _), hhist]
    change nextIndex (nativeActionHistory (D.observe D.path (a,c))) ≤
      ⌊(H : ℝ)/clockPause c⌋₊+1 at hcap
    unfold countCap
    exact_mod_cast hcap

theorem windowCount_integrable (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℝ≥0) (a : A) (c : Bool) (ρ : ProbabilityMeasure (NativeSample A)) :
    Integrable (windowCount ε hε G complete H a c) (ρ : Measure (NativeSample A)) :=
  Integrable.of_bound (windowCount_measurable ε hε G complete H a c).aestronglyMeasurable
    (countCap H c) (.of_forall fun p ↦ by
      simpa only [Real.norm_eq_abs] using (windowCount_bounds ε hε G complete H a c p).2)

end
end MindFormal.A617Settling
