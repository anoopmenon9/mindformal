import MindFormal.Example.A617Settling.CodeScores
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! The compact codes are the original constructed records, including
events at the observation endpoint. No history is added to the state. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

def segmentCodes (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℝ≥0) (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A) (L : ℕ) :
    (A × Bool) → Fin L → ℝ :=
  fun c ↦ let D := residualSegment ε hε G complete H s w
    nativeTimes (D.observe D.path c) L

theorem segment_codes_valid (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℝ≥0) (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A) (L : ℕ) :
    ∀ c, ValidTimes H (clockPause c.2) (segmentCodes ε hε G complete H s w L c) := by
  intro c
  exact nativeTimes_valid _ L

theorem segment_codes_history (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℝ≥0) (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A) (L : ℕ)
    (hL : ∀ c : A × Bool, (H : ℝ) < (L : ℝ)*clockPause c.2) :
    codeHistories H (segmentCodes ε hε G complete H s w L)
      (segment_codes_valid ε hε G complete H s w L) =
      (residualSegment ε hε G complete H s w).history := by
  funext c
  apply Subtype.ext
  rw [(residual_group_full_solution _).2 c]
  exact nativeTimes_history _ L (hL c)

omit [Fintype A] [Nonempty A] in
theorem integer_codes_long (H : ℕ) (c : A × Bool) :
    (H : ℝ) < ((H+1 : ℕ) : ℝ)*clockPause c.2 := by
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  rcases c with ⟨a,c⟩
  cases c <;> simp only [clockPause,ite_true,Bool.false_eq_true,ite_false,Nat.cast_add,Nat.cast_one]
    <;> linarith

theorem segment_codes_strict (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℝ≥0) (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A) (L : ℕ)
    (c : A × Bool) :
    let D := residualSegment ε hε G complete H s w
    StrictNativeTimes H ((s.1 c.1).2.2 c.2) (clockPause c.2)
      (segmentCodes ε hε G complete H s w L c)
      (fun t ↦ scoreReading c.2 ((D.memberResponse D.history c.1).IccExtend H.coe_nonneg t)) :=
  segment_native_times_strict ε hε G complete H s w _ c L

end
end MindFormal.A617Settling
