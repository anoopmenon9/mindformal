import MindFormal.Run.CountableScopeRepair.Records
import MindFormal.Chapters.Ch12.LeadConfidence.Intervals
set_option linter.style.header false
namespace MindFormal.CountableScopeRepair
noncomputable section
open Set MeasureTheory Judgment
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Countable J]

def feeAnswerRecord (E : NativeHistory Ω N n T Λ J) (H : ℝ≥0)
    (fav riv : Ω → Fin N) (r : Ω → ℝ) (ω : Ω) : ActionSlot (Fin N) :=
  E.supportRecord H false
    (firstNumberIndex ((E.supportHistory ω).native H false) {fav ω,riv ω} (r ω)) ω

def feeCompleted (E : NativeHistory Ω N n T Λ J) (H : ℝ≥0)
    (fav riv : Ω → Fin N) (r : Ω → ℝ) (slot : Ω → ℕ) (band : Set (Fin N))
    (delay : ℝ) : Set Ω := {ω | ∃ ta tr i j,
      feeAnswerRecord E H fav riv r ω=(ta,Sum.inl i) ∧ i ∈ ({fav ω,riv ω}:Set (Fin N)) ∧
      E.supportRecord H false (slot ω) ω=(tr,Sum.inl j) ∧ j ∈ band ∧
      0 ≤ ta ∧ ta ≤ tr ∧ tr ≤ H ∧ tr ≤ ta+delay}

def feeRating (E : NativeHistory Ω N n T Λ J) (H : ℝ≥0)
    (slot : Ω → ℕ) (ell : Fin N → ℝ) (ω : Ω) : ℝ :=
  (E.supportRecord H false (slot ω) ω).2.elim ell (fun _ ↦ 1/2)

end
end MindFormal.CountableScopeRepair
