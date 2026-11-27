import MindFormal.Tools.A617Market.Information

set_option linter.style.header false

/-! Exact controlled-record tests. There is no finite feedback-matrix
assumption: each channel can return an entire adaptive observation history. -/
namespace MindFormal.A678NativeEncounter.Feedback
noncomputable section
open Set MeasureTheory ProbabilityTheory

variable {Act Opp Control Y : Type*} [MeasurableSpace Opp] [MeasurableSpace Y]

def best (U : Act → Opp → ℝ) (b : ProbabilityMeasure Opp) (a : Act) : Prop :=
  ∀ a', (∫ q, U a' q ∂(b : Measure Opp)) ≤ ∫ q, U a q ∂(b : Measure Opp)

/-- Unitary means one and the same conjecture for all played acts. -/
def unitary (L : Control → Kernel Opp Y) (onAct : Act → Control)
    (truth : ProbabilityMeasure Opp) (played : Set Act) (U : Act → Opp → ℝ)
    (allowed : Set (ProbabilityMeasure Opp)) : Prop :=
  ∃ b ∈ allowed, (∀ a ∈ played, best U b a) ∧
    ∀ a ∈ played, L (onAct a) ∘ₘ (b : Measure Opp) =
      L (onAct a) ∘ₘ (truth : Measure Opp)

/-- Only the explicitly declared (conjecture, experiment) pairs are tested. -/
def fiber (L : Control → Kernel Opp Y) (truth : ProbabilityMeasure Opp)
    (allowed : Set (Act → ProbabilityMeasure Opp)) (obligations : Set (Act × Control)) :
    Set (Act → ProbabilityMeasure Opp) :=
  {b | b ∈ allowed ∧ ∀ ae ∈ obligations,
    L ae.2 ∘ₘ (b ae.1 : Measure Opp) = L ae.2 ∘ₘ (truth : Measure Opp)}

def actionDependent (L : Control → Kernel Opp Y) (truth : ProbabilityMeasure Opp)
    (played : Set Act) (U : Act → Opp → ℝ)
    (allowed : Set (Act → ProbabilityMeasure Opp))
    (obligations : Set (Act × Control)) : Prop :=
  ∃ b ∈ fiber L truth allowed obligations, ∀ a ∈ played, best U (b a) a

/-- Equality of full record measures tests every measurable record event. -/
theorem measure_fit_iff (P Q : Measure Y) :
    P = Q ↔ ∀ E, MeasurableSet E → P E = Q E :=
  ⟨fun h _ _ ↦ congrArg (fun m : Measure Y ↦ m _) h,
    fun h ↦ Measure.ext h⟩

theorem unitary_iff (L : Control → Kernel Opp Y) (onAct : Act → Control)
    (truth : ProbabilityMeasure Opp) (played : Set Act) (U : Act → Opp → ℝ)
    (allowed : Set (ProbabilityMeasure Opp)) :
    unitary L onAct truth played U allowed ↔
      ∃ b ∈ allowed, (∀ a ∈ played, best U b a) ∧
        ∀ a ∈ played, ∀ E, MeasurableSet E →
          (L (onAct a) ∘ₘ (b : Measure Opp)) E =
          (L (onAct a) ∘ₘ (truth : Measure Opp)) E := by
  simp only [unitary, measure_fit_iff]

theorem actionDependent_iff (L : Control → Kernel Opp Y) (truth : ProbabilityMeasure Opp)
    (played : Set Act) (U : Act → Opp → ℝ)
    (allowed : Set (Act → ProbabilityMeasure Opp))
    (obligations : Set (Act × Control)) :
    actionDependent L truth played U allowed obligations ↔
      ∃ b ∈ allowed, (∀ a ∈ played, best U (b a) a) ∧
        ∀ ae ∈ obligations, ∀ E, MeasurableSet E →
          (L ae.2 ∘ₘ (b ae.1 : Measure Opp)) E =
          (L ae.2 ∘ₘ (truth : Measure Opp)) E := by
  constructor
  · rintro ⟨b, ⟨hb, hfit⟩, hbest⟩
    exact ⟨b, hb, hbest, fun ae hae ↦ (measure_fit_iff _ _).mp (hfit ae hae)⟩
  · rintro ⟨b, hb, hbest, hfit⟩
    exact ⟨b, ⟨hb, fun ae hae ↦ (measure_fit_iff _ _).mpr (hfit ae hae)⟩, hbest⟩

end
end MindFormal.A678NativeEncounter.Feedback
