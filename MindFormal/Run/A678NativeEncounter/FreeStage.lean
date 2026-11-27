import MindFormal.Run.A678NativeEncounter.Controlled
import MindFormal.Tools.A678NativeEncounter.Feedback

set_option linter.style.header false

namespace MindFormal.A678NativeEncounter
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  {Act Opp Pending History Mark : Type*}
  [MeasurableSpace Act] [MeasurableSingletonClass Act] [MeasurableSpace Opp]
  [MeasurableSpace Pending] [MeasurableSpace History]
  [MeasurableSpace Mark] [StandardBorelSpace Mark] [Nonempty Mark]
  (D : Instrument (Ω := Ω) (Pending := Pending) (History := History) (Mark := Mark))

/-- The declared native free-encounter instrument and its game reads.
No probability or played support is supplied: both are computed below
from the actual complete continuation. No-act outcomes must be included in
Act or removed by a separately proved zero-invalid-mass menu instrument. -/
structure FreeStage where
  free : Set (OfferRecord A N n V Λ Mark)
  measurable_free : MeasurableSet free
  positive : (μ.map (D.record E)) free ≠ 0
  own : OfferRecord A N n V Λ Mark → Act
  opponents : OfferRecord A N n V Λ Mark → Opp
  measurable_own : Measurable own
  measurable_opponents : Measurable opponents

namespace FreeStage
variable (S : FreeStage E D (Act := Act) (Opp := Opp))

def records : Measure (OfferRecord A N n V Λ Mark) := cond (μ.map (D.record E)) S.free

instance records_probability : IsProbabilityMeasure S.records :=
  cond_isProbabilityMeasure S.positive

def truth : ProbabilityMeasure Opp :=
  ⟨S.records.map S.opponents, by infer_instance⟩

def played : Set Act := {a | (FreeStage.records E D S) (S.own ⁻¹' {a}) ≠ 0}

def joint : Measure (Act × Opp) := S.records.map (fun r ↦ (S.own r, S.opponents r))

def Product : Prop := S.joint = (S.records.map S.own).prod (S.truth : Measure Opp)

/-- The opponent law and played support refer to native free sampling,
including the dependence present in the actual joint record. -/
theorem actual (floor : A674GeneralNoise.FloorOnly E) :
    S.records = D.freeLaw E (μ.map (D.enter E)) S.free ∧
      (S.truth : Measure Opp) = S.records.map S.opponents ∧
      ∀ a, a ∈ S.played ↔ (S.records.map S.own) {a} ≠ 0 := by
  refine ⟨?_, rfl, fun a ↦ ?_⟩
  · unfold records Instrument.freeLaw
    rw [D.marginal E floor]
  · rw [Measure.map_apply S.measurable_own (measurableSet_singleton a)]
    rfl

end FreeStage
end
end MindFormal.A678NativeEncounter
