import MindTag
import MindFormal.Run.A678NativeEncounter.FreeStage
import MindFormal.Tools.A678NativeEncounter.Feedback

set_option linter.style.header false
set_option synthInstance.maxSize 10000

namespace MindFormal.A678NativeEncounter
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {Act Control Opp Pending History Mark S Y : Type*}
  [MeasurableSpace Act]
  [Finite Opp] [MeasurableSpace Opp] [MeasurableSingletonClass Opp]
  [MeasurableSpace Pending] [MeasurableSpace History]
  [MeasurableSpace Mark]
  [MeasurableSpace S] [MeasurableSpace Y]
  (F : ControlledFamily (A := A) (N := N) (n := n) (V := V) (Λ := Λ)
    (hB := hB) (Control := Control) (Opp := Opp) (Pending := Pending)
    (History := History) (Mark := Mark) (S := S) (Y := Y))
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (D : Instrument (Ω := Ω) (Pending := Pending) (History := History) (Mark := Mark))
  (stage : FreeStage E D (Act := Act) (Opp := Opp))

/-- 19.15.4, OM2.1/OM2.5; L679. P: each player's declared complete
controlled native feedback experiments at a product stage profile. Their
actual preparation, hidden-state averaging, arbitrary initial history and
adaptive probing rule are retained by ControlledFamily; iterated_actual
identifies every prefix with iteration of its actual conditional kernels.
H: the printed supplied well-posed continuations, allowed conjectures,
actual opponents' probability and played acts from free sampling. Supplied
proof steps: none. C: a unitary conjecture passes exactly when that same
conjecture makes every played act optimal and predicts every measurable
event of each required complete feedback record. F.channel is computed
from actual complete native paths, inputs and clock records, not a chosen
successful distribution, finite feedback matrix or installed strategy.
Apply the per-player test to every player of the product stage profile. -/
@[clause "19.15" 4]
theorem result_19_15_4_L679 (onAct : Act → Control)
    (U : Act → Opp → ℝ)
    (allowed : Set (ProbabilityMeasure Opp)) :
    stage.Product ∧ Feedback.unitary F.channel onAct stage.truth stage.played U allowed ↔
      stage.Product ∧ ∃ b ∈ allowed, (∀ a ∈ stage.played, Feedback.best U b a) ∧
        ∀ a ∈ stage.played, ∀ event, MeasurableSet event →
          (F.channel (onAct a) ∘ₘ (b : Measure Opp)) event =
          (F.channel (onAct a) ∘ₘ (stage.truth : Measure Opp)) event :=
  and_congr_right fun _ ↦
    Feedback.unitary_iff F.channel onAct stage.truth stage.played U allowed

/-- 19.15.5, OM2.1/OM2.5; L679. P: the same actual complete controlled
record channels, one retained conjecture for each own act and the declared
set of (conjecture, experiment) prediction obligations. H: the printed
supplied continuations, allowed tuples, actual free played support and
opponents' law. Supplied proof steps: none. C: action-dependent
self-confirmation is exactly played-act optimality under its own
conjecture together with equality of the complete record measures at
precisely the declared pairs. The equality is tested on every measurable
record event, including adaptive history-dependent probes. An off-path
experiment imposes no condition on unrelated conjectures. The full native
iteration is proved by ControlledFamily.iterated_actual; no finite
matrix, frozen writer, postulated correct belief or inferred learning is used. -/
@[clause "19.15" 5]
theorem result_19_15_5_L679
    (U : Act → Opp → ℝ)
    (allowed : Set (Act → ProbabilityMeasure Opp))
    (obligations : Set (Act × Control)) :
    stage.Product ∧
      Feedback.actionDependent F.channel stage.truth stage.played U allowed obligations ↔
      stage.Product ∧ ∃ b ∈ allowed, (∀ a ∈ stage.played, Feedback.best U (b a) a) ∧
        ∀ ae ∈ obligations, ∀ event, MeasurableSet event →
          (F.channel ae.2 ∘ₘ (b ae.1 : Measure Opp)) event =
          (F.channel ae.2 ∘ₘ (stage.truth : Measure Opp)) event :=
  and_congr_right fun _ ↦
    Feedback.actionDependent_iff F.channel stage.truth stage.played U allowed obligations

end
end MindFormal.A678NativeEncounter
