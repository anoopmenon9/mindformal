import MindFormal.Chapters.Ch12.JudgmentMargins.Read
import MindFormal.Chapters.Ch12.Contrasts
import MindFormal.Run.GroupsWorld.CompleteNative
set_option linter.style.header false

/-! Literal projections of installed native runs. The finite own-box adapter
proves the stipulated enclosure from primitive coefficient certificates.
The complete-experiment adapter retains its countable original ground. -/
namespace MindFormal.JudgmentMargins
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}

section OwnFloor
variable [Fintype T] [Fintype Λ] [Fintype J]
  {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
  {B : OwnBox E H}

def ofLoadComparison (C : LoadComparison B) : Comparison E.mind H where
  cells := C.cells
  cut := C.cut
  ordered := C.ordered
  first := C.first
  last := C.last
  load := C.load
  load_nonneg := C.load_nonneg
  loadError := C.error
  start := C.start
  startError := C.startError
  noiseAllowance := fun i ↦ B.allowance (.inr (.inl i))
  noise_nonneg := fun i ↦ (B.allowance_pos (.inr (.inl i))).le

def ofOwnFloor (C : LoadComparison B) : Run Ω N n T Λ J where
  mind := E.mind
  state := fun ω t ↦ (E.supportHistory ω).state t
  horizon := H
  comparison := fun _ ↦ ofLoadComparison C

theorem own_reference (C : LoadComparison B) (ω : Ω) (t : ℝ≥0) (i : Fin N) :
    (ofOwnFloor C).reference ω t i = C.reference i t := rfl

theorem own_awareness (C : LoadComparison B) (ω : Ω) (t : ℝ≥0) (bar : ℝ) :
    (ofOwnFloor C).aware ω t bar = E.aware ω t bar := rfl

theorem own_error (C : LoadComparison B) (ω : Ω) (t : ℝ≥0) (i : Fin N) :
    (ofOwnFloor C).error ω t i =
      C.activityError i t + 2 * B.allowance (.inr (.inl i)) := by
  unfold Run.error ofOwnFloor Comparison.error ofLoadComparison LoadComparison.activityError
  dsimp only
  ring

/-- The installed sharper two-excursion bound implies the printed four-
excursion bill, on the same measurable original-noise event and failure mass. -/
theorem own_valid (C : LoadComparison B) (hH : H ≤ E.horizon) :
    (ofOwnFloor C).ValidEnclosure E.ground.μ B.errorProbability := by
  obtain ⟨good, hm, -, hp, he⟩ := C.event hH
  refine ⟨good, hm, hp, fun ω hω t ht i ↦ ?_⟩
  rw [own_reference, own_error]
  change |(E.supportHistory ω).x t i - C.reference i t| ≤ _
  have herr := he ω hω t ⟨t.coe_nonneg, by exact_mod_cast ht⟩ i
  linarith [B.allowance_pos (.inr (.inl i))]

theorem own_valid_coupled (C : LoadComparison B) (hH : H ≤ E.horizon)
    (μ : Measure Ω) (hμ : E.ground.μ = μ) :
    (ofOwnFloor C).ValidEnclosure μ B.errorProbability := by
  rw [← hμ]
  exact own_valid C hH

/-- A distribution of preparations may use a different independently
computed comparison on every draw; the actual run stays the native run. -/
def ofOwnPreparations (C : Ω → LoadComparison B) : Run Ω N n T Λ J where
  mind := E.mind
  state := fun ω t ↦ (E.supportHistory ω).state t
  horizon := H
  comparison := fun ω ↦ ofLoadComparison (C ω)

theorem preparations_valid (C : Ω → LoadComparison B) (hH : H ≤ E.horizon) :
    (ofOwnPreparations C).ValidEnclosure E.ground.μ B.errorProbability := by
  obtain ⟨good, hm, -, hp, he⟩ := comparison_family_event B C hH
  refine ⟨good, hm, hp, fun ω hω t ht i ↦ ?_⟩
  change |(E.supportHistory ω).x t i - (C ω).reference i t| ≤
    (ofOwnFloor (C ω)).error ω t i
  rw [own_error]
  have herr := he ω hω t ⟨t.coe_nonneg, by exact_mod_cast ht⟩ i
  linarith [B.allowance_pos (.inr (.inl i))]

end OwnFloor

section CompleteExperiment
open ProbabilityTheory
open ItoFiltration
variable {A J : Type*} [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
  {W : J → ℝ≥0 → Ω → ℝ} {hW : BrownianFiltration μ ℱ W}

/-- No new experiment: the state is the already constructed complete
experiment's state, at the same time and the same original-noise sample. -/
def ofCompleteExperiment
    (E : GroupsWorld.CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hW)
    (a : A) (H : ℝ≥0) (C : Ω → Comparison (E.observed.member a) H) :
    Run Ω (N a) (n a) (V a) (Λ a) J where
  mind := E.observed.member a
  state := fun ω t ↦ E.observed.path a t ω
  horizon := H
  comparison := C

theorem complete_read
    (E : GroupsWorld.CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hW)
    (a : A) (H : ℝ≥0) (C : Ω → Comparison (E.observed.member a) H)
    (χ : ℝ) (ω : Ω) (t : ℝ≥0) (i : Fin (N a)) :
    (ofCompleteExperiment E a H C).read χ ω t i =
      mindActivity (E.observed.path a t ω) i / χ := rfl

end CompleteExperiment
end
end MindFormal.JudgmentMargins
