import MindFormal.Tools.DescriptionWeightsAlgebra.Comparisons
import MindFormal.Chapters.Ch12.Calibration
import MindFormal.Chapters.Ch13.ProspectCurves
set_option linter.style.header false

/-! Complete transformed supports, including every content. No field here
asserts acquisition, freezes a writer, or defines a new response map. -/
namespace MindFormal.DescriptionWeights
noncomputable section
open scoped BigOperators
open DescriptionWeightsAlgebra

structure Field (C : Type*) (σ : ℝ) where
  z : C → ℝ
  nonneg : ∀ i, 0 ≤ z i

variable {C : Type*} [Fintype C] {σ : ℝ}

def Field.total (F : Field C σ) : ℝ := pool σ F.z
def Field.weight (F : Field C σ) (χ g : ℝ) (i : C) : ℝ :=
  normalizedTarget σ g F.z i / χ

theorem Field.total_pos (F : Field C σ) (hσ : 0 < σ) : 0 < F.total :=
  pool_pos σ F.z hσ F.nonneg

theorem Field.weight_eq (F : Field C σ) (χ g : ℝ) (i : C) :
    F.weight χ g i = read χ g (F.z i) F.total := rfl

theorem pool_increment (F₀ F : Field C σ) :
    F.total - F₀.total = ∑ j, (F.z j - F₀.z j) := by
  simp [Field.total, pool, Finset.sum_sub_distrib]

/-- Both fields have the same positive floor. The increments are differences
of all actual transformed supports, rather than of the named outcome alone. -/
theorem complete_residual (F₀ F : Field C σ) {χ g p : ℝ} (i : C)
    (hσ : 0 < σ) (hχ : 0 < χ) (hcal : F₀.z i = F₀.total * (g + χ * p)) :
    F.total - F₀.total = ∑ j, (F.z j - F₀.z j) ∧
    F.weight χ g i =
      max (χ * p + ((F.z i - F₀.z i) - (g + χ * p) * (F.total - F₀.total)) /
        F.total) 0 / χ ∧
    (0 < p →
      (p < F.weight χ g i ↔ (g + χ * p) * (F.total - F₀.total) < F.z i - F₀.z i) ∧
      (F.weight χ g i < p ↔ F.z i - F₀.z i < (g + χ * p) * (F.total - F₀.total))) ∧
    (p = 0 →
      (0 < F.weight χ g i ↔ g * (F.total - F₀.total) < F.z i - F₀.z i) ∧
      (F.weight χ g i = 0 ↔ F.z i - F₀.z i ≤ g * (F.total - F₀.total))) := by
  have hp : 0 < F₀.total + (F.total - F₀.total) := by simpa using F.total_pos hσ
  have hid := residual_identity (χ := χ) (Δi := F.z i - F₀.z i) hp.ne' hcal
  have ht := residual_tests (Δi := F.z i - F₀.z i) hχ hp hcal
  simpa [Field.weight_eq] using And.intro (pool_increment F₀ F) (And.intro hid ht)

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The installed own-noise run supplies a complete field at every time.
Its floor, transformation and all moving inputs are the original run's. -/
def runField (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) :
    Field (Fin N) (E.supportHistory ω).data.activity.σ where
  z := (E.supportHistory ω).J t
  nonneg _ := (E.supportHistory ω).data.transform.nonneg _

theorem runField_target (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t χ : ℝ) (i : Fin N) :
    (runField E ω t).weight χ (E.supportHistory ω).data.activity.g i =
      (E.supportHistory ω).target i t / χ := rfl

end
end MindFormal.DescriptionWeights
