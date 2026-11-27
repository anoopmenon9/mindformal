import MindFormal.Example.A705SupportPrograms.SharedFormEvent
import MindFormal.Chapters.Ch10.Rules
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

/-! 06.14's signed writers on the rehearsed preparation of 02.1's shared completion. -/
namespace MindFormal.A705SupportPrograms
noncomputable section
open Set MeasureTheory Shared
open scoped NNReal
open A617PaperConsumers.Formation (Word)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 06.14, clause 3: the signed receiving-binding contribution during the weak continued pairing
is below `-.911`. For any completed original Brownian ground `B` and any word `w` of the fixed
interface, the rehearsed experiment runs 02.1's shared completion (constant gain `.01`, all
fifty-four original innovations of amplitude `5·10⁻⁸`) from the common start: `A = B = 100` on
`[0, 4000]`, quiet on `(4000, 5000)`, `A = B = .5` on `[5000, 14000]`, every other port zero. On
one measurable event whose failure probability is below `3.493·10⁻¹⁴`, Equation II's actual drift
of every relation is the error writer `gain·r_j E_i/100` plus the binding writer
`gain·.99 x_i (r_j - W_ij)`, and for each of the four `A`/`B` relations the binding writer's
integral over `[5000, 14000]` is below `-.911`. Supplied steps: none. -/
@[clause "06.14" 3]
theorem result_06_14_3_L706 (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) (w : Word) :
    ∃ good : Set Ω, MeasurableSet good ∧ B.μ.real goodᶜ < 3493 / 10 ^ 17 ∧
      ∀ ω ∈ good, ∀ i j : Fin 6,
        (∀ s, assembledDrift ((formationExperiment B hB 2 w).supportHistory ω).data
            (((formationExperiment B hB 2 w).supportHistory ω).input s)
            (((formationExperiment B hB 2 w).supportHistory ω).pulse s)
            (((formationExperiment B hB 2 w).supportHistory ω).state s) (.inl (i, j)) =
          errorWriter ((formationExperiment B hB 2 w).supportHistory ω) i j s +
            bindingWriter ((formationExperiment B hB 2 w).supportHistory ω) i j s) ∧
        (i.val < 2 → j.val < 2 →
          (∫ s in (5000 : ℝ)..14000, bindingWriter ((formationExperiment B hB 2 w).supportHistory ω) i j s) <
            -(911 / 1000 : ℝ)) := by
  obtain ⟨good, hm, hp, hg⟩ := form_event B hB 2 w
  refine ⟨good, hm, hp, fun ω hω i j ↦ ⟨fun s ↦ writer_split _ (hg ω hω).data i j s, fun hi hj ↦ ?_⟩⟩
  exact (rehearsed_signed (hg ω hω) i j hi hj).2

/-- 06.14, clause 4: the error writer opposes the loss, with integral above `.0034` over the last
3498 seconds of the weak pairing. For any completed original Brownian ground `B` and any word `w`,
on the rehearsed experiment of 02.1's shared completion (strong pairing `A = B = 100` on
`[0, 4000]`, quiet on `(4000, 5000)`, weak pairing `A = B = .5` on `[5000, 14000]`, every other port
zero, all original innovations), on one measurable event whose failure probability is below
`3.493·10⁻¹⁴`, Equation II's actual relation drift is the error writer plus the binding writer,
and for each of the four `A`/`B` relations the error writer's integral over `[10502, 14000]`
exceeds `.0034` while the binding writer's integral over `[5000, 14000]` is below `-.911`.
Supplied steps: none. -/
@[clause "06.14" 4]
theorem result_06_14_4_L706 (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) (w : Word) :
    ∃ good : Set Ω, MeasurableSet good ∧ B.μ.real goodᶜ < 3493 / 10 ^ 17 ∧
      ∀ ω ∈ good, ∀ i j : Fin 6,
        (∀ s, assembledDrift ((formationExperiment B hB 2 w).supportHistory ω).data
            (((formationExperiment B hB 2 w).supportHistory ω).input s)
            (((formationExperiment B hB 2 w).supportHistory ω).pulse s)
            (((formationExperiment B hB 2 w).supportHistory ω).state s) (.inl (i, j)) =
          errorWriter ((formationExperiment B hB 2 w).supportHistory ω) i j s +
            bindingWriter ((formationExperiment B hB 2 w).supportHistory ω) i j s) ∧
        (i.val < 2 → j.val < 2 →
          (34 / 10000 : ℝ) < (∫ s in (10502 : ℝ)..14000, errorWriter ((formationExperiment B hB 2 w).supportHistory ω) i j s) ∧
          (∫ s in (5000 : ℝ)..14000, bindingWriter ((formationExperiment B hB 2 w).supportHistory ω) i j s) <
            -(911 / 1000 : ℝ)) := by
  obtain ⟨good, hm, hp, hg⟩ := form_event B hB 2 w
  exact ⟨good, hm, hp, fun ω hω i j ↦ ⟨fun s ↦ writer_split _ (hg ω hω).data i j s,
    fun hi hj ↦ rehearsed_signed (hg ω hω) i j hi hj⟩⟩

end
end MindFormal.A705SupportPrograms
