import MindFormal.Tools.BinaryInformation
import MindFormal.Chapters.Ch10.Information
import MindFormal.Run.SupportRecords
set_option linter.style.header false

namespace MindFormal.Page
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- Any declared measurable read of the full state and both timed native
records is measurable on the original experiment. No new record interface. -/
theorem available_read_measurable (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (read : (MindState (Fin N) n T Λ × (Bool → ℕ → ActionSlot (Fin N))) → Y)
    (hr : Measurable read) :
    Measurable (fun ω ↦ read ((E.supportHistory ω).state H,
      fun c k ↦ E.supportRecord H c k ω)) := by
  have hm := (physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).1 H
  have hs : Measurable (fun ω ↦ ((E.supportHistory ω).path H).val) :=
    measurable_subtype_coe.comp (hm.mono (E.ground.filtration.le H) le_rfl)
  have he : (fun ω ↦ (E.supportHistory ω).state H) =
      fun ω ↦ ((E.supportHistory ω).path H).val := by
    funext ω
    simp [PhysicalGlobalData.state, PhysicalGlobalData.realPath]
  apply hr.comp
  apply Measurable.prodMk
  · rw [he]; exact hs
  · exact Measurable.of_eval fun c ↦ Measurable.of_eval fun k ↦
      E.support_record_measurable H c k

/-- The available-read law's decision probabilities are the actual run's. -/
theorem available_read_probability (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (read : (MindState (Fin N) n T Λ × (Bool → ℕ → ActionSlot (Fin N))) → Y)
    (hr : Measurable read) {A : Set Y} (hA : MeasurableSet A) :
    (E.ground.μ.map (fun ω ↦ read ((E.supportHistory ω).state H,
      fun c k ↦ E.supportRecord H c k ω))).real A =
        E.ground.μ.real {ω | read ((E.supportHistory ω).state H,
          fun c k ↦ E.supportRecord H c k ω) ∈ A} := by
  rw [Measure.real, Measure.map_apply (available_read_measurable E H read hr) hA]
  rfl

variable {Ω' : Type*} [MeasurableSpace Ω'] {N' n' : ℕ} {T' Λ' J' : Type*}
  [Fintype T'] [Fintype Λ'] [Fintype J']

/-- PG1.17 for every pair of admitted experiments and every declared available
read, retaining all state coordinates and both records. The density decision
attains the optimum; every measurable read pays the bound, and a store certified
strictly below it beats every such read on this same experiment. -/
theorem available_read_optimum
    (E₀ : StateExperiment Ω N n T Λ J) (E₁ : StateExperiment Ω' N' n' T' Λ' J')
    (H₀ H₁ : ℝ≥0)
    (read₀ : (MindState (Fin N) n T Λ × (Bool → ℕ → ActionSlot (Fin N))) → Y)
    (read₁ : (MindState (Fin N') n' T' Λ' × (Bool → ℕ → ActionSlot (Fin N'))) → Y)
    (hr₀ : Measurable read₀) (hr₁ : Measurable read₁) :
    let f₀ := fun ω ↦ read₀ ((E₀.supportHistory ω).state H₀,
      fun c k ↦ E₀.supportRecord H₀ c k ω)
    let f₁ := fun ω ↦ read₁ ((E₁.supportHistory ω).state H₁,
      fun c k ↦ E₁.supportRecord H₁ c k ω)
    let μ := E₀.ground.μ.map f₀
    let ν := E₁.ground.μ.map f₁
    Measurable f₀ ∧ Measurable f₁ ∧
      MeasurableSet (densityDecision μ ν) ∧
      binaryRisk μ ν (densityDecision μ ν) = (1 - totalVariation μ ν) / 2 ∧
      (∀ A : Set Y, MeasurableSet A → (1 - totalVariation μ ν) / 2 ≤ binaryRisk μ ν A) ∧
      (∀ ε : ℝ, (∃ A : Set Y, MeasurableSet A ∧ binaryRisk μ ν A ≤ ε) ↔
        1 - 2 * ε ≤ totalVariation μ ν) ∧
      (∀ A : Set Y, MeasurableSet A → 1 - totalVariation μ ν ≤ μ.real A + ν.real Aᶜ) ∧
      (μ = ν → ∀ A : Set Y, MeasurableSet A → 1 ≤ μ.real A + ν.real Aᶜ) ∧
      (∀ εstore : ℝ, εstore < (1 - totalVariation μ ν) / 2 →
        ∀ A : Set Y, MeasurableSet A → εstore < binaryRisk μ ν A) := by
  intro f₀ f₁ μ ν
  let := E₀.ground.probability
  let := E₁.ground.probability
  refine ⟨available_read_measurable E₀ H₀ read₀ hr₀,
    available_read_measurable E₁ H₁ read₁ hr₁, densityDecision_measurable μ ν,
    (binary_optimum μ ν).1, (binary_optimum μ ν).2,
    binary_error_possible μ ν, fun _ hA ↦ binary_errors_lower μ ν hA, ?_,
    fun _ h A hA ↦ store_strictly_better μ ν h hA⟩
  intro heq A hA
  simpa only [compl_compl] using
    Logic.equal_law_errors μ ν heq hA.compl hA disjoint_compl_left

end
end MindFormal.Page
