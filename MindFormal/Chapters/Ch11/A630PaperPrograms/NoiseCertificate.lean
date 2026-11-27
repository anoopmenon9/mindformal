import MindFormal.Chapters.Ch11.A630PaperPrograms.NoiseSimulation
import MindFormal.Tools.A630PaperPrograms.TailChoice

set_option linter.style.header false

namespace MindFormal.A630PaperPrograms.NoiseChoice
noncomputable section
open Set MeasureTheory A595Paper Logic.L82.Paper
open scoped NNReal BigOperators

variable {Γ Ω : Type*} [Fintype Γ] [MeasurableSpace Ω]

theorem noise_choice (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ σ : ℝ, 0 < σ ∧ ordinarySumPrice (n + 4) (preparedRowRadius n) σ < δ := by
  have hn : (4 : ℝ) ≤ n + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  simpa only [ordinarySumPrice, Nat.cast_add, Nat.cast_ofNat] using
    positive_tail_choice (2 * (n + 4)) (2 * (n + 4)^2)
      (activityNoiseRoom (n + 4)) (relationNoiseRoom (n + 4) (preparedRowRadius n)) δ
      (by positivity) (by positivity) (activity_noise_room_positive hn)
      (relation_noise_room_positive hn (prepared_radius_positive n)) hδ

theorem finite_noise (σ : ℝ) (hσ : 0 < σ) (n : ℕ)
    (E : StateExperiment Ω (n + 4) 2 Unit Unit (PageFamily.Coord (n + 4)))
    (hmind : E.mind = (chosenParameters n σ hσ).mind)
    (count : ℕ) (hH : (count : ℝ≥0) + 1 ≤ E.horizon) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - (count : ℝ) * ordinarySumPrice (n + 4) (preparedRowRadius n) σ ≤
        E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ k < count, ω ∉ E.ownExcursion ordinaryCoordinate
          (ordinaryAllowance (preparedRowRadius n)) (fun _ ↦ (k : ℝ≥0)) 1 := by
  let := E.ground.probability
  let price := ordinarySumPrice (n + 4) (preparedRowRadius n) σ
  have hhor (k : Fin count) : ∀ᵐ _ω ∂E.ground.μ, (k.val : ℝ≥0) + 1 ≤ E.horizon :=
    Filter.Eventually.of_forall fun _ ↦ by
      have hk : (k.val : ℝ≥0) + 1 ≤ (count : ℝ≥0) + 1 := by
        exact_mod_cast Nat.add_le_add_right k.isLt.le 1
      exact hk.trans hH
  have hb (k : Fin count) :
      E.ground.μ.real (E.ownExcursion ordinaryCoordinate (ordinaryAllowance (preparedRowRadius n))
        (fun _ ↦ (k.val : ℝ≥0)) 1) ≤ price := by
    simpa only [chosenParameters] using
      ordinary_stopped_probability (chosenParameters n σ hσ) E hmind
        (prepared_radius_positive n) (isStoppingTime_const _ _) (hhor k)
  obtain ⟨good, hm, _, hg, hp⟩ := finite_certificate_event E.ground.μ
    univ MeasurableSet.univ (ε := 0) (by simp)
    (fun k : Fin count ↦ E.ownExcursion ordinaryCoordinate (ordinaryAllowance (preparedRowRadius n))
      (fun _ ↦ (k.val : ℝ≥0)) 1) (fun _ ↦ price) hb
    (physicalBrownian_good_ae E.own.data.toPhysicalNoiseData)
  refine ⟨good, hm, ?_, fun ω hω ↦ ⟨(hg ω hω).1,
    fun k hk ↦ (hg ω hω).2 ⟨k, hk⟩⟩⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_add] at hp
  exact (sub_le_sub_left (min_le_right 1 _) 1).trans hp

theorem native_local_event (σ : ℝ) (hσ : 0 < σ)
    (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ + 4)))
    (complete : CompletedEquationGround ground) (H : ℝ≥0)
    (v : Fin (viewCount Γ + 4) → PageFamily.Values)
    (initial : Tape Γ) (start : Command Γ) (table : View Γ → Command Γ)
    (count : ℕ) (hH : (count : ℝ≥0) + 1 ≤ H) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - (count : ℝ) * ordinarySumPrice (viewCount Γ + 4)
        (preparedRowRadius (viewCount Γ)) σ ≤ ground.μ.real good ∧
      ∀ ω ∈ good,
        let G := (paperExperiment σ hσ ground complete H v initial start table).supportHistory ω
        (∀ k ≤ count, ((G.native H false).search k).event =
          some ((k : ℝ), controlledLabel initial start table k)) ∧
        (∀ k < count, ReportRead G ((k : ℝ) + 1)
          (viewPort (controlledTape initial start table k).view)) ∧
        (∀ k ≤ count, historyState initial (portCommand start table)
          (nativePrefixHistory (G.native H false) (k + 1)) =
            controlledTape initial start table k) := by
  let E := paperExperiment σ hσ ground complete H v initial start table
  obtain ⟨good, hm, hp, hg⟩ := finite_noise σ hσ (viewCount Γ) E rfl count hH
  exact ⟨good, hm, hp, fun ω hω ↦ native_local_simulation σ hσ ground complete H v initial start
    table count hH ω (hg ω hω).1 (hg ω hω).2⟩

end
end MindFormal.A630PaperPrograms.NoiseChoice
