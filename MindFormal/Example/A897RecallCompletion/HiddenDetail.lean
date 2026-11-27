import MindFormal.Run.A897RecallCompletion.ProductExperiment
import MindFormal.Run.A897RecallCompletion.Replacement
import MindFormal.Run.A881RecallReports.HiddenDetail

set_option linter.style.header false

/-! An actual complete native product experiment with a hidden fair detail.
All original physical coordinates and both records remain in the offer. -/
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false

namespace MindFormal.A897RecallCompletion
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention A881RecallReports
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The complete native product is constructed, with general original
loading. A positive native full-II learned-detail event supplies the binary
report mass. The WHOLE offer record is independent of the unobserved bit. -/
theorem native_hidden_detail (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (e d c : Fin (N a)) (H : ℝ≥0) (D : DetailLearningData E a e d c H)
    (G : Set Ω) (ε : ℝ) (hprob : 1 - ε ≤ μ.real G) (heps : ε < 1)
    (hprep : ∀ ω ∈ G, LearnedDetailPremises E a e d c H D ω) :
    let P := completeExperiment_pullback_fst E
    A674GeneralNoise.FloorOnly P ∧
    (∀ T ω a, P.observed.records T ω a = E.observed.records T ω.1 a) ∧
    (∀ t ω a, P.observed.release a ω = E.observed.release a ω.1 ∧
      P.observed.pulseRemaining a ω = E.observed.pulseRemaining a ω.1 ∧
      P.observed.rawMode t ω a = E.observed.rawMode t ω.1 a) ∧
    (∀ ω, recallRecord P H ω = recallRecord E H ω.1) ∧
    IndepFun (recallRecord P H) Prod.snd (hiddenLaw μ) ∧
    (∀ᵐ ω ∂hiddenLaw μ, LearnedDetailPremises E a e d c H D ω.1 →
      ((nativeClock P a H ω false).search D.k).event = some ((D.s : ℝ) + D.h, e)) ∧
    0 < (hiddenLaw μ).real {ω | nativeBinaryDetail P a e d H D.k ω ≠ none} ∧
    (hiddenLaw μ).real {ω | nativeBinaryDetail P a e d H D.k ω = some ω.2} /
      (hiddenLaw μ).real {ω | nativeBinaryDetail P a e d H D.k ω ≠ none} = 1 / 2 := by
  dsimp only
  let P := completeExperiment_pullback_fst E
  have hr : recallRecord P H = fun ω ↦ recallRecord E H ω.1 := rfl
  have hb : nativeBinaryDetail P a e d H D.k =
      fun ω ↦ nativeBinaryDetail E a e d H D.k ω.1 := rfl
  have hn : ∀ᵐ ω ∂hiddenLaw μ, LearnedDetailPremises E a e d c H D ω.1 →
      ((nativeClock P a H ω false).search D.k).event = some ((D.s : ℝ) + D.h, e) := by
    exact (show MeasurePreserving (Prod.fst : Ω × Bool → Ω) (hiddenLaw μ) μ from
      measurePreserving_fst).quasiMeasurePreserving.ae
        (native_learned_wrong_from_data E floor a e d c H D)
  have haccuracy := native_hidden_binary_accuracy E floor a e d c H D G ε hprob heps hprep
  have hmass : (hiddenLaw μ).real {ω | nativeBinaryDetail P a e d H D.k ω ≠ none} =
      μ.real {ω | nativeBinaryDetail E a e d H D.k ω ≠ none} := by
    rw [hb]
    change (μ.prod fairDetail).real {p : Ω × Bool |
      nativeBinaryDetail E a e d H D.k p.1 ≠ none} = _
    rw [show {p : Ω × Bool | nativeBinaryDetail E a e d H D.k p.1 ≠ none} =
      {ω | nativeBinaryDetail E a e d H D.k ω ≠ none} ×ˢ univ by ext p; simp]
    rw [measureReal_prod_prod, probReal_univ, mul_one]
  refine ⟨floorOnly_pullback E measurePreserving_fst floor, fun _ _ _ ↦ rfl,
    fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ ↦ rfl, ?_, hn, ?_, ?_⟩
  · rw [hr]
    exact (hidden_complete_record E H).2.2
  · rw [hmass]
    exact haccuracy.1
  · change (hiddenLaw μ).real {ω | nativeBinaryDetail E a e d H D.k ω.1 = some ω.2} /
      (hiddenLaw μ).real {ω | nativeBinaryDetail E a e d H D.k ω.1 ≠ none} = 1 / 2
    exact haccuracy.2

end
end MindFormal.A897RecallCompletion
