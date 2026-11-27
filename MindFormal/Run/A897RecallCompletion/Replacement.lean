import MindFormal.Run.A881RecallReports.DetailAccuracy

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A897RecallCompletion
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention CompanionBounds A881RecallReports
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Independent signed-detail replacement, without either a setting-time
gap or a confidence-scale gap. The native II learning bill and the actual
permitted V probe force the answer; the alternative has zero event input
and positive internal activity during its writing episodes. -/
theorem native_replacement (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (e d c : Fin (N a)) (H : ℝ≥0) (D : DetailLearningData E a e d c H) :
    ∀ᵐ ω ∂μ, LearnedDetailPremises E a e d c H D ω →
      ((nativeClock E a H ω false).search D.k).event = some ((D.s : ℝ) + D.h, e) ∧
      D.toDetailData.approximation E a e d c H ω ∧
      ∀ u ∈ Icc (0 : ℝ) D.s, u ∈ D.episodes →
        E.observed.input u.toNNReal ω a e = 0 ∧ 0 < activityPath E a e ω u := by
  filter_upwards [native_learned_wrong_from_data E floor a e d c H D,
    native_detail_approximation E a e d c H D.toDetailData] with ω hw ha p
  exact ⟨hw p, ha p.probe, native_learned_internal E a e d c H D ω p⟩

end
end MindFormal.A897RecallCompletion
