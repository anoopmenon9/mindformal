import MindTag
import MindFormal.Run.A641Awareness.RecurrenceIntervals

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal Matrix
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Constant full-rank additive activity noise forces open empty-aware
intervals arbitrarily late in every supplied complete global native
continuation. The original finite sources, normal zero floor, all moving
writers, focus rotations, action races and strict-past returns are retained.
Positive definiteness is the printed Gram-matrix condition. No initial
moment, stationary law, native restart or desired recurrence is assumed. -/
@[clause "23.6" 55]
theorem result_23_6_55_L645
    (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB) (a : A)
    (floor : ∀ i,(E.normal.range a).lower (.inr (.inl i))=some 0)
    (uncapped : ∀ i,(E.normal.range a).upper (.inr (.inl i))=none)
    (L : Matrix (Fin (N a)) J ℝ) (hL : (L*L.transpose).PosDef)
    (hloading : ∀ i t ω j,(E.observed.member a).amplitude
      (E.observed.path a t ω,E.observed.input t ω a,E.observed.rawMode t ω a)
        (.inr (.inl i)) j=L i j)
    (hα : 0 < (E.observed.member a).reads.awarenessBar) :
    ∀ᵐ ω ∂μ,∀ R : ℝ,∃ u v : ℝ,R < u ∧ u < v ∧ 0 ≤ u ∧
      ∀ t ∈ Ioo u v,∀ i,mindActivity (E.observed.path a t.toNNReal ω) i <
        (E.observed.member a).reads.awarenessBar :=
  native_empty_intervals E a floor uncapped L hL hloading _ hα

end
end MindFormal.A641Awareness
