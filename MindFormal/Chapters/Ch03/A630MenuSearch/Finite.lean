import MindFormal.Run.A630MenuSearch.FiniteWinner
import MindTag
set_option linter.style.header false
namespace MindFormal.A630MenuSearch
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair A630TwoRaces
open scoped NNReal BigOperators
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {P : Prefix.Parameters E a H}
namespace PulseBudget
variable {C : FiniteData P} (D : PulseBudget C)
/-- 03.21.26 / SF1.15--16. Complete source stream, II/III/trace and every native pulse are paid
in the finite prefix bound. Original rows share one F1 stopped event. Strict score/rival margins
give the actual first action at the stated probability; the reference is never called the mean.
-/
@[clause "03.21" 26]
theorem result_03_21_26_L634 [Finite J] (noise : Prefix.Noise P)
    {Lx Lv margin : ℝ} (hLx : 0 ≤ Lx) (hLv : 0 ≤ Lv)
    (read : D.ReadControl Lx Lv) (error : D.scoreError Lx Lv < margin)
    (w : Fin (N a)) (hout : (E.observed.member a).reads.outputs w = true)
    (deadline : (E.observed.member a).reads.actionBar + margin ≤ D.referenceScore H w)
    (rivals : ∀ t ∈ Icc 0 (H : ℝ), ∀ j, j ≠ w →
      (E.observed.member a).reads.outputs j = true →
        D.referenceScore t j ≤ (E.observed.member a).reads.actionBar - margin) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - noise.failure ≤ μ.real good ∧
      good ⊆ C.winner w ∧ ∀ ω ∈ good, ∀ t ≤ H,
        (t : WithTop ℝ≥0) ≤ P.endTime ω → ∀ i,
        |mindActivity (E.observed.path a t ω) i - C.reference t i| ≤ D.activityError ∧
        |readAtValue (E.observed.member a).reads.output (mindValue (E.observed.path a t ω) i)
          (mindActivity (E.observed.path a t ω) i).toNNReal - D.referenceScore t i| ≤
          D.scoreError Lx Lv :=
  D.winner_event noise hLx hLv read error w hout deadline rivals
end PulseBudget
end
end MindFormal.A630MenuSearch
