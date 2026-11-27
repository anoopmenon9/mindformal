import MindFormal.Run.A881RecallReports.RecallRace

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A881RecallReports
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention CompanionBounds
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The numerator is the complete assembled input, with every signed
relation, value, focus and external input retained. -/
def nativeNumerator (a : A) (ω : Ω) (t : ℝ) : Fin (N a) → ℝ :=
  GivenCompleteHistory.support E.observed a t.toNNReal ω

def nativeOtherPool (a : A) (i : Fin (N a)) (ω : Ω) (t : ℝ) : ℝ :=
  (E.observed.member a).activity.σ +
    ∑ j ∈ Finset.univ.erase i, nativeNumerator E a ω t j

theorem native_numerator_nonnegative (a : A) (ω : Ω) (t : ℝ) (i : Fin (N a)) :
    0 ≤ nativeNumerator E a ω t i :=
  (E.observed.member a).drift.transform.nonneg _

theorem native_pool_lower (a : A) (i : Fin (N a)) (ω : Ω) (t Jlo Splus : ℝ)
    (hJ : 0 < Jlo) (hi : Jlo ≤ nativeNumerator E a ω t i)
    (hS : nativeOtherPool E a i ω t ≤ Splus) :
    max (Jlo / (Jlo + Splus) - (E.observed.member a).activity.g) 0 ≤
      targetPath E a i ω t := by
  exact full_pool_lower _ _ _ i (E.observed.member a).activity.σ_pos
    (native_numerator_nonnegative E a ω t) hJ hi hS

theorem native_pool_upper (a : A) (i : Fin (N a)) (ω : Ω) (t Jhi Sminus : ℝ)
    (hS : 0 < Sminus) (hi : nativeNumerator E a ω t i ≤ Jhi)
    (hother : Sminus ≤ nativeOtherPool E a i ω t) :
    targetPath E a i ω t ≤
      max (Jhi / (Jhi + Sminus) - (E.observed.member a).activity.g) 0 := by
  exact full_pool_upper _ _ _ i (E.observed.member a).activity.σ_pos
    (native_numerator_nonnegative E a ω t) hS hi hother

end
end MindFormal.A881RecallReports
