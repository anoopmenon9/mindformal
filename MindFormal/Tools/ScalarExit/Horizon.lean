import MindFormal.Tools.ScalarExit.FiniteExit
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- OC1.15's finite-horizon bill uses the integer number of completed blocks.
The remaining part of the horizon can only decrease the nonexit event. -/
theorem horizon_exit_bound {Ω J : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B) (j : J)
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    (hc : ∀ ω, Continuous fun t ↦ X t ω)
    {ν d L σ : ℝ} (hν : 0 ≤ ν) (H h : ℝ≥0) (hh : 0 < h)
    (equation : ∀ ω s t, s ≤ t → X t ω-X s ω =
      (∫ u in (s:ℝ)..(t:ℝ), ν*(d-X u.toNNReal ω))+σ*(B j t ω-B j s ω)) :
    μ.real {ω | (H:WithTop ℝ≥0) < levelHit (fun t ω ↦ |X t ω|) L ω} ≤
      ((gaussianReal 0 h).real {z | |σ*z| ≤ 2*L+ν*(|d|+L)*h})^⌊H/h⌋₊ := by
  have ht : (⌊H/h⌋₊:ℝ≥0)*h ≤ H :=
    (le_div_iff₀ hh).mp (Nat.floor_le (show (0:ℝ≥0) ≤ H/h from zero_le))
  apply (measureReal_mono (show {ω | (H:WithTop ℝ≥0) < levelHit (fun t ω ↦ |X t ω|) L ω} ⊆
      {ω | (((⌊H/h⌋₊:ℝ≥0)*h:ℝ≥0):WithTop ℝ≥0) < levelHit (fun t ω ↦ |X t ω|) L ω} from
        fun _ hω ↦ lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht) hω)).trans
  exact finite_exit_bound hB j X hX hc hν h equation ⌊H/h⌋₊

end
end MindFormal.ScalarExit
