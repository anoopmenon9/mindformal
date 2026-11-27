import MindFormal.Tools.GroupsWorld.RowCutMaximal
import MindFormal.Tools.GroupsWorld.FiniteRows
import MindFormal.Tools.ReflectedSDE
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Vector bounds for the original rows. The only finite sum is over
state coordinates; the source energy remains a countable sum. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

def rowVector (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : I → OriginalRow ℱ μ T J) (t : ℝ≥0) (ω : Ω) (i : I) : ℝ :=
  rowCont hB T (f i) t ω

omit [Fintype I] in
theorem rowVector_adapted [Finite I] (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : I → OriginalRow ℱ μ T J) : StronglyAdapted ℱ (rowVector hB T f) := by
  intro t
  let _ := Fintype.ofFinite I
  have hm : ∀ i, StronglyMeasurable[ℱ t] fun ω ↦ rowCont hB T (f i) t ω :=
    fun i ↦ (rowCont_martingale hB T (f i)).stronglyAdapted t
  let : MeasurableSpace Ω := ℱ t
  exact (measurable_pi_iff.mpr fun i ↦ (hm i).measurable).stronglyMeasurable

omit [Fintype I] in
theorem rowVector_continuous [Countable I] (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : I → OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, Continuous fun t ↦ rowVector hB T f t ω := by
  filter_upwards [rowCont_rows_continuous hB T f] with ω hω
  exact continuous_pi hω

theorem rowVector_maximal [Countable J] (hB : BrownianFiltration μ ℱ B)
    (T s : ℝ≥0) (f : I → OriginalRow ℱ μ T J) :
    (∫⁻ ω, (⨆ r ≤ s, ‖rowVector hB T f r ω‖ₑ) ^ 2 ∂μ)
      ≤ 4 * ∑ i, ∑' j, ∫⁻ z in cutSet s, ‖f i j z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
  have hp : ∀ ω, (⨆ r ≤ s, ‖rowVector hB T f r ω‖ₑ) ^ 2
      ≤ ∑ i, (⨆ r ≤ s, ‖rowCont hB T (f i) r ω‖ₑ) ^ 2 := by
    intro ω
    rw [sq_iSup₂]
    refine iSup₂_le fun r hr ↦ (enorm_sq_le_sum _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    exact pow_le_pow_left₀ bot_le
      (le_iSup₂_of_le (f := fun r (_ : r ≤ s) ↦ ‖rowCont hB T (f i) r ω‖ₑ)
        r hr le_rfl) 2
  calc
    _ ≤ ∫⁻ ω, ∑ i, (⨆ r ≤ s, ‖rowCont hB T (f i) r ω‖ₑ) ^ 2 ∂μ := lintegral_mono hp
    _ = ∑ i, ∫⁻ ω, (⨆ r ≤ s, ‖rowCont hB T (f i) r ω‖ₑ) ^ 2 ∂μ :=
      lintegral_finsetSum' _ fun i _ ↦ runningMaxSq_aemeasurable
        (fun t ↦ (((rowCont_martingale hB T (f i)).stronglyAdapted t).mono
          (ℱ.le t)).measurable) (rowCont_continuous hB T (f i)) s
    _ ≤ ∑ i, 4 * ∑' j, ∫⁻ z in cutSet s, ‖f i j z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) :=
      Finset.sum_le_sum fun i _ ↦ rowCont_cut_maximal hB T s (f i)
    _ = _ := (Finset.mul_sum _ _ _).symm

omit [IsProbabilityMeasure μ] in
theorem originalRows_cut_energy_le [Countable J] (T s : ℝ≥0)
    (f : I → OriginalRow ℱ μ T J) :
    (∑ i, ∑' j, ∫⁻ z in cutSet s, ‖f i j z‖ₑ ^ 2 ∂(predMeasure ℱ μ T))
      ≤ ∑ i, ENNReal.ofReal (‖f i‖ ^ 2) := by
  apply Finset.sum_le_sum
  intro i _
  rw [← originalRow_energy T (f i), lintegral_tsum]
  · exact ENNReal.tsum_le_tsum fun j ↦ setLIntegral_le_lintegral _ _
  · intro j
    exact (Lp.aestronglyMeasurable (f i j)).enorm.pow_const 2

theorem rowVector_maximal_lt_top [Countable J] (hB : BrownianFiltration μ ℱ B)
    (T s : ℝ≥0) (f : I → OriginalRow ℱ μ T J) :
    (∫⁻ ω, (⨆ r ≤ s, ‖rowVector hB T f r ω‖ₑ) ^ 2 ∂μ) < ∞ :=
  ((rowVector_maximal hB T s f).trans
    (mul_le_mul_right (originalRows_cut_energy_le T s f) 4)).trans_lt
      (ENNReal.mul_lt_top (by norm_num) (ENNReal.sum_lt_top.mpr fun i _ ↦
        ENNReal.ofReal_lt_top))

end
end MindFormal.GroupsWorld
