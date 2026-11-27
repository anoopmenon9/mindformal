import MindFormal.Tools.GroupsWorld.RowEnergy
import MindFormal.Tools.ItoMultiplication
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Bounded operators act on all original source coordinates with the
same operator bound. This includes bounded predictable multiplication. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

def mapRow (T : ℝ≥0)
    (L : Lp ℝ 2 (predMeasure ℱ μ T) →L[ℝ] Lp ℝ 2 (predMeasure ℱ μ T))
    (f : OriginalRow ℱ μ T J) : OriginalRow ℱ μ T J := by
  refine ⟨fun j ↦ L (f j), ?_⟩
  refine @Memℓp.mono' J (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T)) 2
    (fun _ ↦ inferInstance) (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T))
    (fun _ ↦ inferInstance) _ _
    (@lp.memℓp J (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T)) 2
      (fun _ ↦ inferInstance) (‖L‖ • f)) ?_
  intro j
  simpa only [lp.coeFn_smul, Pi.smul_apply, norm_smul, norm_norm] using L.le_opNorm (f j)

theorem mapRow_apply (T : ℝ≥0)
    (L : Lp ℝ 2 (predMeasure ℱ μ T) →L[ℝ] Lp ℝ 2 (predMeasure ℱ μ T))
    (f : OriginalRow ℱ μ T J) (j : J) : mapRow T L f j = L (f j) := rfl

theorem mapRow_norm (T : ℝ≥0)
    (L : Lp ℝ 2 (predMeasure ℱ μ T) →L[ℝ] Lp ℝ 2 (predMeasure ℱ μ T))
    (f : OriginalRow ℱ μ T J) : ‖mapRow T L f‖ ≤ ‖L‖ * ‖f‖ := by
  calc
    _ ≤ ‖‖L‖ • f‖ := by
      apply @lp.norm_mono J (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T))
        (fun _ ↦ inferInstance) (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T))
        (fun _ ↦ inferInstance) 2 (by norm_num)
      intro j
      simpa only [mapRow_apply, lp.coeFn_smul, Pi.smul_apply, norm_smul, norm_norm]
        using L.le_opNorm (f j)
    _ = _ := by rw [norm_smul, norm_norm]

end
end MindFormal.GroupsWorld
