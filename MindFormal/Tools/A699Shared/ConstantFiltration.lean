import MindFormal.Tools.A699Shared.ConstantRows
import MindFormal.Tools.A699Shared.UnitBrownian
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open scoped NNReal ENNReal
variable {Ω J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

def constantSource (r : J → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := ∑ j, r j * B j t ω

theorem constantRow_energy (T : ℝ≥0) (r : J → ℝ) :
    rowEnergyDensity (constantOriginalRow (ℱ := ℱ) (μ := μ) T r) =ᵐ[predMeasure ℱ μ T]
      fun _ ↦ ∑ j, r j ^ 2 := by
  filter_upwards [ae_all_iff.mpr fun j ↦ coeFn_constRow (ℱ := ℱ) (μ := μ) T (r j)]
    with p hp
  rw [rowEnergyDensity_eq, tsum_fintype]
  apply Finset.sum_congr rfl
  intro j _
  change (constRow T (r j) p) ^ 2 = _
  rw [hp j]

theorem constantSource_brownian (hB : BrownianFiltration μ ℱ B) (r : J → ℝ)
    (hr : ∑ j, r j ^ 2 = 1) : IsBrownianReal (constantSource (B := B) r) μ := by
  apply isBrownian_of_unit_rows hB _
  · filter_upwards [ae_all_iff.mpr fun j ↦ (hB.brownian j).cont] with ω hω
    exact continuous_finsetSum _ fun j _ ↦ (hω j).const_mul (r j)
  · intro T
    refine ⟨constantOriginalRow T r, ?_, ?_⟩
    · simpa only [hr] using constantRow_energy (ℱ := ℱ) (μ := μ) T r
    · intro t ht
      filter_upwards [constantOriginalRow_integral hB T r,
        ae_all_iff.mpr fun j ↦ (hB.brownian j).eval_zero_ae_eq_zero] with ω hi hzero
      rw [hi t, min_eq_left ht]
      simp only [hzero, sub_zero, constantSource]

/-- Constant unit rows of the original Brownian bank remain Brownian in
the full original filtration. The independent-row condition is the printed
independence of the output innovations, expressed on their literal linear
combinations; it is not independence of native activities or targets.
This adapter retains the original ground and derives fresh increments from
the source filtration, permitting bounded adapted change of measure on
the output family without discarding any other native randomness. -/
theorem constantSource_filtration (hB : BrownianFiltration μ ℱ B)
    (r : I → J → ℝ) (hr : ∀ i, ∑ j, r i j ^ 2 = 1)
    (hi : iIndepFun (fun i ω t ↦ constantSource (B := B) (r i) t ω) μ) :
    BrownianFiltration μ ℱ (fun i ↦ constantSource (B := B) (r i)) := by
  refine ⟨fun i ↦ constantSource_brownian hB (r i) (hr i), ?_, hi, ?_⟩
  · intro i t
    change StronglyMeasurable[ℱ t] (fun ω ↦ ∑ j, r i j * B j t ω)
    exact (Finset.measurable_sum _ fun j _ ↦
      (hB.adapted j t).measurable.const_mul (r i j)).stronglyMeasurable
  · intro s
    let F : (J × ℝ≥0 → ℝ) → I × ℝ≥0 → ℝ := fun b p ↦ ∑ j, r p.1 j * b (j, p.2)
    have hm : Measurable F := by
      apply Measurable.of_eval
      intro p
      exact Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply (j, p.2)).const_mul _
    have he : (fun (ω : Ω) (p : I × ℝ≥0) ↦ constantSource (B := B) (r p.1) (s + p.2) ω -
        constantSource (B := B) (r p.1) s ω) =
        F ∘ (fun (ω : Ω) (p : J × ℝ≥0) ↦ B p.1 (s + p.2) ω - B p.1 s ω) := by
      funext ω p
      simp only [constantSource, Function.comp_apply, F, Finset.sum_sub_distrib, mul_sub]
    rw [he, ← MeasurableSpace.comap_comp]
    exact indep_of_indep_of_le_right (hB.future_independent s)
      (MeasurableSpace.comap_mono hm.comap_le)

theorem normalized_row_energy (r : J → ℝ) {G : ℝ} (hG : 0 < G)
    (hr : ∑ j, r j ^ 2 = G ^ 2) : ∑ j, (r j / G) ^ 2 = 1 := by
  simp only [div_pow, ← Finset.sum_div, hr, div_self (pow_ne_zero _ hG.ne')]

end
end MindFormal.A699Shared
