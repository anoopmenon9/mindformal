import MindFormal.Tools.A617Settling.ProductChangeMeasure
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The corrected original Brownian sources have their actual joint product
law on the whole finite horizon under the bounded adapted likelihood. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open DeterministicBrownianShift.Joint
open MathFin.WienerIntegralL2
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

omit [Fintype J] in
theorem endpoint_test_eval (T : ℝ≥0) (j : J) (t : Iic T) (k : J) :
    (timeLift (ℱ := ℱ) (μ := μ) T (endpointIntegrand T j t) k : ℝ≥0 × Ω → ℝ)
      =ᵐ[predMeasure ℱ μ T] fun p ↦ if k = j then
        (if p.1 ∈ Ioc 0 (t : ℝ≥0) then 1 else 0) else 0 := by
  change (deterministicLp (ℱ := ℱ) (μ := μ) T
    (if k = j then stepIndicatorLp T ⟨(0,t), bot_le, t.2⟩ else 0) : ℝ≥0 × Ω → ℝ) =ᵐ[_] _
  by_cases hk : k = j
  · simp only [ite_eq_left hk]
    rw [deterministicLp_stepIndicator]
    filter_upwards [coeFn_emb (μ := μ) T
      (elementary (ℱ := ℱ) (C := 1) (a := 0) (b := t) bot_le t.2
        (fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ by simp))] with p hp
    rw [hp]
    exact elementary_eval _ _ _ _ _ _ _
  · simp only [ite_eq_right hk, map_zero]
    exact Lp.coeFn_zero ℝ 2 (predMeasure ℱ μ T)

omit [Fintype J] in
theorem endpoint_test_bound (T : ℝ≥0) (j : J) (t : Iic T) (k : J) :
    ∀ᵐ p ∂predMeasure ℱ μ T,
      |timeLift (ℱ := ℱ) (μ := μ) T (endpointIntegrand T j t) k p| ≤ 1 := by
  filter_upwards [endpoint_test_eval (ℱ := ℱ) (μ := μ) T j t k] with p hp
  rw [hp]
  split_ifs <;> norm_num

omit [Fintype J] in
theorem endpoint_cross_energy [Finite J] (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    (j : J) (t : Iic T) :
    rowCovPath (finiteRow T f)
      (finiteRow T (timeLift (ℱ := ℱ) (μ := μ) T (endpointIntegrand T j t))) T =ᵐ[μ]
        driftPath (fun p ↦ f j p) T t := by
  let := Fintype.ofFinite J
  let E := elementary (ℱ := ℱ) (T := T) (C := 1) (a := 0) (b := t)
    (show (0 : ℝ≥0) ≤ t from bot_le) t.2
    (fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ by simp)
  let β : ℝ≥0 × Ω → ℝ := fun p ↦ f j p * E.val p.1 p.2
  have hβ : Measurable[ℱ.predictable] β := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (Lp.stronglyMeasurable (f j)).measurable.mul E.val.isStronglyPredictable.measurable
  have he : rowCovDensity (finiteRow T f)
      (finiteRow T (timeLift (ℱ := ℱ) (μ := μ) T (endpointIntegrand T j t)))
        =ᵐ[predMeasure ℱ μ T] β := by
    filter_upwards [ae_all_iff.mpr fun k ↦ endpoint_test_eval (ℱ := ℱ) (μ := μ) T j t k]
      with p hp
    rw [rowCovDensity, tsum_fintype]
    calc
      _ = ∑ k : J, if k = j then β p else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        change f k p * timeLift T (endpointIntegrand T j t) k p = _
        rw [hp k]
        by_cases hk : k = j
        · subst k
          simp only [ite_true]
          change f j p * _ = f j p * E.val p.1 p.2
          rw [elementary_eval]
        · rw [ite_eq_right hk, mul_zero, ite_eq_right hk]
      _ = β p := by simp
  have hd := driftPath_congr_pred T (rowCovDensity_measurable _ _) hβ he
  filter_upwards [hd] with ω hω
  change driftPath _ T T ω = _
  rw [hω]
  change (∫ s in Ioc 0 (min T T), β (s,ω) ∂timeMeasure) =
    ∫ s in Ioc 0 (min (t : ℝ≥0) T), f j (s,ω) ∂timeMeasure
  rw [min_self, min_eq_left t.2]
  have hp (s : ℝ≥0) : β (s,ω) = (Ioc 0 (t : ℝ≥0)).indicator
      (fun s ↦ f j (s,ω)) s := by
    change f j (s,ω) * E.val s ω = _
    dsimp only [E]
    rw [elementary_eval]
    simp only [Set.indicator_apply]
    split_ifs <;> ring
  rw [integral_congr_ae (Eventually.of_forall hp), setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc_right t.2)]

def correctedBrownian (B : J → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (j : J) (t : ℝ≥0) (ω : Ω) : ℝ :=
  B j t ω - driftPath (fun p ↦ f j p) T t ω

omit [Fintype J] [IsProbabilityMeasure μ] in
theorem correctedBrownian_measurable (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (j : J) (t : ℝ≥0) :
    Measurable (correctedBrownian B T f j t) :=
  (hB.measurable j t).sub (((stronglyAdapted_driftPath
    (Lp.stronglyMeasurable (f j)) T t).measurable).mono (ℱ.le t) le_rfl)

theorem bounded_corrected_product_law (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ C) :
    IdentDistrib (fun ω (p : J × Iic T) ↦ correctedBrownian B T f p.1 p.2 ω)
      (fun ω (p : J × Iic T) ↦ B p.1 p.2 ω) (boundedTilt hB T f) μ := by
  apply corrected_tests_identDistrib hB T f C 1 hC (by norm_num) hf
    (fun p : J × Iic T ↦ endpointIntegrand T p.1 p.2)
    (fun p k ↦ endpoint_test_bound T p.1 p.2 k)
    (fun p ↦ correctedBrownian_measurable hB T f p.1 p.2) (fun p ↦ hB.measurable p.1 p.2)
  · intro p
    filter_upwards [(boundedTilt_equivalent hB T f).1.ae_le
      (linearIntegral_endpoint hB T p.1 p.2), (boundedTilt_equivalent hB T f).1.ae_le
        (endpoint_cross_energy T f p.1 p.2)] with ω hi hc
    have hi' : itoVec hB T (timeLift T (endpointIntegrand T p.1 p.2)) ω =
        B p.1 p.2 ω := by
      simpa only [linearIntegral_eq, timeLift, LinearMap.coe_mk, AddHom.coe_mk] using hi
    change B p.1 p.2 ω - driftPath (fun z ↦ f p.1 z) T p.2 ω =
      itoVec hB T (timeLift T (endpointIntegrand T p.1 p.2)) ω -
        rowCovPath (finiteRow T f) (finiteRow T (timeLift T (endpointIntegrand T p.1 p.2))) T ω
    rw [hi', hc]
  · intro p
    exact (linearIntegral_endpoint hB T p.1 p.2).symm

end
end MindFormal.A617Settling
