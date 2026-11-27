import MindFormal.Tools.GroupsWorld.RegulatorIntegral
import MindFormal.Tools.GroupsWorld.StoppedFiniteVariation
set_option linter.style.header false

/-! Linearity and the paired zero-floor sign for genuine Stieltjes
integrals. All statements allow singular continuous regulator increments. -/
namespace MindFormal.A605Feature
noncomputable section
open Filter Set GroupsWorld StieltjesParts
open scoped NNReal Topology BigOperators
open MathFin.QuadraticVariationL2 MathFin.ItoIntegralBrownian

private theorem bv_neg {f : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf : BoundedVariationOn f (Icc 0 T)) :
    BoundedVariationOn (fun t ↦ -f t) (Icc 0 T) := by
  simpa only [Function.comp_def, Pi.neg_apply, id_eq] using
    LipschitzWith.id.neg.comp_boundedVariationOn hf

theorem stieltjes_add (T : ℝ≥0) (K L g : ℝ≥0 → ℝ)
    (hK : BoundedVariationOn K (Icc 0 T)) (hL : BoundedVariationOn L (Icc 0 T))
    (hcK : ContinuousOn K (Icc 0 T)) (hcL : ContinuousOn L (Icc 0 T))
    (hcg : ContinuousOn g (Icc 0 T)) :
    localIntegral T (fun t ↦ K t + L t) g =
      localIntegral T K g + localIntegral T L g := by
  have h := (OwnNoiseToolkit.tendsto_left_sums_integral_local T K g hK hcK hcg).add
    (OwnNoiseToolkit.tendsto_left_sums_integral_local T L g hL hcL hcg)
  have hh := OwnNoiseToolkit.tendsto_left_sums_integral_local T (fun t ↦ K t + L t) g
    (boundedVariationOn_add_real hK hL) (hcK.add hcL) hcg
  apply tendsto_nhds_unique hh
  convert h using 1
  funext n
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem stieltjes_sub (T : ℝ≥0) (K L g : ℝ≥0 → ℝ)
    (hK : BoundedVariationOn K (Icc 0 T)) (hL : BoundedVariationOn L (Icc 0 T))
    (hcK : ContinuousOn K (Icc 0 T)) (hcL : ContinuousOn L (Icc 0 T))
    (hcg : ContinuousOn g (Icc 0 T)) :
    localIntegral T (fun t ↦ K t - L t) g =
      localIntegral T K g - localIntegral T L g := by
  have h := (OwnNoiseToolkit.tendsto_left_sums_integral_local T K g hK hcK hcg).sub
    (OwnNoiseToolkit.tendsto_left_sums_integral_local T L g hL hcL hcg)
  have hv : BoundedVariationOn (fun t ↦ K t - L t) (Icc 0 T) := by
    simpa only [sub_eq_add_neg] using boundedVariationOn_add_real hK (bv_neg hL)
  have hh := OwnNoiseToolkit.tendsto_left_sums_integral_local T (fun t ↦ K t - L t) g
    hv (hcK.sub hcL) hcg
  apply tendsto_nhds_unique hh
  convert h using 1
  funext n
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem stieltjes_integrand_sub (T : ℝ≥0) (K g f : ℝ≥0 → ℝ)
    (hK : BoundedVariationOn K (Icc 0 T)) (hcK : ContinuousOn K (Icc 0 T))
    (hcg : ContinuousOn g (Icc 0 T)) (hcf : ContinuousOn f (Icc 0 T)) :
    localIntegral T K (fun t ↦ g t - f t) =
      localIntegral T K g - localIntegral T K f := by
  have h := (OwnNoiseToolkit.tendsto_left_sums_integral_local T K g hK hcK hcg).sub
    (OwnNoiseToolkit.tendsto_left_sums_integral_local T K f hK hcK hcf)
  have hh := OwnNoiseToolkit.tendsto_left_sums_integral_local T K (fun t ↦ g t - f t)
    hK hcK (hcg.sub hcf)
  apply tendsto_nhds_unique hh
  convert h using 1
  funext n
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem stieltjes_const_mul (T : ℝ≥0) (K g : ℝ≥0 → ℝ) (c : ℝ)
    (hK : BoundedVariationOn K (Icc 0 T)) (hcK : ContinuousOn K (Icc 0 T))
    (hcg : ContinuousOn g (Icc 0 T)) :
    localIntegral T K (fun t ↦ c * g t) = c * localIntegral T K g := by
  have h := (OwnNoiseToolkit.tendsto_left_sums_integral_local T K g hK hcK hcg).const_mul c
  have hh := OwnNoiseToolkit.tendsto_left_sums_integral_local T K (fun t ↦ c * g t)
    hK hcK (continuousOn_const.mul hcg)
  apply tendsto_nhds_unique hh
  convert h using 1
  funext n
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem stieltjes_monotone_nonneg (T : ℝ≥0) (K g : ℝ≥0 → ℝ)
    (hm : MonotoneOn K (Icc 0 T)) (hcK : ContinuousOn K (Icc 0 T))
    (hcg : ContinuousOn g (Icc 0 T)) (hg : ∀ t ∈ Icc 0 T, 0 ≤ g t) :
    0 ≤ localIntegral T K g := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcK
  have hK := hm.boundedVariationOn
    (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hC t ht)
  apply ge_of_tendsto (OwnNoiseToolkit.tendsto_left_sums_integral_local T K g hK hcK hcg)
  apply Eventually.of_forall
  intro n
  apply Finset.sum_nonneg
  intro k hk
  have hk' := Finset.mem_range.mp hk
  exact mul_nonneg (hg _ ⟨bot_le, unifPart_le_T hk'.le⟩)
    (sub_nonneg.mpr (hm ⟨bot_le, unifPart_le_T hk'.le⟩
      ⟨bot_le, unifPart_le_T hk'⟩ (unifPart_mono T n (Nat.le_succ k))))

/-- The complete paired floor term, with each own-contact integral zero
and both cross integrals nonnegative. -/
theorem paired_floor_nonpos (T : ℝ≥0) (X Y K L : ℝ≥0 → ℝ)
    (hX : ContinuousOn X (Icc 0 T)) (hY : ContinuousOn Y (Icc 0 T))
    (hKc : ContinuousOn K (Icc 0 T)) (hLc : ContinuousOn L (Icc 0 T))
    (hKm : MonotoneOn K (Icc 0 T)) (hLm : MonotoneOn L (Icc 0 T))
    (hXn : ∀ t ∈ Icc 0 T, 0 ≤ X t) (hYn : ∀ t ∈ Icc 0 T, 0 ≤ Y t)
    (hKflat : ∀ a b : ℝ≥0, a ≤ b → b ≤ T →
      (∀ s ∈ Icc a b, 0 < X s) → K a = K b)
    (hLflat : ∀ a b : ℝ≥0, a ≤ b → b ≤ T →
      (∀ s ∈ Icc a b, 0 < Y s) → L a = L b) :
    localIntegral T (fun t ↦ K t - L t) (fun t ↦ 2*(X t-Y t)) ≤ 0 := by
  obtain ⟨CK,hCK⟩ := isCompact_Icc.exists_bound_of_continuousOn hKc
  obtain ⟨CL,hCL⟩ := isCompact_Icc.exists_bound_of_continuousOn hLc
  have hK := hKm.boundedVariationOn
    (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hCK t ht)
  have hL := hLm.boundedVariationOn
    (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hCL t ht)
  rw [stieltjes_sub T K L (fun t ↦ (2 : ℝ)*(X t-Y t)) hK hL hKc hLc
      (show ContinuousOn (fun t ↦ (2 : ℝ)*(X t-Y t)) (Icc 0 T) from
        continuousOn_const.mul (hX.sub hY)),
    stieltjes_const_mul T K (fun t ↦ X t-Y t) 2 hK hKc (hX.sub hY),
    stieltjes_const_mul T L (fun t ↦ X t-Y t) 2 hL hLc (hX.sub hY),
    stieltjes_integrand_sub T K X Y hK hKc hX hY,
    stieltjes_integrand_sub T L X Y hL hLc hX hY,
    monotone_stieltjes_zero T K X hKm hKc hX hXn hKflat,
    monotone_stieltjes_zero T L Y hLm hLc hY hYn hLflat]
  have hKY := stieltjes_monotone_nonneg T K Y hKm hKc hY hYn
  have hLX := stieltjes_monotone_nonneg T L X hLm hLc hX hXn
  linarith

end
end MindFormal.A605Feature
