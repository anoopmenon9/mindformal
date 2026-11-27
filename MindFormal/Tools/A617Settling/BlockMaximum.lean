import MindFormal.Tools.A617Settling.BlockNoise
import MindFormal.Tools.ReflectedSDE
set_option linter.style.header false

/-! Doob's estimate as a real L2 block allowance. The allowance is the
maximum of the actual innovation increment on that block. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} [IsProbabilityMeasure μ]

def noiseMaximum (M : ℝ≥0 → Ω → ℝ) (H : ℝ≥0) (ω : Ω) : ℝ :=
  (⨆ t ≤ H, ‖M t ω‖ₑ).toReal

omit mΩ in
theorem noiseMaximum_nonneg (M : ℝ≥0 → Ω → ℝ) (H : ℝ≥0) (ω : Ω) :
    0 ≤ noiseMaximum M H ω := ENNReal.toReal_nonneg

theorem martingale_maximum (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hc : ∀ᵐ ω ∂μ, Continuous (fun t ↦ M t ω)) (H : ℝ≥0) (h2 : MemLp (M H) 2 μ) :
    MemLp (noiseMaximum M H) 2 μ ∧
    lpNorm (noiseMaximum M H) 2 μ ^ 2 ≤ 4 * ∫ ω, M H ω ^ 2 ∂μ ∧
    ∀ᵐ ω ∂μ, ∀ t ≤ H, |M t ω| ≤ noiseMaximum M H ω := by
  let S := fun ω ↦ ⨆ t ≤ H, ‖M t ω‖ₑ
  have hSm : AEMeasurable S μ := ItoFiltration.aemeasurable_iSup_le
    (fun t ↦ ((hM.stronglyAdapted t).mono (ℱ.le t)).measurable.enorm) hc H
  have hD : (∫⁻ ω, S ω ^ 2 ∂μ) ≤
      ENNReal.ofReal (4 * ∫ ω, M H ω ^ 2 ∂μ) := by
    have h := martingale_sup_sq hM hc H
    rw [ItoFiltration.lintegral_enorm_sq h2, ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)] at h
    exact h
  have hfin : (∫⁻ ω, S ω ^ 2 ∂μ) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD
  have hSf : ∀ᵐ ω ∂μ, S ω < ∞ := by
    filter_upwards [ae_lt_top' (hSm.pow_const 2) hfin] with ω hω
    by_contra hn
    have htop : S ω = ∞ := top_unique (not_lt.mp hn)
    rw [htop] at hω
    norm_num at hω
  have hi : Integrable (fun ω ↦ noiseMaximum M H ω ^ 2) μ := by
    simpa only [noiseMaximum, S, ENNReal.toReal_pow] using
      integrable_toReal_of_lintegral_ne_top (hSm.pow_const 2) hfin
  have hm2 : MemLp (noiseMaximum M H) 2 μ :=
    (memLp_two_iff_integrable_sq hSm.ennreal_toReal.aestronglyMeasurable).mpr hi
  refine ⟨hm2, ?_, ?_⟩
  · rw [lpNorm_two_sq hm2]
    have he : (∫ ω, noiseMaximum M H ω ^ 2 ∂μ) =
        (∫⁻ ω, S ω ^ 2 ∂μ).toReal := by
      simpa only [noiseMaximum, S, ENNReal.toReal_pow] using
        integral_toReal (hSm.pow_const 2) (ae_lt_top' (hSm.pow_const 2) hfin)
    rw [he]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hD
    rwa [ENNReal.toReal_ofReal (mul_nonneg (by norm_num)
      (integral_nonneg fun ω ↦ sq_nonneg _))] at h
  · filter_upwards [hSf] with ω hω t ht
    have hle : ‖M t ω‖ₑ ≤ S ω := le_iSup₂ (f := fun t (_ : t ≤ H) ↦ ‖M t ω‖ₑ) t ht
    have hr := ENNReal.toReal_mono hω.ne hle
    simpa only [noiseMaximum, S, Real.enorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg _)] using hr

theorem martingale_block_maximum (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hc : ∀ᵐ ω ∂μ, Continuous (fun t ↦ M t ω)) (a H : ℝ≥0)
    (h2 : MemLp (fun ω ↦ M (a + H) ω - M a ω) 2 μ) :
    MemLp (noiseMaximum (fun t ω ↦ M (a + t) ω - M a ω) H) 2 μ ∧
    lpNorm (noiseMaximum (fun t ω ↦ M (a + t) ω - M a ω) H) 2 μ ^ 2 ≤
      4 * ∫ ω, (M (a + H) ω - M a ω) ^ 2 ∂μ ∧
    ∀ᵐ ω ∂μ, ∀ t ≤ H, |M (a + t) ω - M a ω| ≤
      noiseMaximum (fun t ω ↦ M (a + t) ω - M a ω) H ω := by
  let hmono : Monotone (fun t : ℝ≥0 ↦ a + t) := fun _ _ h ↦ by
    simpa only [add_comm] using add_le_add_left h a
  let ℱ' := ℱ.indexComap hmono
  have hconst : Martingale (fun _ : ℝ≥0 ↦ M a) ℱ' μ := by
    apply martingale_const_fun ℱ' μ
    · change StronglyMeasurable[ℱ (a + 0)] (M a)
      rw [add_zero]
      exact hM.stronglyAdapted a
    · exact hM.integrable a
  have hshift : Martingale (fun t ω ↦ M (a + t) ω - M a ω) ℱ' μ :=
    (hM.indexComap hmono).sub hconst
  exact martingale_maximum _ hshift (hc.mono fun ω hω ↦
    (hω.comp (continuous_const.add continuous_id)).sub continuous_const) H h2

end
end MindFormal.A617Settling
