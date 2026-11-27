import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.FiniteGaps
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def gapSet (k : ℕ) (γ : ℝ) : Set ℝ :=
  Ioo ((k : ℝ)*(10+γ)+10) (((k : ℝ)+1)*(10+γ))
def mask (N : ℕ) (γ : ℝ) : ℝ → ℝ :=
  (⋃ k : Fin N,gapSet k γ).indicator (fun _ ↦ 1)
def envelope (N : ℕ) (γ : ℝ) : ℝ → ℝ :=
  fun t ↦ ∑ k : Fin N,(gapSet k γ).indicator (fun _ ↦ (1 : ℝ)) t

theorem mask_measurable (N : ℕ) (γ : ℝ) : Measurable (mask N γ) :=
  measurable_const.indicator (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo)

theorem mask_bounds (N : ℕ) (γ t : ℝ) : 0 ≤ mask N γ t ∧ mask N γ t ≤ 1 := by
  unfold mask
  by_cases ht : t∈⋃ k : Fin N,gapSet k γ <;> simp [ht]

theorem mask_le_envelope (N : ℕ) (γ t : ℝ) : mask N γ t ≤ envelope N γ t := by
  have hnon (k : Fin N) : 0 ≤ (gapSet k γ).indicator (fun _ ↦ (1 : ℝ)) t := by
    by_cases hk : t∈gapSet k γ <;> simp [hk]
  by_cases ht : t∈⋃ k : Fin N,gapSet k γ
  · obtain ⟨k,hk⟩ := mem_iUnion.mp ht
    have hs := Finset.single_le_sum (fun j _ ↦ hnon j) (Finset.mem_univ k)
    simpa only [mask,indicator_of_mem ht,envelope,indicator_of_mem hk] using hs
  · simpa only [mask,indicator_of_notMem ht,envelope] using
      Finset.sum_nonneg (fun k _ ↦ hnon k)

theorem gap_integrable (k : ℕ) (γ : ℝ) :
    Integrable ((gapSet k γ).indicator (fun _ ↦ (1 : ℝ))) volume := by
  apply (integrable_indicator_iff measurableSet_Ioo).mpr
  exact integrableOn_const (measure_Ioo_lt_top.ne)

theorem envelope_integrable (N : ℕ) (γ : ℝ) : Integrable (envelope N γ) volume := by
  exact integrable_finsetSum _ (fun k _ ↦ gap_integrable k γ)

theorem mask_integrable (N : ℕ) (γ : ℝ) : Integrable (mask N γ) volume := by
  apply (envelope_integrable N γ).mono' (mask_measurable N γ).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t ↦ by
    rw [Real.norm_eq_abs,abs_of_nonneg (mask_bounds N γ t).1]
    exact mask_le_envelope N γ t

theorem mask_interval (N : ℕ) (γ a b : ℝ) :
    IntervalIntegrable (mask N γ) volume a b :=
  (mask_integrable N γ).intervalIntegrable

theorem integral_mask_le (N : ℕ) {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t,mask N γ s) ≤ N*γ := by
  have hh : (∫ s in (0 : ℝ)..t,mask N γ s) ≤ ∫ s,envelope N γ s := by
    rw [intervalIntegral.integral_of_le ht]
    apply (setIntegral_mono_on (mask_integrable N γ).integrableOn
      (envelope_integrable N γ).integrableOn measurableSet_Ioc
      (fun s _ ↦ mask_le_envelope N γ s)).trans
    apply setIntegral_le_integral (envelope_integrable N γ)
    exact Filter.Eventually.of_forall fun s ↦ Finset.sum_nonneg fun k _ ↦ by
      by_cases hk : s∈gapSet k γ <;> simp [hk]
  have he : (∫ s,envelope N γ s)=N*γ := by
    unfold envelope
    rw [integral_finsetSum Finset.univ (fun (k : Fin N) _ ↦ gap_integrable k γ)]
    have hg (k : Fin N) :
        (∫ s,(gapSet k γ).indicator (fun _ ↦ (1 : ℝ)) s)=γ := by
      rw [integral_indicator (show MeasurableSet (gapSet k γ) from measurableSet_Ioo),
        setIntegral_const,smul_eq_mul,mul_one]
      unfold gapSet
      rw [Real.volume_real_Ioo_of_le (by nlinarith)]
      ring
    simp_rw [hg]
    simp
  exact hh.trans_eq he

def frontMask (N : ℕ) (γ : ℝ) : ℝ → ℝ := fun t ↦ if t=0 then 1 else mask N γ t

theorem frontMask_measurable (N : ℕ) (γ : ℝ) : Measurable (frontMask N γ) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const (mask_measurable N γ)

theorem frontMask_bounds (N : ℕ) (γ t : ℝ) :
    0 ≤ frontMask N γ t ∧ frontMask N γ t ≤ 1 := by
  unfold frontMask
  by_cases ht : t=0 <;> simp only [ht,ite_true,ite_false]
  · norm_num
  · exact mask_bounds N γ t

theorem frontMask_ae (N : ℕ) (γ : ℝ) : frontMask N γ =ᵐ[volume] mask N γ := by
  filter_upwards [volume.ae_ne 0] with t ht
  simp only [frontMask,ht,ite_false]

theorem frontMask_interval (N : ℕ) (γ a b : ℝ) :
    IntervalIntegrable (frontMask N γ) volume a b :=
  ((mask_integrable N γ).congr (frontMask_ae N γ).symm).intervalIntegrable

theorem integral_frontMask_le (N : ℕ) {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t,frontMask N γ s) ≤ N*γ := by
  have he : (∫ s in (0 : ℝ)..t,frontMask N γ s)=(∫ s in (0 : ℝ)..t,mask N γ s) :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.mono (frontMask_ae N γ) (fun _ h _ ↦ h))
  rw [he]
  exact integral_mask_le N hγ ht

end
end MindFormal.A595Carried.FiniteGaps
