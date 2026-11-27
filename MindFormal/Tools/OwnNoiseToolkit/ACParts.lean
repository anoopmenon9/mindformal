import MindFormal.Tools.ItoPartsStopped
import MindFormal.Tools.OwnNoiseToolkit.ACStieltjes
set_option linter.style.header false

/-! Joint Itô parts for adapted absolutely continuous factors, with a merely integrable
pathwise derivative, on one full-measure event before evaluation at a random time. -/
namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
namespace StieltjesParts

/-- Splitting the correction for a stopped continuous path cancels the factor's later change. -/
theorem stopped_correction_ac (T t : ℝ≥0) (ht : t ≤ T) (w v : ℝ → ℝ) (g : ℝ≥0 → ℝ)
    (hw : AbsolutelyContinuousOnInterval w 0 T)
    (hv : IntervalIntegrable v volume 0 T)
    (hd : ∀ᵐ x, x ∈ uIcc (0 : ℝ) T → HasDerivAt w (v x) x) (hg : Continuous g) :
    w T * g t - (∫ x in (0 : ℝ)..(T : ℝ), g (min x.toNNReal t) * v x) =
      w t * g t - (∫ x in (0 : ℝ)..(t : ℝ), g x.toNNReal * v x) := by
  have htt : (t : ℝ) ≤ T := ht
  have h01 : IntervalIntegrable (fun x : ℝ ↦ g (min x.toNNReal t) * v x) volume 0 T :=
    hv.continuousOn_mul (hg.comp (continuous_real_toNNReal.min continuous_const)).continuousOn
  have h0t : IntervalIntegrable (fun x : ℝ ↦ g (min x.toNNReal t) * v x) volume 0 t :=
    h01.mono_set (by
      simpa only [uIcc_of_le (show (0 : ℝ) ≤ t from t.2),
        uIcc_of_le (show (0 : ℝ) ≤ T from T.2)] using Icc_subset_Icc (a₁ := (0 : ℝ)) le_rfl htt)
  have htT : IntervalIntegrable (fun x : ℝ ↦ g (min x.toNNReal t) * v x) volume t T :=
    h01.mono_set (by
      simpa only [uIcc_of_le htt, uIcc_of_le (show (0 : ℝ) ≤ T from T.2)] using
        Icc_subset_Icc (b₁ := (T : ℝ)) (show (0 : ℝ) ≤ t from t.2) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals h0t htT]
  have hp : (∫ x in (0 : ℝ)..(t : ℝ), g (min x.toNNReal t) * v x) =
      ∫ x in (0 : ℝ)..(t : ℝ), g x.toNNReal * v x := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Icc (0 : ℝ) t := by simpa only [uIcc_of_le (show (0 : ℝ) ≤ t from t.2)] using hx
    change g (min x.toNNReal t) * v x = g x.toNNReal * v x
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hx'.2)]
  have htail : (∫ x in (t : ℝ)..(T : ℝ), g (min x.toNNReal t) * v x) =
      g t * (w T - w t) := by
    calc
      _ = ∫ x in (t : ℝ)..(T : ℝ), g t * v x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le htt] at hx
        change g (min x.toNNReal t) * v x = g t * v x
        rw [min_eq_right (by exact_mod_cast (le_trans hx.1 (Real.le_coe_toNNReal x)))]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have hs : Icc (t : ℝ) T ⊆ Icc 0 (T : ℝ) := Icc_subset_Icc t.2 le_rfl
        have hs' : uIcc (t : ℝ) T ⊆ uIcc (0 : ℝ) T := by
          rw [uIcc_of_le htt, uIcc_of_le T.coe_nonneg]
          exact hs
        rw [← (hw.mono hs').integral_deriv_eq_sub]
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hd] with x hx hxt
        exact (hx (hs' (uIoc_subset_uIcc hxt))).deriv.symm
  rw [hp, htail]
  ring

end StieltjesParts
namespace ItoFiltration
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- Joint parts with an AC factor and its merely integrable a.e. derivative. -/
theorem itoVecCont_mulWeightOn_parts_of_absolutelyContinuous [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (w v : ℝ → Ω → ℝ)
    (hw : IsStronglyPredictable ℱ (fun t : ℝ≥0 ↦ w t)) {C : ℝ}
    (hC : ∀ t ∈ Icc 0 T, ∀ ω, |w t ω| ≤ C)
    (hac : ∀ᵐ ω ∂μ, AbsolutelyContinuousOnInterval (fun t ↦ w t ω) 0 T)
    (hv : ∀ᵐ ω ∂μ, IntervalIntegrable (fun t ↦ v t ω) volume 0 T)
    (hd : ∀ᵐ ω ∂μ, ∀ᵐ x, x ∈ uIcc (0 : ℝ) T → HasDerivAt (fun t ↦ w t ω) (v x ω) x)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    itoVecCont B T (fun j ↦ mulWeightOn T (fun t ↦ w t) hw hC (f j)) T =ᵐ[μ] fun ω ↦
      w T ω * itoVecCont B T f T ω -
        ∫ x in (0 : ℝ)..(T : ℝ), itoVecCont B T f x.toNNReal ω * v x ω := by
  have hr : ∀ᵐ ω ∂μ,
      ContinuousOn (fun t : ℝ≥0 ↦ w t ω) (Icc 0 T) ∧
        BoundedVariationOn (fun t : ℝ≥0 ↦ w t ω) (Icc 0 T) :=
    hac.mono fun ω hω ↦ OwnNoiseToolkit.regularity_of_absolutelyContinuous T _ hω
  filter_upwards [itoVecCont_mulWeightOn_parts hB T (fun t ↦ w t) hw hC
    (hr.mono fun _ h ↦ h.1) (hr.mono fun _ h ↦ h.2) f,
    hac, hv, hd, (itoVecCont_spec hB T f).1] with ω hp hacω hvω hdω hcω
  rw [hp, OwnNoiseToolkit.localIntegral_eq_intervalIntegral_of_absolutelyContinuous T
    _ _ _ hacω hvω hdω hcω.continuousOn]

/-- The joint C¹ identity at any deterministic time up to the integrand's working horizon. -/
theorem itoVecCont_mulWeightOn_parts_ac_at [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T t : ℝ≥0) (ht : t ≤ T) (w v : ℝ → Ω → ℝ)
    (hw : IsStronglyPredictable ℱ (fun t : ℝ≥0 ↦ w t)) {C : ℝ}
    (hC : ∀ t ∈ Icc 0 T, ∀ ω, |w t ω| ≤ C)
    (hac : ∀ᵐ ω ∂μ, AbsolutelyContinuousOnInterval (fun t ↦ w t ω) 0 T)
    (hv : ∀ᵐ ω ∂μ, IntervalIntegrable (fun t ↦ v t ω) volume 0 T)
    (hd : ∀ᵐ ω ∂μ, ∀ᵐ x, x ∈ uIcc (0 : ℝ) T → HasDerivAt (fun t ↦ w t ω) (v x ω) x)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    itoVecCont B T (fun j ↦ mulWeightOn T (fun t ↦ w t) hw hC (f j)) t =ᵐ[μ] fun ω ↦
      w t ω * itoVecCont B T f t ω -
        ∫ x in (0 : ℝ)..(t : ℝ), itoVecCont B T f x.toNNReal ω * v x ω := by
  let hτ := isStoppingTime_const ℱ t
  let S := stopSet (fun _ : Ω ↦ (t : WithTop ℝ≥0))
  let hS := measurableSet_stopSet hτ
  let f' := fun j ↦ restrictPred S hS (f j)
  have h := itoVecCont_mulWeightOn_parts_of_absolutelyContinuous hB T w v hw hC hac hv hd f'
  have hmul : (fun j ↦ mulWeightOn T (fun t ↦ w t) hw hC (f' j)) =
      fun j ↦ restrictPred S hS (mulWeightOn T (fun t ↦ w t) hw hC (f j)) := by
    funext j
    exact mulWeightOn_restrictPred T (fun t ↦ w t) hw hC S hS (f j)
  rw [hmul] at h
  filter_upwards [h, itoVecCont_stopSet hB T f hτ,
    itoVecCont_stopSet hB T (fun j ↦ mulWeightOn T (fun t ↦ w t) hw hC (f j)) hτ,
    hac, hv, hd, (itoVecCont_spec hB T f).1] with ω hω hstop hwstop hacω hvω hdω hcω
  have he (s : ℝ≥0) : (min (s : WithTop ℝ≥0) t).untopA = min s t := by
    rw [← WithTop.coe_min]; rfl
  have hstop' : ∀ s, itoVecCont B T f' s ω = itoVecCont B T f (min s t) ω := by
    intro s
    have h1 := hstop s
    change itoVecCont B T f' s ω = itoVecCont B T f (min (s : WithTop ℝ≥0) t).untopA ω at h1
    rwa [he] at h1
  have hwstop' := hwstop T
  change itoVecCont B T (fun j ↦ restrictPred S hS (mulWeightOn T (fun t ↦ w t) hw hC (f j))) T ω =
    itoVecCont B T (fun j ↦ mulWeightOn T (fun t ↦ w t) hw hC (f j))
      (min (T : WithTop ℝ≥0) t).untopA ω at hwstop'
  rw [he, min_eq_right ht] at hwstop'
  rw [hwstop'] at hω
  simp_rw [hstop', min_eq_right ht] at hω
  exact hω.trans (StieltjesParts.stopped_correction_ac T t ht (fun s ↦ w s ω)
    (fun s ↦ v s ω) (fun s ↦ itoVecCont B T f s ω) hacω hvω hdω hcω)

/-- The identity holds on one event of probability one for every time in the working horizon.
This quantifier order permits evaluation at a random boundary. -/
theorem itoVecCont_mulWeightOn_parts_ac_all [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (w v : ℝ → Ω → ℝ)
    (hw : IsStronglyPredictable ℱ (fun t : ℝ≥0 ↦ w t)) {C : ℝ}
    (hC : ∀ t ∈ Icc 0 T, ∀ ω, |w t ω| ≤ C)
    (hac : ∀ᵐ ω ∂μ, AbsolutelyContinuousOnInterval (fun t ↦ w t ω) 0 T)
    (hv : ∀ᵐ ω ∂μ, IntervalIntegrable (fun t ↦ v t ω) volume 0 T)
    (hd : ∀ᵐ ω ∂μ, ∀ᵐ x, x ∈ uIcc (0 : ℝ) T → HasDerivAt (fun t ↦ w t ω) (v x ω) x)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      itoVecCont B T (fun j ↦ mulWeightOn T (fun t ↦ w t) hw hC (f j)) t ω =
        w t ω * itoVecCont B T f t ω -
          ∫ x in (0 : ℝ)..(t : ℝ), itoVecCont B T f x.toNNReal ω * v x ω := by
  let N := itoVecCont B T (fun j ↦ mulWeightOn T (fun t ↦ w t) hw hC (f j))
  let M := itoVecCont B T f
  let Y := fun (t : ℝ≥0) ω ↦ w ((min t T : ℝ≥0) : ℝ) ω * M (min t T) ω -
    ∫ x in (0 : ℝ)..((min t T : ℝ≥0) : ℝ), M x.toNNReal ω * v x ω
  have hY : ∀ᵐ ω ∂μ, Continuous (fun t ↦ Y t ω) := by
    filter_upwards [hac, hv, (itoVecCont_spec hB T f).1] with ω hacω hvω hMω
    have hwω := (OwnNoiseToolkit.regularity_of_absolutelyContinuous T (fun s ↦ w s ω) hacω).1
    have hclamp : Continuous (fun s : ℝ≥0 ↦ min s T) := continuous_id.min continuous_const
    have hclampR : Continuous (fun s : ℝ≥0 ↦ ((min s T : ℝ≥0) : ℝ)) :=
      continuous_subtype_val.comp hclamp
    have hwc : Continuous (fun s : ℝ≥0 ↦ w (min s T) ω) :=
      hwω.comp_continuous hclamp (fun _ ↦ ⟨bot_le, min_le_right _ _⟩)
    have hi : IntervalIntegrable (fun x : ℝ ↦ M x.toNNReal ω * v x ω) volume 0 T :=
      hvω.continuousOn_mul (hMω.comp continuous_real_toNNReal).continuousOn
    have hp := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rw [uIcc_of_le (show (0 : ℝ) ≤ T from T.2)] at hp
    exact (hwc.mul (hMω.comp hclamp)).sub
      (hp.comp_continuous hclampR (fun s ↦ ⟨(min s T).2, by exact_mod_cast min_le_right s T⟩))
  have hN : ∀ᵐ ω ∂μ, Continuous (fun t ↦ N (min t T) ω) :=
    (itoVecCont_spec hB T _).1.mono fun _ h ↦ h.comp (continuous_id.min continuous_const)
  have he := ae_forall_eq_of_continuous hN hY (fun t ↦
    itoVecCont_mulWeightOn_parts_ac_at hB T (min t T) (min_le_right _ _) w v hw hC hac hv hd f)
  filter_upwards [he] with ω hω t ht
  simpa only [N, Y, M, min_eq_left ht] using hω t


end ItoFiltration
end
end MindFormal
