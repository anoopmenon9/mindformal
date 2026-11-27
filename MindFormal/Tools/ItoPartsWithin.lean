import MindFormal.Tools.ItoPartsStopped
import MindFormal.Tools.StieltjesWithin
set_option linter.style.header false

/-!
The joint integration-by-parts identity with the one-sided derivative at zero,
simultaneously at all times up to a fixed horizon,
and hence at any bounded random time. This supplies the pathwise identity needed at exclusion
and expiry boundaries, rather than only equality at a single deterministic time.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace StieltjesParts

/-- Splitting the correction for a stopped continuous path cancels the factor's later change. -/
theorem stopped_correction_within (T t : ℝ≥0) (ht : t ≤ T) (w v : ℝ → ℝ) (g : ℝ≥0 → ℝ)
    (hv : ContinuousOn v (Icc 0 (T : ℝ)))
    (hd : ∀ x ∈ Icc 0 (T : ℝ), HasDerivWithinAt w (v x) (Ici 0) x) (hg : Continuous g) :
    w T * g t - (∫ x in (0 : ℝ)..(T : ℝ), g (min x.toNNReal t) * v x) =
      w t * g t - (∫ x in (0 : ℝ)..(t : ℝ), g x.toNNReal * v x) := by
  have htt : (t : ℝ) ≤ T := ht
  have hc : ContinuousOn (fun x : ℝ ↦ g (min x.toNNReal t) * v x) (Icc 0 (T : ℝ)) :=
    (hg.comp (continuous_real_toNNReal.min continuous_const)).continuousOn.mul hv
  have h01 : IntervalIntegrable (fun x : ℝ ↦ g (min x.toNNReal t) * v x) volume 0 T :=
    hc.intervalIntegrable_of_Icc T.2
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
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htt
        · intro x hx
          exact ((hd x (hs hx)).continuousWithinAt.mono Icc_subset_Ici_self).mono hs
        · intro x hx
          exact (hd x (hs ⟨hx.1.le, hx.2.le⟩)).hasDerivAt
            (Ici_mem_nhds (t.2.trans_lt hx.1))
        · exact (hv.mono hs).intervalIntegrable_of_Icc htt
  rw [hp, htail]
  ring

end StieltjesParts

namespace ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- The terminal integration-by-parts identity needs only the right derivative at zero. -/
theorem itoVecCont_mulWeightOn_parts_of_hasDerivWithinAt [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (w v : ℝ → Ω → ℝ)
    (hw : IsStronglyPredictable ℱ (fun t : ℝ≥0 ↦ w t)) {C : ℝ}
    (hC : ∀ t ∈ Icc 0 T, ∀ ω, |w t ω| ≤ C)
    (hv : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ v t ω) (Icc 0 (T : ℝ)))
    (hd : ∀ᵐ ω ∂μ, ∀ x ∈ Icc 0 (T : ℝ),
      HasDerivWithinAt (fun t ↦ w t ω) (v x ω) (Ici 0) x)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    itoVecCont B T (fun j ↦ mulWeightOn T (fun t ↦ w t) hw hC (f j)) T =ᵐ[μ] fun ω ↦
      w T ω * itoVecCont B T f T ω -
        ∫ x in (0 : ℝ)..(T : ℝ), itoVecCont B T f x.toNNReal ω * v x ω := by
  have hr : ∀ᵐ ω ∂μ,
      ContinuousOn (fun t : ℝ≥0 ↦ w t ω) (Icc 0 T) ∧
        BoundedVariationOn (fun t : ℝ≥0 ↦ w t ω) (Icc 0 T) := by
    filter_upwards [hv, hd] with ω hvω hdω
    exact StieltjesParts.regularity_of_hasDerivWithinAt T _ _ hvω hdω
  filter_upwards [itoVecCont_mulWeightOn_parts hB T (fun t ↦ w t) hw hC
    (hr.mono fun _ h ↦ h.1) (hr.mono fun _ h ↦ h.2) f,
    hv, hd, (itoVecCont_spec hB T f).1] with ω hp hvω hdω hcω
  rw [hp, StieltjesParts.localIntegral_eq_intervalIntegral_of_hasDerivWithinAt T
    _ _ _ hvω hdω hcω.continuousOn]

/-- The joint C¹ identity at any deterministic time up to the integrand's working horizon. -/
theorem itoVecCont_mulWeightOn_parts_within_at [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T t : ℝ≥0) (ht : t ≤ T) (w v : ℝ → Ω → ℝ)
    (hw : IsStronglyPredictable ℱ (fun t : ℝ≥0 ↦ w t)) {C : ℝ}
    (hC : ∀ t ∈ Icc 0 T, ∀ ω, |w t ω| ≤ C)
    (hv : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ v t ω) (Icc 0 (T : ℝ)))
    (hd : ∀ᵐ ω ∂μ, ∀ x ∈ Icc 0 (T : ℝ), HasDerivWithinAt (fun t ↦ w t ω) (v x ω) (Ici 0) x)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    itoVecCont B T (fun j ↦ mulWeightOn T (fun t ↦ w t) hw hC (f j)) t =ᵐ[μ] fun ω ↦
      w t ω * itoVecCont B T f t ω -
        ∫ x in (0 : ℝ)..(t : ℝ), itoVecCont B T f x.toNNReal ω * v x ω := by
  let hτ := isStoppingTime_const ℱ t
  let S := stopSet (fun _ : Ω ↦ (t : WithTop ℝ≥0))
  let hS := measurableSet_stopSet hτ
  let f' := fun j ↦ restrictPred S hS (f j)
  have h := itoVecCont_mulWeightOn_parts_of_hasDerivWithinAt hB T w v hw hC hv hd f'
  have hmul : (fun j ↦ mulWeightOn T (fun t ↦ w t) hw hC (f' j)) =
      fun j ↦ restrictPred S hS (mulWeightOn T (fun t ↦ w t) hw hC (f j)) := by
    funext j
    exact mulWeightOn_restrictPred T (fun t ↦ w t) hw hC S hS (f j)
  rw [hmul] at h
  filter_upwards [h, itoVecCont_stopSet hB T f hτ,
    itoVecCont_stopSet hB T (fun j ↦ mulWeightOn T (fun t ↦ w t) hw hC (f j)) hτ,
    hv, hd, (itoVecCont_spec hB T f).1] with ω hω hstop hwstop hvω hdω hcω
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
  exact hω.trans (StieltjesParts.stopped_correction_within T t ht (fun s ↦ w s ω)
    (fun s ↦ v s ω) (fun s ↦ itoVecCont B T f s ω) hvω hdω hcω)

/-- The identity holds on one event of probability one for every time in the working horizon.
This quantifier order permits evaluation at a random boundary. -/
theorem itoVecCont_mulWeightOn_parts_within_all [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (w v : ℝ → Ω → ℝ)
    (hw : IsStronglyPredictable ℱ (fun t : ℝ≥0 ↦ w t)) {C : ℝ}
    (hC : ∀ t ∈ Icc 0 T, ∀ ω, |w t ω| ≤ C)
    (hv : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ v t ω) (Icc 0 (T : ℝ)))
    (hd : ∀ᵐ ω ∂μ, ∀ x ∈ Icc 0 (T : ℝ), HasDerivWithinAt (fun t ↦ w t ω) (v x ω) (Ici 0) x)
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
    filter_upwards [hv, hd, (itoVecCont_spec hB T f).1] with ω hvω hdω hMω
    have hwω := (StieltjesParts.regularity_of_hasDerivWithinAt T
      (fun s ↦ w s ω) (fun s ↦ v s ω) hvω hdω).1
    have hclamp : Continuous (fun s : ℝ≥0 ↦ min s T) := continuous_id.min continuous_const
    have hclampR : Continuous (fun s : ℝ≥0 ↦ ((min s T : ℝ≥0) : ℝ)) :=
      continuous_subtype_val.comp hclamp
    have hwc : Continuous (fun s : ℝ≥0 ↦ w (min s T) ω) :=
      hwω.comp_continuous hclamp (fun _ ↦ ⟨bot_le, min_le_right _ _⟩)
    have hi : IntervalIntegrable (fun x : ℝ ↦ M x.toNNReal ω * v x ω) volume 0 T :=
      ((hMω.comp continuous_real_toNNReal).continuousOn.mul hvω).intervalIntegrable_of_Icc T.2
    have hp := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rw [uIcc_of_le (show (0 : ℝ) ≤ T from T.2)] at hp
    exact (hwc.mul (hMω.comp hclamp)).sub
      (hp.comp_continuous hclampR (fun s ↦ ⟨(min s T).2, by exact_mod_cast min_le_right s T⟩))
  have hN : ∀ᵐ ω ∂μ, Continuous (fun t ↦ N (min t T) ω) :=
    (itoVecCont_spec hB T _).1.mono fun _ h ↦ h.comp (continuous_id.min continuous_const)
  have he := ae_forall_eq_of_continuous hN hY (fun t ↦
    itoVecCont_mulWeightOn_parts_within_at hB T (min t T) (min_le_right _ _) w v hw hC hv hd f)
  filter_upwards [he] with ω hω t ht
  simpa only [N, Y, M, min_eq_left ht] using hω t

/-- Integration by parts at any random time bounded by the working horizon. No stopping-time
assumption is needed for evaluation of an identity already valid simultaneously at every time. -/
theorem itoVecCont_mulWeightOn_parts_within_randomTime [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (w v : ℝ → Ω → ℝ)
    (hw : IsStronglyPredictable ℱ (fun t : ℝ≥0 ↦ w t)) {C : ℝ}
    (hC : ∀ t ∈ Icc 0 T, ∀ ω, |w t ω| ≤ C)
    (hv : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ v t ω) (Icc 0 (T : ℝ)))
    (hd : ∀ᵐ ω ∂μ, ∀ x ∈ Icc 0 (T : ℝ), HasDerivWithinAt (fun t ↦ w t ω) (v x ω) (Ici 0) x)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (τ : Ω → ℝ≥0) (hτ : ∀ᵐ ω ∂μ, τ ω ≤ T) :
    (fun ω ↦ itoVecCont B T (fun j ↦ mulWeightOn T (fun t ↦ w t) hw hC (f j)) (τ ω) ω) =ᵐ[μ]
      fun ω ↦ w (τ ω) ω * itoVecCont B T f (τ ω) ω -
        ∫ x in (0 : ℝ)..((τ ω : ℝ≥0) : ℝ), itoVecCont B T f x.toNNReal ω * v x ω := by
  filter_upwards [itoVecCont_mulWeightOn_parts_within_all hB T w v hw hC hv hd f, hτ] with ω h hτω
  exact h (τ ω) hτω

end ItoFiltration
end
end MindFormal
