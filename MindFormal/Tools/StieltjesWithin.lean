import MindFormal.Tools.StieltjesTimeIntegral
set_option linter.style.header false

/-! Integration by parts with the one-sided derivative at the beginning of a run.
This avoids a false two-sided derivative requirement for the native trace at time zero. -/
namespace MindFormal.StieltjesParts
noncomputable section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

/-- A continuous derivative within the nonnegative time axis suffices for continuity
and finite variation on every compact horizon. -/
theorem regularity_of_hasDerivWithinAt (T : ℝ≥0) (w v : ℝ → ℝ)
    (hv : ContinuousOn v (Icc 0 (T : ℝ)))
    (hd : ∀ x ∈ Icc 0 (T : ℝ), HasDerivWithinAt w (v x) (Ici 0) x) :
    ContinuousOn (fun t : ℝ≥0 ↦ w t) (Icc 0 T) ∧
      BoundedVariationOn (fun t : ℝ≥0 ↦ w t) (Icc 0 T) := by
  have hmap : MapsTo NNReal.toReal (Icc 0 T) (Icc 0 (T : ℝ)) :=
    fun t ht ↦ ⟨t.coe_nonneg, ht.2⟩
  have hwc : ContinuousOn w (Icc 0 (T : ℝ)) := fun t ht ↦
    ((hd t ht).continuousWithinAt).mono Icc_subset_Ici_self
  refine ⟨hwc.comp NNReal.continuous_coe.continuousOn hmap, ?_⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  have hL : LipschitzOnWith ⟨max C 0, le_max_right _ _⟩ w (Icc 0 (T : ℝ)) :=
    (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun x hx ↦ (hd x hx).mono Icc_subset_Ici_self) (fun x hx ↦ by
        change ‖v x‖ ≤ max C 0
        exact (hC x hx).trans (le_max_left _ _))
  have hid : BoundedVariationOn NNReal.toReal (Icc 0 T) :=
    (show MonotoneOn NNReal.toReal (Icc 0 T) from fun _ _ _ _ h ↦ h).boundedVariationOn
      (C := (T : ℝ)) (fun t ht ↦ by
        rw [abs_of_nonneg t.coe_nonneg]
        exact_mod_cast ht.2)
  exact hL.comp_boundedVariationOn hmap hid

/-- The ordinary time correction remains valid when the derivative at zero is one-sided. -/
theorem localIntegral_eq_intervalIntegral_of_hasDerivWithinAt (T : ℝ≥0) (w v : ℝ → ℝ)
    (g : ℝ≥0 → ℝ) (hv : ContinuousOn v (Icc 0 (T : ℝ)))
    (hd : ∀ x ∈ Icc 0 (T : ℝ), HasDerivWithinAt w (v x) (Ici 0) x)
    (hg : ContinuousOn g (Icc 0 T)) :
    localIntegral T (fun t ↦ w t) g =
      ∫ x in (0 : ℝ)..(T : ℝ), g x.toNNReal * v x := by
  have hreg := regularity_of_hasDerivWithinAt T w v hv hd
  rw [localIntegral_eq_timeIntegral T (fun t ↦ w t) g (fun t ↦ v t) hreg.2 hreg.1 hg]
  · rw [setIntegral_Ioc_timeMeasure]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx0 : 0 ≤ x := (uIcc_of_le T.coe_nonneg ▸ hx).1
    simp only [Real.toNNReal_of_nonneg hx0, NNReal.coe_mk]
  · exact (hv.comp NNReal.continuous_coe.continuousOn
      (fun t ht ↦ ⟨t.coe_nonneg, ht.2⟩)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · intro a b hab hbT
    rw [setIntegral_timeMeasure_eq_interval v hab]
    symm
    have hs : Icc (a : ℝ) b ⊆ Icc 0 (T : ℝ) := Icc_subset_Icc a.coe_nonneg hbT
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (show (a : ℝ) ≤ b from hab)
    · intro x hx
      exact ((hd x (hs hx)).continuousWithinAt.mono Icc_subset_Ici_self).mono hs
    · intro x hx
      exact (hd x (hs ⟨hx.1.le, hx.2.le⟩)).hasDerivAt
        (Ici_mem_nhds (a.coe_nonneg.trans_lt hx.1))
    · exact (hv.mono hs).intervalIntegrable_of_Icc hab

end
end MindFormal.StieltjesParts
