import MindFormal.Tools.GroupsWorld.OccupationStops
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Every locally bounded input is covered by the occupation stops.
The bounds may depend on the entire draw and prescribed finite history. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Fintype I]
  {ℱ : Filtration ℝ≥0 mΩ}

omit mΩ in
theorem excessOccupation_zero_of_bound
    (u : ℝ≥0 → Ω → I → ℝ) (U : ℝ≥0) (ω : Ω) {H t : ℝ≥0}
    (hU : ∀ s ≤ H, ‖u s ω‖ ≤ U) (ht : t ≤ H) : excessOccupation u U t ω = 0 := by
  change (∫ s in Ioc 0 t, excessIndicator u U s ω ∂timeMeasure) = 0
  apply setIntegral_eq_zero_of_ae_eq_zero
  exact .of_forall fun s hs ↦ by
    simp only [excessIndicator, not_lt.mpr (hU s (hs.2.trans ht)), ite_false]

theorem le_occupationStop_of_bound {u : ℝ≥0 → Ω → I → ℝ}
    (hu : Progressive ℱ u) (U : ℝ≥0) (ω : Ω) {H : ℝ≥0}
    (hU : ∀ t ≤ H, ‖u t ω‖ ≤ U) : (H : WithTop ℝ≥0) ≤ occupationStop u U ω := by
  apply le_iInf
  intro k
  apply le_of_not_gt
  intro hbad
  obtain ⟨t, ht, hnorm⟩ := (exitTime_le_iff
    (Z := occupationController u U)
    (continuous_pi fun _ ↦ continuous_excessOccupation hu U ω) H).mp hbad.le
  have hz : occupationController u U t ω = 0 := by
    funext i
    exact excessOccupation_zero_of_bound u U ω hU ht
  rw [hz, norm_zero] at hnorm
  exact (not_le.mpr (by positivity : (0 : ℝ) < ((k + 1 : ℝ≥0)⁻¹ : ℝ≥0))) hnorm

theorem occupationStop_coverage {u : ℝ≥0 → Ω → I → ℝ}
    (hu : Progressive ℱ u) (ω : Ω)
    (hlocal : ∀ H : ℝ≥0, ∃ R : ℝ, ∀ t ≤ H, ‖u t ω‖ ≤ R) (H : ℝ≥0) :
    ∃ n : ℕ, (H : WithTop ℝ≥0) < occupationStop u n ω := by
  obtain ⟨R, hR⟩ := hlocal (H + 1)
  obtain ⟨n, hn⟩ := exists_nat_ge R
  refine ⟨n, lt_of_lt_of_le ?_ (le_occupationStop_of_bound hu n ω
    (fun t ht ↦ (hR t ht).trans hn))⟩
  exact WithTop.coe_lt_coe.mpr (lt_add_one H)

end
end MindFormal.GroupsWorld
