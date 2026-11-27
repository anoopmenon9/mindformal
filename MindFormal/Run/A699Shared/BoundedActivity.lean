import MindFormal.Run.A699Shared.BoundedLoading
import MindFormal.Run.A699Shared.AdaptedNative
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter ItoFiltration GroupsWorld GivenCompleteHistory
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

theorem native_energy_coordinate_bound (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (G : ℝ≥0)
    (hb : ∀ᵐ ω ∂μ, ∀ t, ∑ j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j) ^ 2 ≤ G ^ 2) :
    ∀ᵐ ω ∂μ, ∀ t j, |(E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j| ≤ G := by
  filter_upwards [hb] with ω hω t j
  apply (sq_le_sq₀ (abs_nonneg _) G.coe_nonneg).mp
  rw [sq_abs]
  exact (Finset.single_le_sum (fun k _ ↦ sq_nonneg ((E.observed.member a).amplitude
    (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c k))
      (Finset.mem_univ j)).trans (hω t)

theorem boundedNativeRow_energy_le (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (G H : ℝ≥0)
    (hb : ∀ᵐ ω ∂μ, ∀ t, ∑ j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j) ^ 2 ≤ G ^ 2) :
    ∀ᵐ p ∂predMeasure ℱ μ H, ∑ j, (boundedNativeRow E a c G H j p) ^ 2 ≤ G ^ 2 := by
  have hc := native_energy_coordinate_bound E a c G hb
  let u := boundedNativeLoading E a c G
  have hu := boundedNativeLoading_progressive E a c G
  have hU := boundedNativeLoading_bound E a c G
  have hm := stronglyMeasurable_boundedPredVersion hu G hU (measurable_progressive_path hu)
  have he : ∀ᵐ p ∂predMeasure ℱ μ H, ∑ j, (boundedPredVersion G u p j) ^ 2 ≤ G ^ 2 := by
    apply ae_predMeasure_of_ae_ae
    · exact measurableSet_le (Finset.measurable_sum _ fun j _ ↦
        ((measurable_pi_apply j).comp hm.measurable).pow_const 2) measurable_const
    · filter_upwards [boundedNativeLoading_original E a c G hc, hb] with ω ho hb
      filter_upwards [ae_boundedPredVersion_eq hU (measurable_progressive_path hu) ω]
        with t ht
      rw [ht, ho t]
      exact hb t
  filter_upwards [he, ae_all_iff.mpr fun j ↦ progressiveRow_ae hu G hU H j]
    with p hp hr
  simpa only [boundedNativeRow, hr] using hp

/-- The compact native innovation is precisely its bounded original row
integral, simultaneously through the horizon. The loading may depend on
all physical coordinates, both native clocks and the causal world. -/
theorem nativeDriver_bounded (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (G H : ℝ≥0)
    (hb : ∀ᵐ ω ∂μ, ∀ t j, |(E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j| ≤ G) :
    ∀ᵐ ω ∂μ, ∀ t : HorizonTime (H : ℝ),
      nativeDriver E a c H ω t - nativeDriver E a c H ω ⟨0, le_rfl, H.coe_nonneg⟩ =
        itoVecCont B H (boundedNativeRow E a c G H) ⟨t, t.property.1⟩ ω := by
  have he (k : ℕ) : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      t ≤ (E.equations.window k).time ω → innovation E k a c ω t =
        progressiveIntegral (boundedNativeLoading_progressive E a c G) G
          (boundedNativeLoading_bound E a c G) hB t ω := by
    let w := E.equations.window k
    filter_upwards [rowCont_stopSet hB k (boundedNativeRow E a c G k) w.stopping,
      progressiveIntegral_horizon (boundedNativeLoading_progressive E a c G) G
        (boundedNativeLoading_bound E a c G) hB k] with ω hs hi t ht
    change rowCont hB k (w.rows a c) (t : ℝ).toNNReal ω = _
    rw [Real.toNNReal_coe, native_bounded_row E a c G hb k, hs t]
    change rowCont hB k (boundedNativeRow E a c G k) (min t (w.time ω)) ω = _
    rw [min_eq_left ht]
    exact (hi t (ht.trans (w.time_le ω))).symm
  filter_upwards [nativeDriver_original E a c H, ae_all_iff.mpr he,
    progressiveIntegral_horizon (boundedNativeLoading_progressive E a c G) G
      (boundedNativeLoading_bound E a c G) hB H,
    rowCont_finite hB H (boundedNativeRow E a c G H)] with ω ⟨k, hk, hw⟩ hi hH hf t
  have hwt (s : HorizonTime (H : ℝ)) : nativeDriver E a c H ω s =
      rowCont hB H (boundedNativeRow E a c G H) ⟨s, s.property.1⟩ ω := by
    rw [hw s]
    have hsn : (⟨s, s.property.1⟩ : ℝ≥0) ≤ H := s.property.2
    have hs := hi k ⟨s, s.property.1⟩ (hsn.trans hk)
    change innovation E k a c ω (s : ℝ) = _ at hs
    exact hs.trans (hH _ hsn)
  rw [hwt t, hwt ⟨0, le_rfl, H.coe_nonneg⟩]
  change rowCont hB H (boundedNativeRow E a c G H) ⟨t, t.property.1⟩ ω -
    rowCont hB H (boundedNativeRow E a c G H) 0 ω = _
  rw [rowCont_zero, sub_zero, hf]

end
end MindFormal.A699Shared
