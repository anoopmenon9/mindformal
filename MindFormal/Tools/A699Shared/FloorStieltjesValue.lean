import MindFormal.Tools.A699Shared.FloorTest
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set Filter GroupsWorld StieltjesParts
open MathFin.QuadraticVariationL2 MathFin.ItoIntegralBrownian
open scoped NNReal Topology

theorem stieltjes_integrand_congr (H : ℝ≥0) (K g f : ℝ≥0 → ℝ)
    (hv : BoundedVariationOn K (Icc 0 H)) (hc : ContinuousOn K (Icc 0 H))
    (hg : ContinuousOn g (Icc 0 H)) (hf : ContinuousOn f (Icc 0 H))
    (he : EqOn g f (Icc 0 H)) : localIntegral H K g = localIntegral H K f := by
  have h1 := OwnNoiseToolkit.tendsto_left_sums_integral_local H K g hv hc hg
  have h2 := OwnNoiseToolkit.tendsto_left_sums_integral_local H K f hv hc hf
  apply tendsto_nhds_unique h1
  apply h2.congr'
  apply Eventually.of_forall
  intro n
  apply Finset.sum_congr rfl
  intro k hk
  rw [he ⟨bot_le, unifPart_le_T (Finset.mem_range.mp hk).le⟩]

theorem stieltjes_constant_value (H : ℝ≥0) (K : ℝ≥0 → ℝ) (c : ℝ)
    (hv : BoundedVariationOn K (Icc 0 H)) (hc : ContinuousOn K (Icc 0 H)) :
    localIntegral H K (fun _ ↦ c) = c * (K H - K 0) := by
  have h := tendsto_left_sums_local H K (fun _ ↦ c) hv hc continuousOn_const
  simp only [sub_self, mul_zero, Finset.sum_const_zero] at h
  have he := tendsto_nhds_unique h (tendsto_const_nhds (x := (0 : ℝ)))
  linarith

/-- A physical floor push integrates a test weight to its value at zero
times the total push. The proof permits singular continuous regulators. -/
theorem floor_stieltjes_value (H : ℝ≥0) (K X g : ℝ≥0 → ℝ) (c : ℝ)
    (hK : MonotoneOn K (Icc 0 H)) (hKc : ContinuousOn K (Icc 0 H))
    (hg : ContinuousOn g (Icc 0 H)) (hX : ∀ t ∈ Icc 0 H, 0 ≤ X t)
    (hcontact : ∀ t ∈ Icc 0 H, X t = 0 → g t = c)
    (hflat : ∀ a b : ℝ≥0, a ≤ b → b ≤ H →
      (∀ t ∈ Icc a b, 0 < X t) → K a = K b) :
    localIntegral H K g = c * (K H - K 0) := by
  have hz := floor_stieltjes_zero H K X (fun t ↦ g t - c) hK hKc
    (hg.sub continuousOn_const) hX
    (fun t ht he ↦ by rw [hcontact t ht he, sub_self]) hflat
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hKc
  have hv := hK.boundedVariationOn
    (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hC t ht)
  rw [A605Feature.stieltjes_integrand_sub H K g (fun _ ↦ c) hv hKc hg
    continuousOn_const, stieltjes_constant_value H K c hv hKc] at hz
  exact sub_eq_zero.1 hz

end
end MindFormal.A699Shared
