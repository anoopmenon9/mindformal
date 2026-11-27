import MindFormal.Tools.DeterministicBrownianShift.TwoMode
set_option linter.style.header false

namespace MindFormal.DeterministicBrownianShift
noncomputable section
open Set MeasureTheory

/-- Nonnegative accumulated loss makes each realized backward kernel
at most one, even when the loss is merely integrable. -/
theorem nonnegative_kernel_le_one {μ : ℝ → ℝ} {H t : ℝ}
    (hμ : IntervalIntegrable μ volume 0 H) (ht : t ∈ Icc 0 H)
    (hμ₀ : ∀ s ∈ Icc 0 H, 0 ≤ μ s) : doseKernel μ H t ≤ 1 := by
  have hH := ht.1.trans ht.2
  have h₀ : IntervalIntegrable μ volume 0 t := hμ.mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl ht.2)
  have h₁ : IntervalIntegrable μ volume t H := hμ.mono_set (by
    rw [uIcc_of_le ht.2, uIcc_of_le hH]
    exact Icc_subset_Icc ht.1 le_rfl)
  have he := intervalIntegral.integral_add_adjacent_intervals h₀ h₁
  have hn : 0 ≤ ∫ s in t..H, μ s := intervalIntegral.integral_nonneg ht.2
    (fun s hs ↦ hμ₀ s ⟨ht.1.trans hs.1, hs.2⟩)
  rw [doseKernel, Real.exp_le_one_iff]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def twoModeKernel (S : Submodule ℝ E) [S.HasOrthogonalProjection]
    (μ ν : ℝ → ℝ) (H t : ℝ) (z : E) : E :=
  twoMode S (doseKernel μ H t) (doseKernel ν H t) z

/-- CT1 C4: the full rank-one loss propagator contracts Euclidean
row norm. In particular it does not pay the number of coordinates. -/
theorem two_mode_kernel_contraction (S : Submodule ℝ E) [S.HasOrthogonalProjection]
    {μ ν : ℝ → ℝ} {H t : ℝ} (hμ : IntervalIntegrable μ volume 0 H)
    (hν : IntervalIntegrable ν volume 0 H) (ht : t ∈ Icc 0 H)
    (hμ₀ : ∀ s ∈ Icc 0 H, 0 ≤ μ s) (hν₀ : ∀ s ∈ Icc 0 H, 0 ≤ ν s) (z : E) :
    ‖twoModeKernel S μ ν H t z‖ ≤ ‖z‖ :=
  twoMode_contraction S (doseKernel_pos μ H t).le
    (nonnegative_kernel_le_one hμ ht hμ₀) (doseKernel_pos ν H t).le
    (nonnegative_kernel_le_one hν ht hν₀) z

/-- CT1 C4: the full integrated forcing error costs its Euclidean
L¹ norm; neither the prediction mode nor its orthogonal complement is dropped. -/
theorem two_mode_forcing_bound (S : Submodule ℝ E) [S.HasOrthogonalProjection]
    {μ ν : ℝ → ℝ} {F : ℝ → E} {H : ℝ} (hH : 0 ≤ H)
    (hμ : IntervalIntegrable μ volume 0 H) (hν : IntervalIntegrable ν volume 0 H)
    (hμ₀ : ∀ t ∈ Icc 0 H, 0 ≤ μ t) (hν₀ : ∀ t ∈ Icc 0 H, 0 ≤ ν t)
    (hF : ContinuousOn F (Icc 0 H)) :
    ‖∫ t in (0 : ℝ)..H, twoModeKernel S μ ν H t (F t)‖ ≤
      ∫ t in (0 : ℝ)..H, ‖F t‖ := by
  have hFu : ContinuousOn F (uIcc 0 H) := by simpa only [uIcc_of_le hH] using hF
  have hPF : IntervalIntegrable (fun t ↦ S.starProjection (F t)) volume 0 H :=
    (S.starProjection.continuous.comp_continuousOn hFu).intervalIntegrable
  have hQF : IntervalIntegrable (fun t ↦ Sᗮ.starProjection (F t)) volume 0 H :=
    (Sᗮ.starProjection.continuous.comp_continuousOn hFu).intervalIntegrable
  have hI := (hPF.continuousOn_smul (doseKernel_continuousOn hμ)).add
    (hQF.continuousOn_smul (doseKernel_continuousOn hν))
  have hFn : IntervalIntegrable (fun t ↦ ‖F t‖) volume 0 H :=
    hFu.norm.intervalIntegrable
  apply (intervalIntegral.norm_integral_le_integral_norm hH).trans
  exact intervalIntegral.integral_mono_on hH hI.norm hFn
    (fun t ht ↦ two_mode_kernel_contraction S hμ hν ht hμ₀ hν₀ (F t))

end
end MindFormal.DeterministicBrownianShift
