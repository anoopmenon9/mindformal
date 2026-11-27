import MindFormal.Run.A699Shared.NormInnovation
import MindFormal.Tools.A709HeldConcepts.ApertureIntegral
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A709HeldConcepts
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open A699Shared
open scoped NNReal ENNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Only the integrand's proof extension is stopped at H. The native
experiment and every one of its writers continue unchanged. -/
def apertureLoading (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (χ : ℝ) (H : ℝ≥0)
    (t : ℝ≥0) (ω : Ω) : J → ℝ := unitNativeLoading E a c χ (min t H) ω

theorem apertureLoading_bound (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (χ : ℝ) (H t : ℝ≥0) (ω : Ω) :
    ‖apertureLoading E a c χ H t ω‖ ≤ (1 : ℝ≥0) :=
  unitNativeLoading_bound E a c χ (min t H) ω

theorem apertureLoading_progressive (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (χ : ℝ) (H : ℝ≥0) :
    Progressive ℱ (apertureLoading E a c χ H) :=
  progressive_time_min (unitNativeLoading_progressive E a c χ) H

theorem apertureLoading_original (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) {χ : ℝ} (hχ : 0 < χ)
    (H : ℝ≥0)
    (hn : ∀ᵐ ω ∂μ, ∀ t ≤ H, (∑ j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j) ^ 2)
        = χ ^ 2) :
    ∀ᵐ ω ∂μ, ∀ t, apertureLoading E a c χ H t ω = fun j ↦
      (E.observed.member a).amplitude
        (E.observed.path a (min t H) ω, E.observed.input (min t H) ω a,
          E.observed.rawMode (min t H) ω a) c j / χ := by
  filter_upwards [E.observed.physical, hn] with ω hp hnω t
  let s := min t H
  have he (j : J) := (E.admitted a).nativeLoading_eq
    (E.observed.input s ω a) (E.observed.rawMode s ω a) (E.observed.path a s ω)
    (E.observed.input_nonnegative s ω a) (E.observed.rawMode_binary s ω a) (hp a s) c j
  change unitNativeLoading E a c χ s ω = _
  unfold unitNativeLoading
  simp_rw [he]
  apply clampBox_of_mem
  apply mem_closedBall_zero_iff.mpr
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  have hs : ((E.observed.member a).amplitude
      (E.observed.path a s ω, E.observed.input s ω a, E.observed.rawMode s ω a) c j) ^ 2
      ≤ χ ^ 2 := by
    rw [← hnω s (min_le_right _ _)]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ((E.observed.member a).amplitude
      (E.observed.path a s ω, E.observed.input s ω a, E.observed.rawMode s ω a) c k))
        (Finset.mem_univ j)
  have ha := (sq_le_sq₀ (abs_nonneg _) hχ.le).mp (by simpa only [sq_abs] using hs)
  simpa only [Real.norm_eq_abs, abs_div, abs_of_pos hχ] using (div_le_one hχ).mpr ha

theorem apertureLoading_energy (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) {χ : ℝ} (hχ : 0 < χ)
    (H : ℝ≥0)
    (hn : ∀ᵐ ω ∂μ, ∀ t ≤ H, (∑ j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j) ^ 2)
        = χ ^ 2) :
    ∀ᵐ ω ∂μ, ∀ t, ∑ j, (apertureLoading E a c χ H t ω j) ^ 2 = 1 := by
  filter_upwards [apertureLoading_original E a c hχ H hn, hn] with ω he hnω t
  rw [he t]
  simp only [div_pow, ← Finset.sum_div, hnω (min t H) (min_le_right _ _),
    div_self (pow_ne_zero _ hχ.ne')]

def apertureRow (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (χ : ℝ) (H T : ℝ≥0) :
    OriginalRow ℱ μ T J := progressiveRow (apertureLoading_progressive E a c χ H) 1
      (apertureLoading_bound E a c χ H) T

theorem apertureRow_energy (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) {χ : ℝ} (hχ : 0 < χ)
    (H : ℝ≥0)
    (hn : ∀ᵐ ω ∂μ, ∀ t ≤ H, (∑ j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j) ^ 2)
        = χ ^ 2) (T : ℝ≥0) :
    rowEnergyDensity (apertureRow E a c χ H T) =ᵐ[predMeasure ℱ μ T] fun _ ↦ 1 := by
  let u := apertureLoading E a c χ H
  have hu := apertureLoading_progressive E a c χ H
  have hb := apertureLoading_bound E a c χ H
  have hm := stronglyMeasurable_boundedPredVersion hu 1 hb (measurable_progressive_path hu)
  have he : ∀ᵐ p ∂predMeasure ℱ μ T, ∑ j, (boundedPredVersion 1 u p j) ^ 2 = 1 := by
    apply ae_predMeasure_of_ae_ae
    · exact measurableSet_eq_fun (Finset.measurable_sum _ fun j _ ↦
        ((measurable_pi_apply j).comp hm.measurable).pow_const 2) measurable_const
    · filter_upwards [apertureLoading_energy E a c hχ H hn] with ω hnω
      filter_upwards [ae_boundedPredVersion_eq hb (measurable_progressive_path hu) ω]
        with t ht
      rw [ht]
      exact hnω t
  filter_upwards [he, ae_all_iff.mpr fun j ↦ progressiveRow_ae hu 1 hb T j] with p hp hc
  rw [rowEnergyDensity_eq, tsum_fintype]
  exact (Finset.sum_congr rfl fun j _ ↦ congrArg (fun x : ℝ ↦ x ^ 2) (hc j)).trans hp

def apertureInnovation (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (χ : ℝ) (H : ℝ≥0) :
    ℝ≥0 → Ω → ℝ := progressiveIntegral (apertureLoading_progressive E a c χ H) 1
      (apertureLoading_bound E a c χ H) hB

theorem apertureInnovation_brownian (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) {χ : ℝ} (hχ : 0 < χ)
    (H : ℝ≥0)
    (hn : ∀ᵐ ω ∂μ, ∀ t ≤ H, (∑ j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j) ^ 2)
        = χ ^ 2) : IsBrownianReal (apertureInnovation E a c χ H) μ :=
  progressiveIntegral_isBrownian _ _ _ hB (apertureRow_energy E a c hχ H hn)

end
end MindFormal.A709HeldConcepts
