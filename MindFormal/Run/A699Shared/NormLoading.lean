import MindFormal.Run.GroupsWorld.PhysicalNative
import MindFormal.Run.CountableScopeRepair.CompleteProjection
import MindFormal.Tools.A699Shared.ProgressiveIntegral
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def unitNativeLoading (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (χ : ℝ)
    (t : ℝ≥0) (ω : Ω) : J → ℝ :=
  clampBox 1 (fun j ↦ (E.admitted a).nativeLoading.amp
    (E.observed.input t ω a, E.observed.rawMode t ω a, E.observed.path a t ω) c j / χ)

theorem unitNativeLoading_bound (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (χ : ℝ) (t : ℝ≥0) (ω : Ω) :
    ‖unitNativeLoading E a c χ t ω‖ ≤ (1 : ℝ≥0) :=
  mem_closedBall_zero_iff.mp (clampBox_mem 1 _)

theorem unitNativeLoading_progressive (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (χ : ℝ) :
    Progressive ℱ (unitNativeLoading E a c χ) := by
  intro H
  have hi := (E.observed.input_progressive H).measurable
  have hq := (E.observed.rawMode_progressive H).measurable
  have hs := ((E.observed.adapted a).isStronglyProgressive_of_continuous
    (E.observed.continuous a)).isProgressive H
  have hf : Continuous (fun z : MindArguments (Fin (N a)) (n a) (V a) (Λ a) ↦
      clampBox 1 (fun j ↦ (E.admitted a).nativeLoading.amp z c j / χ)) :=
    (clampBox_lipschitz 1).continuous.comp (continuous_pi fun j ↦
      ((hilbertLoading_coordinate_continuous c j).comp
        (E.admitted a).nativeLoading.regular.continuous).div_const χ)
  let : MeasurableSpace Ω := ℱ H
  exact (hf.measurable.comp (((measurable_pi_apply a).comp hi).prodMk
    (((measurable_pi_apply a).comp hq).prodMk hs))).stronglyMeasurable

/-- The bounded normalized coefficient equals the literal native loading
on the original physical paths. Clipping is only an off-path measurable
extension; no native coordinate, input or writer is clipped. -/
theorem unitNativeLoading_original (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ∀ᵐ ω ∂μ, ∀ t, (∑ j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j) ^ 2)
        = χ ^ 2) :
    ∀ᵐ ω ∂μ, ∀ t, unitNativeLoading E a c χ t ω =
      fun j ↦ (E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j / χ := by
  filter_upwards [E.observed.physical, hn] with ω hp hnω t
  have he (j : J) := (E.admitted a).nativeLoading_eq
    (E.observed.input t ω a) (E.observed.rawMode t ω a) (E.observed.path a t ω)
    (E.observed.input_nonnegative t ω a) (E.observed.rawMode_binary t ω a) (hp a t) c j
  unfold unitNativeLoading
  simp_rw [he]
  apply clampBox_of_mem
  apply mem_closedBall_zero_iff.mpr
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  have hs : ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j) ^ 2
      ≤ χ ^ 2 := by
    rw [← hnω t]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c k))
        (Finset.mem_univ j)
  have ha := (sq_le_sq₀ (abs_nonneg _) hχ.le).mp (by simpa only [sq_abs] using hs)
  simpa only [Real.norm_eq_abs, abs_div, abs_of_pos hχ] using (div_le_one hχ).mpr ha

theorem unitNativeLoading_energy (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ∀ᵐ ω ∂μ, ∀ t, (∑ j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j) ^ 2)
        = χ ^ 2) :
    ∀ᵐ ω ∂μ, ∀ t, ∑ j, (unitNativeLoading E a c χ t ω j) ^ 2 = 1 := by
  filter_upwards [unitNativeLoading_original E a c hχ hn, hn] with ω he hnω t
  rw [he t]
  simp only [div_pow, ← Finset.sum_div, hnω t, div_self (pow_ne_zero _ hχ.ne')]

def unitNativeRow (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (χ : ℝ) (T : ℝ≥0) :
    OriginalRow ℱ μ T J :=
  progressiveRow (unitNativeLoading_progressive E a c χ) 1
    (unitNativeLoading_bound E a c χ) T

theorem unitNativeRow_energy (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ∀ᵐ ω ∂μ, ∀ t, (∑ j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j) ^ 2)
        = χ ^ 2) (T : ℝ≥0) :
    rowEnergyDensity (unitNativeRow E a c χ T) =ᵐ[predMeasure ℱ μ T] fun _ ↦ 1 := by
  let u := unitNativeLoading E a c χ
  have hu := unitNativeLoading_progressive E a c χ
  have hb := unitNativeLoading_bound E a c χ
  have hm := stronglyMeasurable_boundedPredVersion hu 1 hb (measurable_progressive_path hu)
  have he : ∀ᵐ p ∂predMeasure ℱ μ T, ∑ j, (boundedPredVersion 1 u p j) ^ 2 = 1 := by
    apply ae_predMeasure_of_ae_ae
    · exact measurableSet_eq_fun (Finset.measurable_sum _ fun j _ ↦
        ((measurable_pi_apply j).comp hm.measurable).pow_const 2) measurable_const
    · filter_upwards [unitNativeLoading_energy E a c hχ hn] with ω hnω
      filter_upwards [ae_boundedPredVersion_eq hb (measurable_progressive_path hu) ω]
        with t ht
      rw [ht]
      exact hnω t
  filter_upwards [he, ae_all_iff.mpr fun j ↦ progressiveRow_ae hu 1 hb T j] with p hp hc
  rw [rowEnergyDensity_eq, tsum_fintype]
  exact (Finset.sum_congr rfl fun j _ ↦ congrArg (fun x : ℝ ↦ x ^ 2) (hc j)).trans hp

end
end MindFormal.A699Shared
