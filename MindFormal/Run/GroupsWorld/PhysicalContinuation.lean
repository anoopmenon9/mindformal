import MindFormal.Run.GroupsWorld.PhysicalNative
import MindFormal.Run.GroupsWorld.StartProperties
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! The admitted physical instance supplies the full countable-row fixed-history
construction. Physical invariance removes the auxiliary primitive extensions
along the constructed path. Raw progressive receipts keep their point values. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {V Λ J : Type*}
  [Fintype V] [Fintype Λ] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

omit mΩ [Countable J] in
theorem binary_mode_norm {C : Type*} [Fintype C] {q : C → ℝ}
    (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) : ‖q‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  rcases hq i with hi | hi
  · simp only [hi, norm_zero, zero_le_one]
  · simp only [mem_singleton_iff] at hi
    simp only [hi, norm_one, le_refl]

theorem exists_physical_native_continuation [ℱ.IsRightContinuous]
    {I : EquationInstance N n V Λ J} (hI : HSInstanceAdmission I)
    (hB : BrownianFiltration μ ℱ B)
    (u q : ℝ≥0 → Ω → Fin N → ℝ) (hu : Progressive ℱ u) (hq : Progressive ℱ q)
    (hlocal : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hqb : ∀ t ω i, q t ω i ∈ ({0, 1} : Set ℝ))
    {H : ℝ≥0} {s₀ : Ω → MindState (Fin N) n V Λ}
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hs₀ : StronglyMeasurable[ℱ 0] s₀)
    (hstart : ∀ᵐ ω ∂μ, PhysicalMindState (s₀ ω)) :
    ∃ r : NativeStartRealization (extendMindData I.drift) hI.nativeLoading hB H s₀ u q,
      (∀ᵐ ω ∂μ, ∀ t, PhysicalMindState (r.path t ω)) ∧
      (∀ᵐ ω ∂μ, r.path 0 ω = s₀ ω) := by
  obtain ⟨r⟩ := exists_native_start_realization (extendMindData I.drift)
    (extendMindData_regular I.drift hI.physical_regular) hI.nativeLoading hB u q hu hq
    hlocal (fun t ω ↦ binary_mode_norm (hqb t ω)) hnull hs₀
  refine ⟨r, r.physical hu hlocal (fun l ↦ (hI.rate_positive l).le) hstart,
    r.initial hu hlocal ?_⟩
  exact hstart.mono fun _ h ↦ h.1

omit [Countable J] [IsProbabilityMeasure μ] in
theorem physical_coefficients_at_path {I : EquationInstance N n V Λ J}
    (hI : HSInstanceAdmission I)
    {u q : ℝ≥0 → Ω → Fin N → ℝ} (hu : Progressive ℱ u) (hq : Progressive ℱ q)
    (hun : ∀ t ω, 0 ≤ u t ω) (hqb : ∀ t ω i, q t ω i ∈ ({0, 1} : Set ℝ))
    {H : ℝ≥0} {X : ℝ≥0 → Ω → MindState (Fin N) n V Λ}
    (hX : ∀ᵐ ω ∂μ, ∀ t, PhysicalMindState (X t ω))
    (k : ℕ) (c : HSLocalCoeff ℱ (CoordinateIndex (Fin N) n V Λ) J)
    (hβ : ∀ z s, c.drift z s = assembledDrift (extendMindData I.drift)
      (boundedPredVersion k (fun t ω ↦ clampBox k (u t ω)) z) (boundedPredVersion 1 q z) s)
    (ha : ∀ z s, c.amp z s = hI.nativeLoading.amp
      (boundedPredVersion k (fun t ω ↦ clampBox k (u t ω)) z, boundedPredVersion 1 q z, s)) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasure,
      t ∈ Ioc 0 H → (t : WithTop ℝ≥0) ≤ occupationStop u k ω →
      c.drift (t, ω) (X t ω) = assembledDrift I.drift (u t ω) (q t ω) (X t ω) ∧
      c.amp (t, ω) (X t ω) = hI.rows (X t ω, u t ω, q t ω) := by
  have hcap : ∀ t ω, ‖clampBox (k : ℝ≥0) (u t ω)‖ ≤ (k : ℝ≥0) :=
    fun _ _ ↦ mem_closedBall_zero_iff.mp (clampBox_mem _ _)
  have hum := measurable_progressive_path hu
  have hqm := measurable_progressive_path hq
  filter_upwards [hX] with ω hx
  filter_upwards [ae_boundedPredVersion_eq hcap
      (fun ω ↦ (clampBox_lipschitz k).continuous.measurable.comp (hum ω)) ω,
    ae_boundedPredVersion_eq (U := 1) (fun t ω ↦ binary_mode_norm (hqb t ω)) hqm ω,
    ae_clamp_eq_on_occupationStop hu (U := (k : ℝ≥0)) le_rfl H ω]
    with t hut hqt hraw ht hstop
  have hu' := hut.trans (hraw ht hstop)
  rw [hβ, ha, hu', hqt]
  refine ⟨extendMindData_drift_eq I.drift _ _ _ (hun t ω) (hqb t ω) (hx t).2, ?_⟩
  exact extendedPhysicalLoading_eq hI.rows _ _ _ (hun t ω) (hqb t ω) (hx t)

end
end MindFormal.GroupsWorld
