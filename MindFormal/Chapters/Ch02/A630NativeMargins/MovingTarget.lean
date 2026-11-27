import MindFormal.Chapters.Ch02.A630NativeMargins.MeanSpecializations

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration A674GeneralNoise
open scoped NNReal Topology BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The time-density measure already lives on the declared interval. -/
theorem restrict_density_self {H : ℝ} {f : ℝ → ℝ}
    (hf : Integrable f (volume.restrict (Icc 0 H))) :
    ((volume.restrict (Icc 0 H)).withDensityᵥ f).restrict (Icc 0 H) =
      (volume.restrict (Icc 0 H)).withDensityᵥ f := by
  ext S hS
  rw [VectorMeasure.restrict_apply _ measurableSet_Icc hS,
    withDensityᵥ_apply hf (hS.inter measurableSet_Icc), withDensityᵥ_apply hf hS]
  simp only [Measure.restrict_restrict, hS,
    hS.inter measurableSet_Icc, inter_assoc, inter_self]

/-- RP3's moving-target specialization when the actual minimal regulator
vanishes almost surely on the entire finite interval. Fixed initial
information and the global original-loading bound derive centering and
moments. For a deterministic integrable reference, equality of the whole
mean activity path is equivalent to equality of the expected actual
target and reference almost everywhere in time. The normalized target
is averaged as evaluated, with no nonlinear mean substitution.
Supplied proof steps: none. -/
@[clause "02.20" 7]
theorem result_02_20_7_moving_target_L636 (floor : FloorOnly E) (a : A) (i : Fin (N a))
    (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2)
    (referenceTarget : ℝ → ℝ) (hr : IntervalIntegrable referenceTarget volume 0 H)
    (noPush : ∀ᵐ ω ∂μ, ∀ t ≤ H, nativePush E a i t ω = 0) :
    (∀ t ∈ Icc (0 : ℝ) H, meanActivity E a i t -
      expConv (E.observed.member a).activity.ν x₀ referenceTarget t = 0) ↔
      meanTarget E a i =ᵐ[volume.restrict (Icc (0 : ℝ) H)] referenceTarget := by
  have hm := (meanPush_zero_iff_no_push E floor a i H initial bound).mpr noPush
  have hmass : nativeMeanPushMeasure E floor a i H initial bound univ = 0 := by
    rw [nativeMeanPushMeasure, Measure.restrict_apply_univ]
    dsimp only [nativeMeanPushStieltjes]
    rw [pushStieltjes_cumulative H.coe_nonneg (meanPush E a i) _ _
      (meanPush_zero E floor a i) ⟨H.coe_nonneg, le_rfl⟩,
      hm H ⟨H.coe_nonneg,le_rfl⟩, ENNReal.ofReal_zero]
  have hκ : nativeMeanPushMeasure E floor a i H initial bound = 0 :=
    Measure.measure_univ_eq_zero.mp hmass
  let f := fun t ↦ (E.observed.member a).activity.ν * (meanTarget E a i t-referenceTarget t)
  have hfi : Integrable f (volume.restrict (Icc (0 : ℝ) (H : ℝ))) := by
    change IntegrableOn f (Icc (0 : ℝ) (H : ℝ)) volume
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le H.coe_nonneg).mp
      (((meanTarget_integrable E a i H).sub hr).const_mul _)
  have he : signedMeanBalance E floor a i H initial bound referenceTarget =
      (volume.restrict (Icc (0 : ℝ) (H : ℝ))).withDensityᵥ f := by
    simp only [signedMeanBalance, hκ, Measure.toSignedMeasure_zero, add_zero]
    rfl
  rw [result_02_20_7_whole_iff_L636 E floor a i H initial bound referenceTarget hr,
    he, restrict_density_self hfi]
  rw [← withDensityᵥ_zero (μ := volume.restrict (Icc (0 : ℝ) (H : ℝ))),
    hfi.withDensityᵥ_eq_iff (integrable_zero _ _ _)]
  constructor <;> intro h
  · filter_upwards [h] with t ht
    dsimp only [f, Pi.zero_apply] at ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left
      (ne_of_gt (E.observed.member a).activity.ν_pos))
  · filter_upwards [h] with t ht
    simp only [f, ht, sub_self, mul_zero, Pi.zero_apply]

end
end MindFormal.A630NativeMargins
