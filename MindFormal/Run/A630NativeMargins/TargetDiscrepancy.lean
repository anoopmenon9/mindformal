import MindFormal.Run.A630NativeMargins.MeanIntegral
import MindFormal.Tools.ActivityConvolution

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal Topology BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def meanTargetDiscrepancy (a : A) (i : Fin (N a)) (r : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ ω, |GivenCompleteHistory.target E.observed a s.toNNReal ω i - r s| ∂μ

def targetAllowance (a : A) (i : Fin (N a)) (r : ℝ → ℝ) (H : ℝ) : ℝ :=
  (E.observed.member a).activity.ν * ∫ s in (0 : ℝ)..H,
    Real.exp (-(E.observed.member a).activity.ν * (H-s))*meanTargetDiscrepancy E a i r s

theorem target_discrepancy_integrable (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (r : ℝ → ℝ) (hr : IntervalIntegrable r volume 0 H) :
    IntervalIntegrable (meanTargetDiscrepancy E a i r) volume 0 H := by
  let τ := volume.restrict (Ioc (0 : ℝ) H)
  let η := Measure.map Real.toNNReal τ
  have hp : MeasurePreserving Real.toNNReal τ η := ⟨by fun_prop,rfl⟩
  have hT : AEMeasurable (fun z : ℝ × Ω ↦
      GivenCompleteHistory.target E.observed a z.1.toNNReal z.2 i) (τ.prod μ) := by
    simpa only [Function.comp_def, Prod.map, id_eq] using
      (native_target_joint E a i η).comp_quasiMeasurePreserving
        (hp.prod (MeasurePreserving.id μ)).quasiMeasurePreserving
  have hi : Integrable (fun z : ℝ × Ω ↦
      GivenCompleteHistory.target E.observed a z.1.toNNReal z.2 i) (τ.prod μ) := by
    apply Integrable.of_bound hT.aestronglyMeasurable (1 - (E.observed.member a).activity.g)
    apply Filter.Eventually.of_forall
    intro z
    have hb := assembledTarget_bounds (E.observed.member a).drift
      (E.observed.input z.1.toNNReal z.2 a) (E.observed.rawMode z.1.toNNReal z.2 a)
        (E.observed.path a z.1.toNNReal z.2) i
    change 0 ≤ GivenCompleteHistory.target E.observed a z.1.toNNReal z.2 i ∧
      GivenCompleteHistory.target E.observed a z.1.toNNReal z.2 i <
        1 - (E.observed.member a).activity.g at hb
    simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2.le
  have hf := (hi.sub (hr.1.comp_fst μ)).norm.integral_prod_left
  refine ⟨?_, ?_⟩
  · change Integrable (fun s ↦ ∫ ω,
      |GivenCompleteHistory.target E.observed a s.toNNReal ω i - r s| ∂μ) τ
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using hf
  · rw [Ioc_eq_empty_of_le H.coe_nonneg]
    simp

theorem mean_target_discrepancy_bounds (a : A) (i : Fin (N a))
    (r : ℝ → ℝ) {s : ℝ} (hr : 0 ≤ r s ∧ r s ≤ 1 - (E.observed.member a).activity.g) :
    |meanTarget E a i s-r s| ≤ meanTargetDiscrepancy E a i r s ∧
      meanTargetDiscrepancy E a i r s ≤ 1 - (E.observed.member a).activity.g := by
  have hi := (native_target_integrable E a i s.toNNReal).sub (integrable_const (r s))
  have hj := norm_integral_le_integral_norm (μ := μ) (fun ω ↦
    GivenCompleteHistory.target E.observed a s.toNNReal ω i-r s)
  rw [integral_sub (native_target_integrable E a i s.toNNReal) (integrable_const (r s))]
    at hj
  simp only [integral_const, probReal_univ, one_smul, Real.norm_eq_abs] at hj
  refine ⟨hj, ?_⟩
  have hb : ∀ ω, |GivenCompleteHistory.target E.observed a s.toNNReal ω i-r s| ≤
      1 - (E.observed.member a).activity.g := by
    intro ω
    have hT := assembledTarget_bounds (E.observed.member a).drift
      (E.observed.input s.toNNReal ω a) (E.observed.rawMode s.toNNReal ω a)
        (E.observed.path a s.toNNReal ω) i
    change 0 ≤ GivenCompleteHistory.target E.observed a s.toNNReal ω i ∧
      GivenCompleteHistory.target E.observed a s.toNNReal ω i <
        1 - (E.observed.member a).activity.g at hT
    rw [abs_le]
    constructor <;> linarith
  change (∫ ω, |GivenCompleteHistory.target E.observed a s.toNNReal ω i - r s| ∂μ) ≤ _
  simpa only [Real.norm_eq_abs, integral_const, probReal_univ, one_smul, Pi.sub_apply] using
    integral_mono_ae hi.norm (integrable_const
    (1 - (E.observed.member a).activity.g)) (Filter.Eventually.of_forall hb)

theorem target_allowance_bounds (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (r : ℝ → ℝ) (hr : IntervalIntegrable r volume 0 H)
    (hR : ∀ s ∈ Icc (0 : ℝ) H, 0 ≤ r s ∧ r s ≤ 1 - (E.observed.member a).activity.g) :
    |(E.observed.member a).activity.ν * ∫ s in (0 : ℝ)..(H : ℝ),
      Real.exp (-(E.observed.member a).activity.ν*((H : ℝ)-s))*(meanTarget E a i s-r s)| ≤
        targetAllowance E a i r H ∧
      targetAllowance E a i r H ≤ (1 - (E.observed.member a).activity.g)*
        (1-Real.exp (-(E.observed.member a).activity.ν*H)) := by
  let ν := (E.observed.member a).activity.ν
  let M := 1 - (E.observed.member a).activity.g
  have hi := (target_discrepancy_integrable E a i H r hr).continuousOn_mul
    (show ContinuousOn (fun s : ℝ ↦ Real.exp (-ν*((H : ℝ)-s))) (uIcc 0 H) by fun_prop)
  have hm := ((meanTarget_integrable E a i H).sub hr).continuousOn_mul
    (show ContinuousOn (fun s : ℝ ↦ Real.exp (-ν*((H : ℝ)-s))) (uIcc 0 H) by fun_prop)
  have hc : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-ν*((H : ℝ)-s))*M) volume 0 H :=
    (by fun_prop : Continuous (fun s : ℝ ↦ Real.exp (-ν*((H : ℝ)-s))*M)).intervalIntegrable _ _
  have hker : ν*(∫ s in (0 : ℝ)..(H : ℝ), Real.exp (-ν*((H : ℝ)-s))*M) =
      M*(1-Real.exp (-ν*H)) := by
    rw [intervalIntegral.integral_mul_const]
    calc
      _ = M * (ν * ∫ s in (0 : ℝ)..(H : ℝ), Real.exp (-ν*((H : ℝ)-s))) := by ring
      _ = _ := by rw [expKernel_integral (E.observed.member a).activity.ν_pos]
  constructor
  · rw [abs_mul, abs_of_pos (E.observed.member a).activity.ν_pos]
    apply mul_le_mul_of_nonneg_left _ (E.observed.member a).activity.ν_pos.le
    calc
      _ ≤ ∫ s in (0 : ℝ)..(H : ℝ), |Real.exp (-ν*((H : ℝ)-s))*(meanTarget E a i s-r s)| :=
        intervalIntegral.abs_integral_le_integral_abs H.coe_nonneg
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on H.coe_nonneg hm.norm hi
        intro s hs
        simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left
          (mean_target_discrepancy_bounds E a i r (hR s hs)).1 (Real.exp_pos _).le
  · change ν*(∫ s in (0 : ℝ)..(H : ℝ),
      Real.exp (-ν*((H : ℝ)-s))*meanTargetDiscrepancy E a i r s) ≤ _
    rw [← hker]
    apply mul_le_mul_of_nonneg_left _ (E.observed.member a).activity.ν_pos.le
    apply intervalIntegral.integral_mono_on H.coe_nonneg hi hc
    intro s hs
    exact mul_le_mul_of_nonneg_left
      (mean_target_discrepancy_bounds E a i r (hR s hs)).2 (Real.exp_pos _).le

end
end MindFormal.A630NativeMargins
