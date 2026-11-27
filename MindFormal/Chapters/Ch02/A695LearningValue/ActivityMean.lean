import MindFormal.Run.A695LearningValue.ActivityEnergy
import MindFormal.Chapters.Ch02.A630NativeMargins.TransformedPush
import MindTag

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedFintypeInType false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableScopeRepair CountableContinuationRepair A674GeneralNoise
open A630NativeMargins A617Judgment ReflectedOU
open scoped NNReal ENNReal BigOperators Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def activityTargetIntegral (a : A) (i : Fin (N a)) (H : ℝ≥0) (ω : Ω) : ℝ :=
  (E.observed.member a).activity.ν * ∫ s in (0 : ℝ)..(H : ℝ),
    Real.exp (-(E.observed.member a).activity.ν * ((H : ℝ) - s)) *
      GivenCompleteHistory.target E.observed a s.toNNReal ω i

set_option maxHeartbeats 1000000 in
-- The native sharp-path identifications have dependent state and coordinate types.
/-- Equation (6), with both learning writers, values, traces and native
events still in the target. The two extra terms use the original
innovation and the physical zero-floor push, respectively. -/
theorem native_activity_integrating_factor (floor : FloorOnly E) (a : A)
    (i : Fin (N a)) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ,
      nativeActivity E a i H ω =
        Real.exp (-(E.observed.member a).activity.ν * H) * nativeActivity E a i 0 ω +
        activityTargetIntegral E a i H ω +
        dampedInnovation (E.observed.member a).activity.ν H (activityInnovation E a i) ω +
        dampedInnovation (E.observed.member a).activity.ν H (nativePush E a i) ω ∧
      0 ≤ activityTargetIntegral E a i H ω ∧
      activityTargetIntegral E a i H ω ≤
        (1 - (E.observed.member a).activity.g) *
          (1 - Real.exp (-(E.observed.member a).activity.ν * H)) ∧
      0 ≤ dampedInnovation (E.observed.member a).activity.ν H (nativePush E a i) ω := by
  filter_upwards [A678NativeEncounter.sharp_path E a floor] with ω
    ⟨P,hd,hx,hu,hq,hw⟩
  let ν := (E.observed.member a).activity.ν
  let cap := 1 - (E.observed.member a).activity.g
  have hν : P.data.activity.ν = ν := congrArg (fun d ↦ d.activity.ν) hd
  have hg : P.data.activity.g = (E.observed.member a).activity.g :=
    congrArg (fun d ↦ d.activity.g) hd
  have ht : P.target i = fun s ↦ GivenCompleteHistory.target E.observed a s.toNNReal ω i := by
    funext s
    unfold SharpPath.target
    rw [hd, hx, hu, hq]
    rfl
  have hstart : mindActivity (P.state 0) i = nativeActivity E a i 0 ω := by
    rw [hx]
    simp only [Real.toNNReal_zero]
    rfl
  have hend : mindActivity (P.state H) i = nativeActivity E a i H ω := by
    rw [hx]
    simp only [Real.toNNReal_coe]
    rfl
  have he := native_activity_formula P i H ⟨H,H.coe_nonneg,le_rfl⟩
  have hl := lift_discounted P i H (fun t ↦ activityInnovation E a i t ω)
    (fun t ↦ hw t (.inr (.inl i))) ⟨H,H.coe_nonneg,le_rfl⟩
  have hl' : Real.exp (-P.data.activity.ν * H) *
      lift H.coe_nonneg P.data.activity.ν (activityDriver P i H) ⟨H,H.coe_nonneg,le_rfl⟩ =
      dampedInnovation P.data.activity.ν H (activityInnovation E a i) ω := by
    simpa only [discountedPrimitive, dampedInnovation, expWeight, Subtype.coe_mk,
      Real.toNNReal_coe, sub_self, mul_zero, Real.exp_zero, one_mul] using hl
  have hk := sharp_discounted_push P i H
  have hpush := sharp_push_identification E a ω P hd hx hu hq hw i
  have hk' : rpDecayingVariation P.data.activity.ν (fun t ↦ P.realPush t i) H =
      dampedInnovation ν H (nativePush E a i) ω := by
    rw [hν]
    unfold rpDecayingVariation dampedInnovation
    dsimp only
    rw [hpush H H.coe_nonneg, Real.toNNReal_coe]
    congr 2
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le H.coe_nonneg] at hs
    dsimp only
    rw [hpush s hs.1]
  change mindActivity (P.state H) i = Real.exp (-P.data.activity.ν * H) *
    ((Real.exp (P.data.activity.ν * H) *
      expConv P.data.activity.ν (mindActivity (P.state 0) i) (P.target i) H +
        lift H.coe_nonneg P.data.activity.ν (activityDriver P i H)
          ⟨H,H.coe_nonneg,le_rfl⟩) + _) at he
  have hcancel : Real.exp (-P.data.activity.ν * H) * Real.exp (P.data.activity.ν * H) = 1 := by
    rw [← Real.exp_add, show -P.data.activity.ν * H + P.data.activity.ν * H = 0 by ring,
      Real.exp_zero]
  rw [mul_add, mul_add, ← mul_assoc, hcancel, one_mul] at he
  rw [hl', ← hk, hk', hν, ht, hstart, hend, expConv_eq] at he
  have htarget : IntervalIntegrable (P.target i) volume 0 H :=
    P.target_integrable i H.coe_nonneg
  have hti : IntervalIntegrable (fun s ↦ Real.exp (-ν * ((H : ℝ) - s)) * P.target i s)
      volume 0 H := htarget.continuousOn_mul (by fun_prop)
  have ht0 : 0 ≤ ν * ∫ s in (0 : ℝ)..(H : ℝ),
      Real.exp (-ν * ((H : ℝ) - s)) * P.target i s := by
    apply mul_nonneg (E.observed.member a).activity.ν_pos.le
    apply intervalIntegral.integral_nonneg H.coe_nonneg
    intro s _
    exact mul_nonneg (Real.exp_pos _).le (P.target_bounds i s).1
  have htc : ν * (∫ s in (0 : ℝ)..(H : ℝ),
      Real.exp (-ν * ((H : ℝ) - s)) * P.target i s) ≤
        cap * (1 - Real.exp (-ν * H)) := by
    have hb := intervalIntegral.integral_mono_on H.coe_nonneg hti
      (show IntervalIntegrable (fun s : ℝ ↦ Real.exp (-ν * ((H : ℝ) - s)) * cap)
        volume 0 H from (by fun_prop : Continuous _).intervalIntegrable _ _)
      (fun s _ ↦ mul_le_mul_of_nonneg_left
        (show P.target i s ≤ cap by simpa only [hg,cap] using (P.target_bounds i s).2.le)
        (Real.exp_pos _).le)
    have hb' := mul_le_mul_of_nonneg_left hb (E.observed.member a).activity.ν_pos.le
    rw [intervalIntegral.integral_mul_const] at hb'
    have hkern := expKernel_integral (E.observed.member a).activity.ν_pos (H : ℝ)
    dsimp only [ν] at hb' ⊢
    rw [← mul_assoc, hkern] at hb'
    nlinarith only [hb']
  have hk0 := (rp_push_contribution P.data.activity.ν_pos H.coe_nonneg
    (fun t ↦ P.realPush t i)
    ((P.reflection_field i).2.1.mono fun _ h ↦ h.1)
    (P.reflection_field i).1
    ((P.reflection_field i).2.2.1.mono fun _ h ↦ h.1)).2.1
  rw [hk'] at hk0
  rw [ht] at ht0 htc
  exact ⟨he,ht0,htc,hk0⟩

variable [Fintype J]

/-- The printed finite-mean hypotheses suffice even for a random
starting activity. Target integrability is derived from its bound and
the integrating-factor identity; no fixed start or moment of a learned
bank is added. -/
theorem native_activity_mean (floor : FloorOnly E) (a : A) (i : Fin (N a))
    (H : ℝ≥0) (initial : Integrable (nativeActivity E a i 0) μ)
    (push : Integrable (dampedInnovation (E.observed.member a).activity.ν H
      (nativePush E a i)) μ) :
    Integrable (nativeActivity E a i H) μ ∧
      (∫ ω, nativeActivity E a i H ω ∂μ) ≤
        Real.exp (-(E.observed.member a).activity.ν * H) *
          (∫ ω, nativeActivity E a i 0 ω ∂μ) +
        (1 - (E.observed.member a).activity.g) *
          (1 - Real.exp (-(E.observed.member a).activity.ν * H)) +
        ∫ ω, dampedInnovation (E.observed.member a).activity.ν H (nativePush E a i) ω ∂μ := by
  have he := native_activity_integrating_factor E floor a i H
  have hz := native_activity_convolution_centered E a i H
  let e := Real.exp (-(E.observed.member a).activity.ν * H)
  let cap := (1 - (E.observed.member a).activity.g) * (1 - e)
  have hm : AEStronglyMeasurable (activityTargetIntegral E a i H) μ := by
    have hxmeas : AEStronglyMeasurable (nativeActivity E a i H) μ :=
      ((GivenCompleteHistory.activity_adapted E.observed a i H).mono
        (ℱ.le H)).aestronglyMeasurable
    apply (((hxmeas.sub (initial.const_mul e).aestronglyMeasurable).sub
      hz.1.aestronglyMeasurable).sub push.aestronglyMeasurable).congr
    filter_upwards [he] with ω hω
    change nativeActivity E a i H ω - e * nativeActivity E a i 0 ω - _ - _ = _
    linarith [hω.1]
  have hi : Integrable (activityTargetIntegral E a i H) μ := by
    apply Integrable.of_bound hm cap
    filter_upwards [he] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω.2.1]
    exact hω.2.2.1
  have hall := (((initial.const_mul e).add hi).add hz.1).add push
  have hx : Integrable (nativeActivity E a i H) μ :=
    hall.congr (he.mono fun _ h ↦ h.1.symm)
  refine ⟨hx, ?_⟩
  have hint := integral_congr_ae (he.mono fun _ h ↦ h.1)
  rw [integral_add (f := fun ω ↦ e * nativeActivity E a i 0 ω +
        activityTargetIntegral E a i H ω +
        dampedInnovation (E.observed.member a).activity.ν H (activityInnovation E a i) ω)
      (((initial.const_mul e).add hi).add hz.1) push,
    integral_add (f := fun ω ↦ e * nativeActivity E a i 0 ω + activityTargetIntegral E a i H ω)
      ((initial.const_mul e).add hi) hz.1,
    integral_add (initial.const_mul e) hi, integral_const_mul, hz.2] at hint
  have hb := integral_mono_ae hi (integrable_const cap)
    (he.mono fun _ h ↦ h.2.2.1)
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hb
  dsimp only [cap,e] at *
  linarith

/-- 02.12(1),(2),(6): the supplied complete native run, its original
finite Brownian rows, and only the printed first-moment hypotheses.
The exact energy derives true centering. The floor expectation remains
in both signed and coarser absolute-noise bounds. Supplied steps: none. -/
@[clause "02.12" 5]
theorem result_02_12_5_L698 (floor : FloorOnly E) (a : A) (i : Fin (N a))
    (H : ℝ≥0) (initial : Integrable (nativeActivity E a i 0) μ)
    (push : Integrable (dampedInnovation (E.observed.member a).activity.ν H
      (nativePush E a i)) μ) :
    (∀ᵐ ω ∂μ, nativeActivity E a i H ω =
      Real.exp (-(E.observed.member a).activity.ν * H) * nativeActivity E a i 0 ω +
      activityTargetIntegral E a i H ω +
      dampedInnovation (E.observed.member a).activity.ν H (activityInnovation E a i) ω +
      dampedInnovation (E.observed.member a).activity.ν H (nativePush E a i) ω) ∧
    ∃ G : ℝ, 0 ≤ G ∧
      (∀ᵐ ω ∂μ, ∀ t j, ∑ k, activityLoading E a j (t,ω) k ^ 2 ≤ G ^ 2) ∧
      MemLp (dampedInnovation (E.observed.member a).activity.ν H
        (activityInnovation E a i)) 2 μ ∧
      (∫ ω, dampedInnovation (E.observed.member a).activity.ν H
        (activityInnovation E a i) ω ^ 2 ∂μ) ≤
        G ^ 2 * ((1 - Real.exp (-2 * (E.observed.member a).activity.ν * H)) /
          (2 * (E.observed.member a).activity.ν)) ∧
      (∫ ω, dampedInnovation (E.observed.member a).activity.ν H
        (activityInnovation E a i) ω ∂μ) = 0 ∧
      (∫ ω, |dampedInnovation (E.observed.member a).activity.ν H
        (activityInnovation E a i) ω| ∂μ) ≤ chi (E.observed.member a).activity.ν G H ∧
      Integrable (nativeActivity E a i H) μ ∧
      (∫ ω, nativeActivity E a i H ω ∂μ) ≤
        Real.exp (-(E.observed.member a).activity.ν * H) *
          (∫ ω, nativeActivity E a i 0 ω ∂μ) +
        (1 - (E.observed.member a).activity.g) *
          (1 - Real.exp (-(E.observed.member a).activity.ν * H)) +
        (∫ ω, dampedInnovation (E.observed.member a).activity.ν H (nativePush E a i) ω ∂μ) ∧
      (∫ ω, nativeActivity E a i H ω ∂μ) ≤
        Real.exp (-(E.observed.member a).activity.ν * H) *
          (∫ ω, nativeActivity E a i 0 ω ∂μ) +
        (1 - (E.observed.member a).activity.g) *
          (1 - Real.exp (-(E.observed.member a).activity.ν * H)) +
        (∫ ω, dampedInnovation (E.observed.member a).activity.ν H (nativePush E a i) ω ∂μ) +
        chi (E.observed.member a).activity.ν G H := by
  obtain ⟨G,hG,hb⟩ := native_activity_loading_bound E a
  have bound := hb.mono fun _ h t (_ : t ∈ Ioc 0 H) ↦ h t i
  have hm := damped_innovation_energy_ae (activityWindow E a i H)
    (activityWindow_covers E a i H) (E.observed.member a).activity.ν_pos bound
  have hc := native_activity_convolution_centered E a i H
  have ha := damped_innovation_abs_mean (activityWindow E a i H)
    (activityWindow_covers E a i H) (E.observed.member a).activity.ν_pos hG bound
  have hx := native_activity_mean E floor a i H initial push
  refine ⟨(native_activity_integrating_factor E floor a i H).mono fun _ h ↦ h.1,
    G,hG,hb,hm.1,hm.2,hc.2,ha,hx.1,hx.2,?_⟩
  exact hx.2.trans (le_add_of_nonneg_right (mul_nonneg hG (Real.sqrt_nonneg _)))

end
end MindFormal.A695LearningValue
