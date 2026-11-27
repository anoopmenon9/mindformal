/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionBounds.ReflectedBudgets
import MindFormal.Equations.CompanionBounds.Pool
import MindFormal.Tools.CompanionBounds.ConvolutionBudget
import MindFormal.Run.A630NativeMargins.TargetMeasurable

/-! Full-pool native activity budgets. The general first-moment statement
keeps the actual expected weighted push and states its moment-validity
conditions. The constant-loading statement computes an allowance, including
zero rows, without coordinate or target independence. -/

namespace MindFormal.CompanionBounds
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A641Awareness
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit [Fintype J] in
theorem native_target_budget (a : A) (s : ℝ) (ω : Ω) :
    (∑ i, targetPath E a i ω s) ≤ 1 - (E.observed.member a).activity.g := by
  apply total_target_le _ _ _ (E.observed.member a).activity.σ_pos
    (E.observed.member a).activity.g_pos (E.observed.member a).activity.g_lt_one.le
  intro i
  exact (E.observed.member a).transform.nonneg _

omit [Fintype J] in
/-- The pool target budget is spent once before expectations are taken. -/
theorem native_total_convolution_le [Finite J] (a : A) (H : ℝ≥0)
    (hlo : ∀ i, (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : ∀ i, (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, (∑ i, activityPath E a i ω H) ≤
      Real.exp (-(E.observed.member a).activity.ν * H) * (∑ i, activityPath E a i ω 0) +
      (1 - (E.observed.member a).activity.g) *
        (1 - Real.exp (-(E.observed.member a).activity.ν * H)) +
      (∑ i, discountedVariation (E.observed.member a).activity.ν (innovationPath E a i ω) H) +
      ∑ i, discountedVariation (E.observed.member a).activity.ν (pushPath E a i ω) H := by
  filter_upwards [ae_all_iff.mpr fun i ↦ native_convolution E a i H (hlo i) (hup i)]
    with ω h
  have hs := sum_expConv_le (E.observed.member a).activity.ν_pos H.coe_nonneg
    (fun i ↦ activityPath E a i ω 0) (fun i ↦ targetPath E a i ω)
    (fun i ↦ (h i).1) (fun s _ ↦ native_target_budget E a s ω)
  calc
    _ = (∑ i, expConv (E.observed.member a).activity.ν (activityPath E a i ω 0)
        (targetPath E a i ω) H) +
        (∑ i, discountedVariation (E.observed.member a).activity.ν (innovationPath E a i ω) H) +
        ∑ i, discountedVariation (E.observed.member a).activity.ν (pushPath E a i ω) H := by
      simp_rw [(h _).2.1]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ _ := by linarith

omit [Fintype J] in
/-- Moment-valid or stopped version of the native activity bound. The
centering condition is on the literal original stochastic convolution;
the expected physical floor contribution is retained in the conclusion. -/
theorem native_expected_budget [Finite J] (a : A) (H : ℝ≥0)
    (hlo : ∀ i, (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : ∀ i, (E.normal.range a).upper (.inr (.inl i)) = none)
    (hstart : Integrable (fun ω ↦ ∑ i, activityPath E a i ω 0) μ)
    (hend : Integrable (fun ω ↦ ∑ i, activityPath E a i ω H) μ)
    (hnoise : ∀ i, Integrable (fun ω ↦ discountedVariation
      (E.observed.member a).activity.ν (innovationPath E a i ω) H) μ ∧
      (∫ ω, discountedVariation (E.observed.member a).activity.ν
        (innovationPath E a i ω) H ∂μ) = 0)
    (hpush : Integrable (fun ω ↦ ∑ i, discountedVariation
      (E.observed.member a).activity.ν (pushPath E a i ω) H) μ) :
    (∫ ω, ∑ i, activityPath E a i ω H ∂μ) ≤
      Real.exp (-(E.observed.member a).activity.ν * H) *
        (∫ ω, ∑ i, activityPath E a i ω 0 ∂μ) +
      (1 - (E.observed.member a).activity.g) *
        (1 - Real.exp (-(E.observed.member a).activity.ν * H)) +
      ∫ ω, ∑ i, discountedVariation (E.observed.member a).activity.ν (pushPath E a i ω) H ∂μ := by
  have hN := integrable_finsetSum Finset.univ (fun i _ ↦ (hnoise i).1)
  have hz : (∫ ω, ∑ i, discountedVariation (E.observed.member a).activity.ν
      (innovationPath E a i ω) H ∂μ) = 0 := by
    rw [integral_finsetSum _ (fun i _ ↦ (hnoise i).1)]
    simp only [(hnoise _).2, Finset.sum_const_zero]
  have hbase := (hstart.const_mul (Real.exp (-(E.observed.member a).activity.ν * H))).add
    (integrable_const ((1 - (E.observed.member a).activity.g) *
      (1 - Real.exp (-(E.observed.member a).activity.ν * H))))
  have h := integral_mono_ae hend ((hbase.add hN).add hpush)
    (native_total_convolution_le E a H hlo hup)
  change (∫ ω, ∑ i, activityPath E a i ω H ∂μ) ≤
    ∫ ω, (Real.exp (-(E.observed.member a).activity.ν * H) *
      (∑ i, activityPath E a i ω 0) +
      (1 - (E.observed.member a).activity.g) *
        (1 - Real.exp (-(E.observed.member a).activity.ν * H)) +
      (∑ i, discountedVariation (E.observed.member a).activity.ν
        (innovationPath E a i ω) H)) +
      (∑ i, discountedVariation (E.observed.member a).activity.ν
        (pushPath E a i ω) H) ∂μ at h
  have hsplit₁ := integral_add (hbase.add hN) hpush
  have hsplit₂ := integral_add hbase hN
  have hsplit₃ := integral_add (hstart.const_mul
    (Real.exp (-(E.observed.member a).activity.ν * H)))
    (integrable_const ((1 - (E.observed.member a).activity.g) *
      (1 - Real.exp (-(E.observed.member a).activity.ν * H))))
  simp only [Pi.add_apply] at hsplit₁ hsplit₂ hsplit₃
  rw [hsplit₁, hsplit₂, hsplit₃, integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul, hz, add_zero] at h
  exact h

/-- Same-driver reflected OU allowance, with deterministic zero for a zero
loading row. It remains tied to the original Brownian source family. -/
def coordinateAllowance (a : A) (L : J → ℝ) (H : ℝ≥0) (ω : Ω) : ℝ :=
  if hL : 0 < loadNormSq L then ConstantOU.allowance hB L hL
    ⟨(E.observed.member a).activity.ν, (E.observed.member a).activity.ν_pos.le⟩ H ω else 0

theorem coordinateAllowance_mean (a : A) (L : J → ℝ) (H : ℝ≥0) :
    Integrable (coordinateAllowance E a L H) μ ∧
      (∫ ω, coordinateAllowance E a L H ω ∂μ) = Real.sqrt (loadNormSq L) *
        Real.sqrt ((1 - Real.exp (-2 * (E.observed.member a).activity.ν * H)) /
          (Real.pi * (E.observed.member a).activity.ν)) := by
  have h0 : 0 ≤ loadNormSq L := Finset.sum_nonneg (fun j _ ↦ sq_nonneg (L j))
  by_cases hL : 0 < loadNormSq L
  · have he : coordinateAllowance E a L H = ConstantOU.allowance hB L hL
        ⟨(E.observed.member a).activity.ν, (E.observed.member a).activity.ν_pos.le⟩ H := by
      funext ω
      exact dite_eq_left hL
    rw [he]
    obtain ⟨hi, hm⟩ := ConstantOU.mean hB L hL
      ⟨(E.observed.member a).activity.ν, (E.observed.member a).activity.ν_pos.le⟩
      (E.observed.member a).activity.ν_pos H
    exact ⟨hi, hm.trans (ConstantOU.reflection_mean_formula
      (E.observed.member a).activity.ν_pos H.coe_nonneg _)⟩
  · have hz : loadNormSq L = 0 := le_antisymm (le_of_not_gt hL) h0
    have he : coordinateAllowance E a L H = fun _ ↦ 0 := by
      funext ω
      exact dite_eq_right hL
    rw [he, hz, Real.sqrt_zero, zero_mul]
    exact ⟨integrable_const 0, by simp⟩

/-- A single coordinate bound permits zero rows and arbitrary dependence
of the full target on its original sources. -/
theorem native_constant_coordinate (a : A) (i : Fin (N a)) (H : ℝ≥0) (L : J → ℝ)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none)
    (hloading : ∀ t ω j, (E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j = L j) :
    ∀ᵐ ω ∂μ, IntervalIntegrable (targetPath E a i ω) volume 0 H ∧
      activityPath E a i ω H ≤
        expConv (E.observed.member a).activity.ν (activityPath E a i ω 0)
          (targetPath E a i ω) H + coordinateAllowance E a L H ω := by
  have hn := native_activity E a H i hlo hup
  have hc := activity_constant_innovation E a H i (fun _ ↦ L) hloading
  by_cases hL : 0 < loadNormSq L
  · filter_upwards [hn, hc, ConstantOU.driver_original hB L hL H] with ω hn hc hb
    obtain ⟨x, w, f, hx, hw, hf, hd, _⟩ := hn
    have he (s : HorizonTime H) : f s = (E.observed.member a).activity.ν *
        (targetPath E a i ω s - x s) := by
      have ht : (s : ℝ).toNNReal = (⟨s, s.property.1⟩ : ℝ≥0) := by
        ext
        exact Real.coe_toNNReal _ s.property.1
      simpa only [targetPath, ht] using hf s
    have hT := scalar_target_integrable H.coe_nonneg x w _ f hd
      (E.observed.member a).activity.ν_pos.ne' he
    have hh := scalar_reflection_allowance H.coe_nonneg
      ⟨(E.observed.member a).activity.ν, (E.observed.member a).activity.ν_pos.le⟩
      (E.observed.member a).activity.ν_pos x w _ f hd he hT
      (fun s _ ↦ le_max_right _ _) ⟨H, H.coe_nonneg, le_rfl⟩
    have hw' : w = ReflectedOU.loadedPath (Real.sqrt (loadNormSq L))
        (ConstantOU.continuous_version hB L hL) H ω := by
      ext s
      exact (hw s).trans ((hc ⟨s, s.property.1⟩ s.property.2).trans (hb s).symm)
    rw [hw', hx, hx] at hh
    exact ⟨hT, by
      convert hh using 1 <;>
        simp [activityPath, coordinateAllowance, hL, ConstantOU.allowance, ReflectedOU.endpoint]
      all_goals congr 1⟩
  · have h0 : loadNormSq L = 0 := le_antisymm (le_of_not_gt hL)
      (Finset.sum_nonneg (fun j _ ↦ sq_nonneg (L j)))
    have hLj (j : J) : L j = 0 := eq_zero_of_loadNormSq_eq_zero h0 j
    filter_upwards [hn, hc] with ω hn hc
    obtain ⟨x, w, f, hx, hw, hf, hd, _⟩ := hn
    have hw0 : w = 0 := by
      ext s
      simpa only [hLj, zero_mul, Finset.sum_const_zero, ContinuousMap.zero_apply] using
        (hw s).trans (hc ⟨s, s.property.1⟩ s.property.2)
    have he (s : HorizonTime H) : f s = (E.observed.member a).activity.ν *
        (targetPath E a i ω s - x s) := by
      have ht : (s : ℝ).toNNReal = (⟨s, s.property.1⟩ : ℝ≥0) := by
        ext
        exact Real.coe_toNNReal _ s.property.1
      simpa only [targetPath, ht] using hf s
    have hT := scalar_target_integrable H.coe_nonneg x w _ f hd
      (E.observed.member a).activity.ν_pos.ne' he
    obtain ⟨m, hm, hmD⟩ := reference_dynamics H.coe_nonneg
      (E.observed.member a).activity.ν_pos (hd.nonnegative _) _ hT
      (fun s _ ↦ le_max_right _ _)
    have hm0 : m ⟨0, le_rfl, H.coe_nonneg⟩ = x ⟨0, le_rfl, H.coe_nonneg⟩ := by
      rw [hm, expConv_zero]
    have hu := ordered_scalar_enclosure H.coe_nonneg
      (E.observed.member a).activity.ν_pos.le x m m w f _ _ _ _ _ hd hmD hmD he
      (fun s ↦ by rw [hm]) (fun s ↦ by rw [hm]) ⟨hm0.le, hm0.symm.le⟩
      (b := 0) le_rfl ⟨H, H.coe_nonneg, le_rfl⟩
      (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) (by intro s _; simp [hw0])
    rw [hm, hx, hx] at hu
    refine ⟨hT, ?_⟩
    convert hu.2 using 1 <;>
      simp [activityPath, coordinateAllowance, hL]
    all_goals congr 1

/-- Explicit first-moment pool bound for the constant-loading subclass.
All targets remain endogenous and the same original sources may load every
coordinate. The moment hypotheses are the stated moment-valid regime. -/
theorem native_constant_expected_budget (a : A) (H : ℝ≥0)
    (L : Fin (N a) → J → ℝ)
    (hlo : ∀ i, (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : ∀ i, (E.normal.range a).upper (.inr (.inl i)) = none)
    (hloading : ∀ i t ω j, (E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j = L i j)
    (hstart : Integrable (fun ω ↦ ∑ i, activityPath E a i ω 0) μ)
    (hend : Integrable (fun ω ↦ ∑ i, activityPath E a i ω H) μ) :
    (∫ ω, ∑ i, activityPath E a i ω H ∂μ) ≤
      Real.exp (-(E.observed.member a).activity.ν * H) *
        (∫ ω, ∑ i, activityPath E a i ω 0 ∂μ) +
      (1 - (E.observed.member a).activity.g) *
        (1 - Real.exp (-(E.observed.member a).activity.ν * H)) +
      (∑ i, Real.sqrt (loadNormSq (L i))) *
        Real.sqrt ((1 - Real.exp (-2 * (E.observed.member a).activity.ν * H)) /
          (Real.pi * (E.observed.member a).activity.ν)) := by
  have hb : ∀ᵐ ω ∂μ, (∑ i, activityPath E a i ω H) ≤
      Real.exp (-(E.observed.member a).activity.ν * H) *
        (∑ i, activityPath E a i ω 0) +
      (1 - (E.observed.member a).activity.g) *
        (1 - Real.exp (-(E.observed.member a).activity.ν * H)) +
      ∑ i, coordinateAllowance E a (L i) H ω := by
    filter_upwards [ae_all_iff.mpr fun i ↦
      native_constant_coordinate E a i H (L i) (hlo i) (hup i) (hloading i)] with ω hh
    have hs := sum_expConv_le (E.observed.member a).activity.ν_pos H.coe_nonneg
      (fun i ↦ activityPath E a i ω 0) (fun i ↦ targetPath E a i ω)
      (fun i ↦ (hh i).1) (fun s _ ↦ native_target_budget E a s ω)
    have hx := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ (hh i).2)
    rw [Finset.sum_add_distrib] at hx
    linarith
  have hbase := (hstart.const_mul (Real.exp (-(E.observed.member a).activity.ν * H))).add
    (integrable_const ((1 - (E.observed.member a).activity.g) *
      (1 - Real.exp (-(E.observed.member a).activity.ν * H))))
  have hallow := integrable_finsetSum Finset.univ
    (fun i _ ↦ (coordinateAllowance_mean E a (L i) H).1)
  have hh := integral_mono_ae hend (hbase.add hallow) hb
  have hs₁ := integral_add hbase hallow
  have hs₂ := integral_add (hstart.const_mul
    (Real.exp (-(E.observed.member a).activity.ν * H)))
    (integrable_const ((1 - (E.observed.member a).activity.g) *
      (1 - Real.exp (-(E.observed.member a).activity.ν * H))))
  simp only [Pi.add_apply] at hs₁ hs₂ hh
  rw [hs₁, hs₂, integral_const_mul, integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_finsetSum _
      (fun i _ ↦ (coordinateAllowance_mean E a (L i) H).1)] at hh
  simpa only [(coordinateAllowance_mean E a _ H).2, ← Finset.sum_mul] using hh

omit [Fintype J] in
theorem native_activity_measurable (a : A) (i : Fin (N a)) (H : ℝ≥0) :
    Measurable (fun ω ↦ activityPath E a i ω H) := by
  exact (A630NativeMargins.native_activity_joint E a i).comp
    (measurable_const.prodMk measurable_id)

omit [Fintype J] in
theorem native_activity_nonnegative (a : A) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ i, 0 ≤ activityPath E a i ω H := by
  filter_upwards [E.observed.physical] with ω hp i
  simpa only [activityPath, Real.toNNReal_coe] using (hp a H).1 i

end
end MindFormal.CompanionBounds
