/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.CompanionBounds.RestartOU
import MindFormal.Tools.A695LearningValue.OUZeroDynamics
import MindFormal.Run.A641Awareness.Probe
import MindFormal.Run.CompanionBounds.Expectations

/-! Conditional C3 on an actual complete native history at a deterministic cut.
The future target remains arbitrary and adapted; only the original source
window is independent of the entire entering filtration. -/

namespace MindFormal.CompanionBounds
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A641Awareness A695LearningValue
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Restarted zero-target OU lies below the actual native activity, with the
same random entering value and the original future loading row. -/
theorem native_cut_order (a : A) (i : Fin (N a)) (H : ℝ≥0) (c : HorizonTime H)
    (L : J → ℝ)
    (hloading : ∀ t ω j, (E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j = L j)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    let d : ℝ≥0 := ⟨(H : ℝ) - c, sub_nonneg.mpr c.property.2⟩
    let s : ℝ≥0 := ⟨c, c.property.1⟩
    let ν : ℝ≥0 := ⟨(E.observed.member a).activity.ν,
      (E.observed.member a).activity.ν_pos.le⟩
    ∀ᵐ ω ∂μ, compactOUEndpoint ν L d (activityPath E a i ω c)
      (sourceWindow hB s d ω) ≤ activityPath E a i ω H := by
  dsimp only
  let d : ℝ≥0 := ⟨(H : ℝ) - c, sub_nonneg.mpr c.property.2⟩
  let s : ℝ≥0 := ⟨c, c.property.1⟩
  let ν : ℝ≥0 := ⟨(E.observed.member a).activity.ν,
    (E.observed.member a).activity.ν_pos.le⟩
  filter_upwards [Probe.native_window E a H c i hlo hup,
    activity_constant_innovation E a H i (fun _ ↦ L) hloading,
    sourceWindow_original hB s d] with ω hn hc hs
  obtain ⟨w, hw, hd⟩ := hn
  let v := compactOUDriver L d (sourceWindow hB s d ω)
  let x := shiftPath c (Probe.activity E a H ω i)
  let z := scalarOU d.coe_nonneg ν 0 (x ⟨0, le_rfl, d.coe_nonneg⟩) v
  have hv (t : HorizonTime (d : ℝ)) :
      v t = ∑ j, L j * (B j (s + ⟨t, t.property.1⟩) ω - B j s ω) := by
    simp only [v, compactOUDriver, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.const_apply,
      smul_eq_mul, hs, realTime, ContinuousMap.coe_mk]
    simp only [add_zero, sub_self, sub_zero]
  have hwv (t : HorizonTime (d : ℝ)) :
      w t - w ⟨0, le_rfl, d.coe_nonneg⟩ = v t - v ⟨0, le_rfl, d.coe_nonneg⟩ := by
    have hv0 : v ⟨0, le_rfl, d.coe_nonneg⟩ = 0 := by
      have htime : realTime d ⟨0, le_rfl, d.coe_nonneg⟩ = ⟨0, bot_le, bot_le⟩ := by
        apply Subtype.ext
        apply Subtype.ext
        rfl
      simp only [v, compactOUDriver, ContinuousMap.sum_apply,
        ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.comp_apply,
        ContinuousMap.const_apply, htime, sub_self, smul_eq_mul, mul_zero,
        Finset.sum_const_zero]
    rw [hw t, hw ⟨0, le_rfl, d.coe_nonneg⟩,
      hc ⟨c + t, add_nonneg c.property.1 t.property.1⟩ (by
        change (c : ℝ) + t ≤ H
        have ht : (t : ℝ) ≤ (H : ℝ) - c := t.property.2
        linarith),
      hc ⟨c + 0, add_nonneg c.property.1 (le_refl 0)⟩ (by
        change (c : ℝ) + 0 ≤ H
        linarith [c.property.2]), hv t, hv0, sub_zero]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [s, add_zero]
    ring_nf
    rw [sub_eq_add_neg, add_comm]
    congr 2
  have hd' := scalarDynamics_change_driver d.coe_nonneg x w v _ hd hwv
  have h0 := hd'.nonnegative ⟨0, le_rfl, d.coe_nonneg⟩
  have hz := scalarOU_dynamics d.coe_nonneg ν 0 h0 v
  have hh := scalar_same_innovation_order d.coe_nonneg z x v _ _ hz hd'
    ⟨d, d.coe_nonneg, le_rfl⟩
    (scalarOU_initial d.coe_nonneg ν 0 h0 v).le (by
      intro t _ ht
      change (ν : ℝ) * (0 - z.IccExtend d.coe_nonneg t) ≤
        (ν : ℝ) * (_ - x.IccExtend d.coe_nonneg t)
      rw [show z.IccExtend d.coe_nonneg t = z t from Set.IccExtend_val _ z t,
        show x.IccExtend d.coe_nonneg t = x t from Set.IccExtend_val _ x t]
      have hT : 0 ≤ GivenCompleteHistory.target E.observed a
          ((c : ℝ) + t).toNNReal ω i := le_max_right _ _
      change (ν : ℝ) * (0 - z t) ≤ (ν : ℝ) * (_ - x t)
      apply mul_le_mul_of_nonneg_left _ ν.coe_nonneg
      convert (neg_le_neg ht).trans (le_add_of_nonneg_left hT) using 1
      ring)
  have he0 : x ⟨0, le_rfl, d.coe_nonneg⟩ = activityPath E a i ω c := by
    change GivenCompleteHistory.activity E.observed a
      ⟨c + 0, add_nonneg c.property.1 (le_refl 0)⟩ ω i = _
    have he : (⟨c + 0, add_nonneg c.property.1 (le_refl 0)⟩ : ℝ≥0) =
        (c : ℝ).toNNReal := by
      apply Subtype.ext
      change (c : ℝ) + 0 = ↑((c : ℝ).toNNReal)
      rw [add_zero]
      exact (Real.coe_toNNReal _ c.property.1).symm
    rw [he]
    rfl
  have heH : x ⟨d, d.coe_nonneg, le_rfl⟩ = activityPath E a i ω H := by
    change GivenCompleteHistory.activity E.observed a
      ⟨c + d, add_nonneg c.property.1 d.coe_nonneg⟩ ω i = _
    have he : (⟨c + d, add_nonneg c.property.1 d.coe_nonneg⟩ : ℝ≥0) = H := by
      apply Subtype.ext
      change (c : ℝ) + ((H : ℝ) - c) = H
      ring
    rw [he]
    simp only [activityPath, Real.toNNReal_coe]
    rfl
  change scalarOU d.coe_nonneg ν 0 (activityPath E a i ω c) v
    ⟨d, d.coe_nonneg, le_rfl⟩ ≤ activityPath E a i ω H
  rw [← he0, ← heH]
  exact hh

/-- The native endpoint conditional probability has the explicit C3 bound
with random entering activity, and the zero-start minimum is positive. -/
theorem native_conditional_C3 (a : A) (i : Fin (N a)) (H : ℝ≥0) (c : HorizonTime H)
    (hc : (c : ℝ) < H) (L : J → ℝ) (hL : 0 < loadNormSq L)
    (hloading : ∀ t ω j, (E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j = L j)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) {α : ℝ} (hα : 0 < α) :
    let d : ℝ≥0 := ⟨(H : ℝ) - c, sub_nonneg.mpr c.property.2⟩
    let s : ℝ≥0 := ⟨c, c.property.1⟩
    let ν : ℝ≥0 := ⟨(E.observed.member a).activity.ν,
      (E.observed.member a).activity.ν_pos.le⟩
    0 < sw12Floor ν (Real.sqrt (loadNormSq L)) d 0 α ∧
      ∀ᵐ ω ∂μ,
        sw12Floor ν (Real.sqrt (loadNormSq L)) d 0 α ≤
          sw12Floor ν (Real.sqrt (loadNormSq L)) d (activityPath E a i ω c) α ∧
        sw12Floor ν (Real.sqrt (loadNormSq L)) d (activityPath E a i ω c) α ≤
          μ[fun ω ↦ {ω | α ≤ activityPath E a i ω H}.indicator
            (fun _ ↦ (1 : ℝ)) ω | ℱ s] ω := by
  let d : ℝ≥0 := ⟨(H : ℝ) - c, sub_nonneg.mpr c.property.2⟩
  let s : ℝ≥0 := ⟨c, c.property.1⟩
  let ν : ℝ≥0 := ⟨(E.observed.member a).activity.ν,
    (E.observed.member a).activity.ν_pos.le⟩
  have hν : 0 < ν := (E.observed.member a).activity.ν_pos
  have hd : 0 < d := sub_pos.mpr hc
  have h0 := native_activity_nonnegative E a s
  have hcs : (c : ℝ).toNNReal = s := by
    apply Subtype.ext
    exact Real.coe_toNNReal _ c.property.1
  have hx : Measurable[ℱ s] (fun ω ↦ activityPath E a i ω c) := by
    convert (GivenCompleteHistory.activity_adapted E.observed a i s).measurable using 1
    ext ω
    simp only [activityPath, hcs, GivenCompleteHistory.activity]
  have h0' : ∀ᵐ ω ∂μ, 0 ≤ activityPath E a i ω c := by
    convert h0.mono (fun _ h ↦ h i) using 1
    rfl
  have hf := compactOU_conditional hB hν L hL s hd hα.le hx h0'
  have hr := native_cut_order E a i H c L hloading hlo hup
  have hg := (compactOURead_measurable ν L d α).comp
    ((hx.mono (ℱ.le s) le_rfl).prodMk (sourceWindow_measurable hB s d))
  have hset : MeasurableSet {ω | α ≤ activityPath E a i ω H} :=
    measurableSet_le measurable_const (native_activity_measurable E a i H)
  have hi : Integrable (fun ω ↦ compactOURead ν L d α
      (activityPath E a i ω c, sourceWindow hB s d ω)) μ :=
    Integrable.of_bound hg.aestronglyMeasurable 1
    (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs, Function.comp_apply] using
      (compactOURead_bounded ν L d α (activityPath E a i ω c, sourceWindow hB s d ω)).2)
  have hj : Integrable ({ω | α ≤ activityPath E a i ω H}.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const 1).indicator hset
  have hle : (fun ω ↦ compactOURead ν L d α
      (activityPath E a i ω c, sourceWindow hB s d ω)) ≤ᵐ[μ]
      {ω | α ≤ activityPath E a i ω H}.indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hr] with ω ho
    by_cases hz : α ≤ compactOUEndpoint ν L d (activityPath E a i ω c)
      (sourceWindow hB s d ω)
    · simp [compactOURead, hz, hz.trans ho]
    · have he : compactOURead ν L d α
          (activityPath E a i ω c, sourceWindow hB s d ω) = 0 := by
        simp [compactOURead, hz]
      rw [he]
      exact indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) _
  have hm := condExp_mono hi hj hle (m := ℱ s)
  refine ⟨(compactOU_floor hB hν L hL hd (x := 0) le_rfl hα).1, ?_⟩
  filter_upwards [h0', hf, hm] with ω hω he hm
  exact ⟨(compactOU_floor hB hν L hL hd hω hα).2, by simpa only [he] using hm⟩

end
end MindFormal.CompanionBounds
