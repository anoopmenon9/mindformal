/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.A1067NativeFlowKernel.Stability
import MindFormal.Tools.ItoMultiplication
import MindFormal.Tools.ScalarExit.PrefixRiemann
import MindFormal.Tools.LocalNoise
set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! **Gluing solutions on an event known at the start.** Two solutions of one reflected equation,
from starts known at time `0`, glued along an event known at time `0`, solve the equation from the
glued start: an indicator known at time `0` can be pulled out of every integral against the
sources. This passes from deterministic to random starts. -/

namespace MindFormal.A1067NativeFlowKernel
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set GroupsWorld ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal Topology

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

open Classical in
/-- The indicator of an event, as a real coefficient. -/
def ind01 (A : Set Ω) (ω : Ω) : ℝ := if ω ∈ A then 1 else 0

theorem abs_ind01_le (A : Set Ω) (ω : Ω) : |ind01 A ω| ≤ 1 := by
  unfold ind01; split_ifs <;> simp

theorem measurable_ind01 {A : Set Ω} {m : MeasurableSpace Ω} (hA : MeasurableSet[m] A) :
    Measurable[m] (ind01 A) := by
  classical
  exact Measurable.ite hA measurable_const measurable_const

/-- **An indicator known at time `0` comes out of the integral** at every time, almost surely. -/
theorem itoVecCont_ind (hB : BrownianFiltration μ ℱ B) {T : ℝ≥0} {A : Set Ω}
    (hA : MeasurableSet[ℱ 0] A) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, ∀ t, itoVecCont B T (fun j ↦ mulAfter T 0 (ind01 A) (measurable_ind01 hA)
      (abs_ind01_le A) (f j)) t ω = ind01 A ω * itoVecCont B T f t ω := by
  have hs1 := itoVecCont_spec hB T (fun j ↦ mulAfter T 0 (ind01 A) (measurable_ind01 hA)
    (abs_ind01_le A) (f j))
  have hs2 := itoVecCont_spec hB T f
  refine ae_forall_eq_of_continuous hs1.1 (hs2.1.mono fun ω h ↦ continuous_const.mul h)
    fun t ↦ ?_
  filter_upwards [hs1.2.2.2 t, hs2.2.2.2 t,
    ae_all_iff.mpr fun j ↦ (itoAt_mulAfter hB j T (min t T) 0 (ind01 A) (measurable_ind01 hA)
      (abs_ind01_le A) (f j)).symm ▸ coeFn_boundedMulCLM _ _ _ _ _,
    ae_all_iff.mpr fun j ↦ Lp.coeFn_sub (itoAt hB j T (min t T) (f j))
      (itoAt hB j T (min (min t T) 0) (f j)),
    ae_all_iff.mpr fun j ↦ (show itoAt hB j T (min (min t T) 0) (f j) =ᵐ[μ] 0 by
      rw [show min (min t T) (0 : ℝ≥0) = 0 by simp, ScalarExit.integral_zero_time hB j T (f j)]
      exact Lp.coeFn_zero _ _ _)] with ω h1 h2 h3 h4 h5
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h3 j, h4 j, Pi.sub_apply, h5 j, Pi.zero_apply, sub_zero]

open Classical in
/-- **Gluing two solutions along an event known at time `0`.** -/
theorem isSolution_glue (hB : BrownianFiltration μ ℱ B)
    (c : LipschitzCoeff ℱ I J) (reflect : PathReflection I) {T : ℝ≥0}
    {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) {x₁ x₂ : Ω → I → ℝ} {Z₁ Z₂ : ℝ≥0 → Ω → I → ℝ}
    (h₁ : c.IsSolution (μ := μ) (T := T) B reflect x₁ Z₁)
    (h₂ : c.IsSolution (μ := μ) (T := T) B reflect x₂ Z₂) :
    c.IsSolution (μ := μ) (T := T) B reflect (fun ω ↦ if ω ∈ A then x₁ ω else x₂ ω)
      (fun t ω ↦ if ω ∈ A then Z₁ t ω else Z₂ t ω) := by
  obtain ⟨hc₁, ha₁, hm₁, he₁⟩ := h₁
  obtain ⟨hc₂, ha₂, hm₂, he₂⟩ := h₂
  set W : ℝ≥0 → Ω → I → ℝ := fun t ω ↦ if ω ∈ A then Z₁ t ω else Z₂ t ω
  set x : Ω → I → ℝ := fun ω ↦ if ω ∈ A then x₁ ω else x₂ ω
  have hAt : ∀ t, MeasurableSet[ℱ t] A := fun t ↦ ℱ.mono (by positivity : (0 : ℝ≥0) ≤ t) A hA
  have hcW : ∀ ω, Continuous fun t ↦ W t ω := fun ω ↦ by
    by_cases hω : ω ∈ A
    · simp only [W, hω, ↓reduceIte]; exact hc₁ ω
    · simp only [W, hω, ↓reduceIte]; exact hc₂ ω
  have haW : StronglyAdapted ℱ W := fun t ↦ (ha₁ t).ite (hAt t) (ha₂ t)
  have hpW : StronglyMeasurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦ W z.1 z.2 :=
    haW.isStronglyPredictable_of_leftContinuous fun ω _ ↦ (hcW ω).continuousWithinAt
  have hmW : MemLp (fun z : ℝ≥0 × Ω ↦ W z.1 z.2) 2 (predMeasure ℱ μ T) := by
    refine MemLp.of_le (hm₁.norm.add hm₂.norm) hpW.aestronglyMeasurable ?_
    refine Eventually.of_forall fun z ↦ ?_
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    by_cases hz : z.2 ∈ A
    · simp only [W, hz, ↓reduceIte]; exact le_add_of_nonneg_right (norm_nonneg _)
    · simp only [W, hz, ↓reduceIte]; exact le_add_of_nonneg_left (norm_nonneg _)
  refine ⟨hcW, haW, hmW, ?_⟩
  set X := hmW.toLp
  set X₁ := hm₁.toLp
  set X₂ := hm₂.toLp
  -- the classes agree with the glued pieces
  have hXA : ∀ᵐ z ∂(predMeasure ℱ μ T), (z.2 ∈ A → X z = X₁ z) ∧ (z.2 ∉ A → X z = X₂ z) := by
    filter_upwards [hmW.coeFn_toLp, hm₁.coeFn_toLp, hm₂.coeFn_toLp] with z h h1 h2
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · rw [h, h1]; simp only [W, hz, ↓reduceIte]
    · rw [h, h2]; simp only [W, hz, ↓reduceIte]
  have hpred : MeasurableSet[ℱ.predictable]
      {z : ℝ≥0 × Ω | (z.2 ∈ A → X z = X₁ z) ∧ (z.2 ∉ A → X z = X₂ z)} := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hAp : MeasurableSet {z : ℝ≥0 × Ω | z.2 ∈ A} := by
      have h := measurableSet_predictable_univ_prod (𝓕 := ℱ) (s := A) hA
      rwa [show (univ : Set ℝ≥0) ×ˢ A = {z : ℝ≥0 × Ω | z.2 ∈ A} by ext; simp] at h
    have e1 := (Lp.stronglyMeasurable X).measurableSet_eq_fun (Lp.stronglyMeasurable X₁)
    have e2 := (Lp.stronglyMeasurable X).measurableSet_eq_fun (Lp.stronglyMeasurable X₂)
    convert (hAp.compl.union e1).inter (hAp.union e2) using 1
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff]
    tauto
  have hsec := ae_ae_of_ae_predMeasure hpred hXA
  -- the amplitude classes, glued
  have hamp : ∀ i, (fun k ↦ c.ampLp X i k) = fun k ↦
      mulAfter T 0 (ind01 A) (measurable_ind01 hA) (abs_ind01_le A) (c.ampLp X₁ i k) +
        mulAfter T 0 (ind01 Aᶜ) (measurable_ind01 hA.compl) (abs_ind01_le Aᶜ) (c.ampLp X₂ i k) := by
    intro i
    funext k
    refine Lp.ext ?_
    have hpos : ∀ᵐ z ∂(predMeasure ℱ μ T), 0 < z.1 := by
      rw [predMeasure_eq_restrict]
      refine (ae_restrict_mem (measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 T
        MeasurableSet.univ)).mono fun z hz ↦ hz.1.1
    filter_upwards [c.coeFn_ampLp X i k, hXA, hpos,
      Lp.coeFn_add (mulAfter T 0 (ind01 A) (measurable_ind01 hA) (abs_ind01_le A)
        (c.ampLp X₁ i k)) (mulAfter T 0 (ind01 Aᶜ) (measurable_ind01 hA.compl)
          (abs_ind01_le Aᶜ) (c.ampLp X₂ i k)),
      coeFn_mulAfter T 0 (ind01 A) (measurable_ind01 hA) (abs_ind01_le A) (c.ampLp X₁ i k),
      coeFn_mulAfter T 0 (ind01 Aᶜ) (measurable_ind01 hA.compl) (abs_ind01_le Aᶜ)
        (c.ampLp X₂ i k), c.coeFn_ampLp X₁ i k, c.coeFn_ampLp X₂ i k]
      with z h0 hX h1 h2 h3 h4 h5 h6
    rw [h0, h2, Pi.add_apply, h3, h4, h5, h6]
    simp only [afterWeight, h1, ↓reduceIte, ind01]
    by_cases hz : z.2 ∈ A
    · simp [hz, hX.1 hz]
    · simp [hz, hX.2 hz]
  -- the integrals against the sources, glued
  have hnoise : ∀ᵐ ω ∂μ, ∀ i t, itoVecCont B T (c.ampLp X i) t ω =
      ind01 A ω * itoVecCont B T (c.ampLp X₁ i) t ω +
        ind01 Aᶜ ω * itoVecCont B T (c.ampLp X₂ i) t ω := by
    filter_upwards [ae_all_iff.mpr fun i ↦ itoVecCont_add hB T
        (fun k ↦ mulAfter T 0 (ind01 A) (measurable_ind01 hA) (abs_ind01_le A) (c.ampLp X₁ i k))
        (fun k ↦ mulAfter T 0 (ind01 Aᶜ) (measurable_ind01 hA.compl) (abs_ind01_le Aᶜ)
          (c.ampLp X₂ i k)),
      ae_all_iff.mpr fun i ↦ itoVecCont_ind hB hA (c.ampLp X₁ i),
      ae_all_iff.mpr fun i ↦ itoVecCont_ind hB hA.compl (c.ampLp X₂ i)] with ω h1 h2 h3 i t
    have he : c.ampLp X i = fun k ↦
        mulAfter T 0 (ind01 A) (measurable_ind01 hA) (abs_ind01_le A) (c.ampLp X₁ i k) +
          mulAfter T 0 (ind01 Aᶜ) (measurable_ind01 hA.compl) (abs_ind01_le Aᶜ)
            (c.ampLp X₂ i k) := hamp i
    rw [he, h1 i t, h2 i t, h3 i t]
  -- the free paths, glued
  filter_upwards [he₁, he₂, hsec, hnoise] with ω e1 e2 hs hn t
  by_cases hω : ω ∈ A
  · have hfree : (fun r ↦ c.freePath B x X r ω) = fun r ↦ c.freePath B x₁ X₁ r ω := by
      funext r
      simp only [LipschitzCoeff.freePath, x, hω, ↓reduceIte]
      congr 1
      · congr 1
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Ioc_right (min_le_right r T)) hs] with u hu
        rw [hu.1 hω]
      · funext i
        rw [hn i r]
        simp [ind01, hω]
    simp only [W, hω, ↓reduceIte]
    rw [e1 t, LipschitzCoeff.solPath, LipschitzCoeff.solPath, hfree]
  · have hfree : (fun r ↦ c.freePath B x X r ω) = fun r ↦ c.freePath B x₂ X₂ r ω := by
      funext r
      simp only [LipschitzCoeff.freePath, x, hω, ↓reduceIte]
      congr 1
      · congr 1
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Ioc_right (min_le_right r T)) hs] with u hu
        rw [hu.2 hω]
      · funext i
        rw [hn i r]
        simp [ind01, hω]
    simp only [W, hω, ↓reduceIte]
    rw [e2 t, LipschitzCoeff.solPath, LipschitzCoeff.solPath, hfree]

/-- **Gluing finitely many solutions along a partition known at time `0`.** -/
theorem isSolution_glue_fin (hB : BrownianFiltration μ ℱ B)
    (c : LipschitzCoeff ℱ I J) (reflect : PathReflection I) {T : ℝ≥0} {α : Type*}
    (S : Finset α) :
    ∀ (s : Ω → α), (∀ ω, s ω ∈ S) → (∀ a, MeasurableSet[ℱ 0] {ω | s ω = a}) →
      ∀ {x : α → Ω → I → ℝ} {Z : α → ℝ≥0 → Ω → I → ℝ},
      (∀ a ∈ S, c.IsSolution (μ := μ) (T := T) B reflect (x a) (Z a)) →
      c.IsSolution (μ := μ) (T := T) B reflect (fun ω ↦ x (s ω) ω) (fun t ω ↦ Z (s ω) t ω) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro s hsS _ x Z _
    exfalso
    have h1 := measure_univ (μ := μ)
    rw [show (univ : Set Ω) = ∅ from eq_empty_of_forall_notMem fun ω _ ↦ by
      simpa using hsS ω] at h1
    simp at h1
  | insert a S' ha ih =>
    intro s hsS hs x Z hZ
    by_cases hS' : S' = ∅
    · subst hS'
      have hsa : ∀ ω, s ω = a := fun ω ↦ by simpa using hsS ω
      have h := hZ a (Finset.mem_insert_self a ∅)
      have e1 : (fun ω ↦ x (s ω) ω) = x a := funext fun ω ↦ by rw [hsa ω]
      have e2 : (fun t ω ↦ Z (s ω) t ω) = Z a := funext fun t ↦ funext fun ω ↦ by rw [hsa ω]
      rw [e1, e2]
      exact h
    · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hS'
      set s' : Ω → α := fun ω ↦ if s ω = a then b else s ω
      have hs'S : ∀ ω, s' ω ∈ S' := fun ω ↦ by
        simp only [s']
        split_ifs with h
        · exact hb
        · exact (Finset.mem_insert.mp (hsS ω)).resolve_left h
      have hs' : ∀ a', MeasurableSet[ℱ 0] {ω | s' ω = a'} := fun a' ↦ by
        have he : {ω | s' ω = a'} = ({ω | s ω = a} ∩ {_ω | b = a'}) ∪
            ({ω | s ω = a}ᶜ ∩ {ω | s ω = a'}) := by
          ext ω
          simp only [s', mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
          split_ifs with h <;> simp [h]
        rw [he]
        exact ((hs a).inter (MeasurableSet.const _)).union ((hs a).compl.inter (hs a'))
      have hV := ih s' hs'S hs' fun a' ha' ↦ hZ a' (Finset.mem_insert_of_mem ha')
      have hG := isSolution_glue hB c reflect (hs a) (hZ a (Finset.mem_insert_self a S')) hV
      convert hG using 1
      · funext ω
        by_cases h : s ω = a <;> simp [s', h]
      · funext t ω
        by_cases h : s ω = a <;> simp [s', h]

end
end MindFormal.A1067NativeFlowKernel
