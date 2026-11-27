/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Chapters.Ch07.A716RecallConsumers.OrderedProbe
import MindFormal.Run.A716RecallConsumers.PreparationControls

/-! The ordered history's complete preparation, including the entry jump. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory A699Shared
open scoped NNReal BigOperators

theorem finite_blocks_cover (L : ℕ → ℝ) (m : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (hend : t < ∑ k ∈ Finset.range m, L k) :
    ∃ k < m, t ∈ Ico (∑ h ∈ Finset.range k, L h)
      ((∑ h ∈ Finset.range k, L h) + L k) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty] at hend; linarith
  | succ m ih =>
    by_cases h : t < ∑ k ∈ Finset.range m, L k
    · obtain ⟨k, hk, htk⟩ := ih h
      exact ⟨k, Nat.lt_succ_of_lt hk, htk⟩
    · exact ⟨m, Nat.lt_succ_self m, le_of_not_gt h,
        by simpa only [Finset.sum_range_succ] using hend⟩

variable {Nc nc : ℕ} {Vc Λc Jc : Type*} [Fintype Λc]
  {I : EquationInstance Nc nc Vc Λc Jc} {C : HeldComparison I}

namespace OrderedHistoryData
variable (D : OrderedHistoryData C)

theorem end_nonneg : 0 ≤ D.start D.count :=
  Finset.sum_nonneg fun k _ ↦ D.length_nonneg k

def reference (x : Fin Nc → ℝ) (t : ℝ) : MindState (Fin Nc) nc Vc Λc :=
  if t = D.start D.count then D.star x else C.path t

theorem reference_entry (x : Fin Nc → ℝ) : D.reference x (D.start D.count) = D.star x := by
  simp only [reference, ite_true]

theorem reference_relation (x : Fin Nc → ℝ) (t : ℝ) :
    mindRelation (D.reference x t) = mindRelation (C.path t) := by
  unfold reference
  split_ifs with ht
  · subst t; rfl
  · rfl

theorem reference_trace (x : Fin Nc → ℝ) (t : ℝ) :
    mindTrace (D.reference x t) = mindTrace (C.path t) := by
  unfold reference
  split_ifs with ht
  · subst t; rfl
  · rfl

theorem reference_nonneg (x : Fin Nc → ℝ) (hx : ∀ i, 0 ≤ x i)
    {t : ℝ} (ht : t ∈ Icc 0 (D.start D.count)) (i : Fin Nc) :
    0 ≤ mindActivity (D.reference x t) i := by
  by_cases he : t = D.start D.count
  · rw [he, D.reference_entry]
    exact hx i
  · have hlt : t < D.start D.count := lt_of_le_of_ne ht.2 he
    obtain ⟨k, hk, htk⟩ := finite_blocks_cover D.length D.count ht.1 hlt
    rw [reference, ite_eq_right he, C.activity_eq,
      D.profile k hk t htk i]
    change 0 ≤ D.xinf k i + (D.x0 k i - D.xinf k i) *
      Real.exp (-I.activity.ν * (t - D.start k))
    have hν := I.activity.ν_pos
    have he0 := (Real.exp_pos (-I.activity.ν * (t - D.start k))).le
    have he1 : Real.exp (-I.activity.ν * (t - D.start k)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν.le)
        (sub_nonneg.mpr htk.1))
    have h0 := D.x0_nonneg k i
    have hi := D.xinf_nonneg k i
    nlinarith [mul_nonneg h0 he0, mul_nonneg hi (sub_nonneg.mpr he1)]

theorem reference_writer_integral (x : Fin Nc → ℝ) (t : ℝ)
    (k : CoordinateIndex (Fin Nc) nc Vc Λc) :
    (∫ u in (0 : ℝ)..t, assembledDrift I.drift (C.input u) 0 (D.reference x u) k) =
      ∫ u in (0 : ℝ)..t, assembledDrift I.drift (C.input u) (C.mode u) (C.path u) k := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(Set.countable_singleton (D.start D.count)).ae_notMem volume] with u hu _
  have hne : u ≠ D.start D.count := by simpa only [mem_singleton_iff] using hu
  simp only [reference, hne, ite_false, C.attention_held]

theorem reference_relations (x : Fin Nc → ℝ) {t : ℝ} (ht : 0 ≤ t) (i j : Fin Nc) :
    mindRelation (D.reference x t) i j = mindRelation (D.reference x 0) i j +
      ∫ u in (0 : ℝ)..t, assembledDrift I.drift (C.input u) 0
        (D.reference x u) (.inl (i,j)) := by
  rw [D.reference_relation, D.reference_relation, D.reference_writer_integral]
  exact C.relation t ht i j

theorem reference_traces (x : Fin Nc → ℝ) {t : ℝ} (ht : 0 ≤ t) (i : Fin Nc) (l : Λc) :
    mindTrace (D.reference x t) i l = mindTrace (D.reference x 0) i l +
      ∫ u in (0 : ℝ)..t, assembledDrift I.drift (C.input u) 0
        (D.reference x u) (.inr (.inr (.inr (i,l)))) := by
  rw [D.reference_trace, D.reference_trace, D.reference_writer_integral]
  exact C.trace t ht i l
end OrderedHistoryData

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {C : HeldComparison (E.observed.member a)}

def orderedPreparation (D : OrderedHistoryData C) (x : Fin (N a) → ℝ) (hx : ∀ i, 0 ≤ x i)
    (K : PreparationControls E a ⟨D.start D.count, D.end_nonneg⟩ (D.reference x) C.input) :
    PreparationData E a ⟨D.start D.count, D.end_nonneg⟩ :=
  K.ofExact (fun _ ht i ↦ D.reference_nonneg x hx ht i)
    (fun _ ht i j ↦ by
      simpa only [referenceWriter, memoryIndex, Function.comp_apply] using
        D.reference_relations x ht.1 i j)
    (fun _ ht i l ↦ by
      simpa only [referenceWriter, memoryIndex, Function.comp_apply] using
        D.reference_traces x ht.1 i l)

end
end MindFormal.A716RecallConsumers
