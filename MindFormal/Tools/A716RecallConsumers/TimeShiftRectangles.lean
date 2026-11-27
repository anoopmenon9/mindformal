/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.A716RecallConsumers.TimeShiftLp

/-! Translation of predictable rectangles, including entry-crossing rows. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open ItoFiltration GroupsWorld

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem elapsed_known {s a : ℝ≥0} (hsa : s ≤ a) {F : Set Ω}
    (hF : MeasurableSet[ℱ a] F) : MeasurableSet[elapsedFiltration ℱ s (a - s)] F := by
  change MeasurableSet[ℱ (s + (a - s))] F
  rw [add_tsub_cancel_of_le hsa]
  exact hF

theorem elapsed_known_zero {s a : ℝ≥0} (has : a ≤ s) {F : Set Ω}
    (hF : MeasurableSet[ℱ a] F) : MeasurableSet[elapsedFiltration ℱ s 0] F := by
  change MeasurableSet[ℱ (s + 0)] F
  rw [add_zero]
  exact ℱ.mono has _ hF

theorem shiftScalar_rect_right (s H : ℝ≥0) {a b : ℝ≥0} (hab : a ≤ b)
    (hb : b ≤ s + H) (hsa : s ≤ a) {F : Set Ω} (hF : MeasurableSet[ℱ a] F) :
    shiftScalar s H (emb μ (s + H) (rect hab hb hF)) =
      emb μ H (rect (tsub_le_tsub_right hab s)
        (show b - s ≤ H by rw [tsub_le_iff_right]; simpa only [add_comm] using hb)
        (elapsed_known hsa hF)) := by
  apply Lp.ext
  filter_upwards [shifted_emb_ae s H hab hb hF,
    coeFn_emb H (rect (tsub_le_tsub_right hab s)
      (show b - s ≤ H by rw [tsub_le_iff_right]; simpa only [add_comm] using hb)
      (elapsed_known hsa hF))] with p h1 h2
  rw [h1, h2, uncurry_rect]
  have he : elapsedPoint s p ∈ Ioc a b ×ˢ F ↔ p ∈ Ioc (a - s) (b - s) ×ˢ F := by
    simp only [elapsedPoint, mem_prod, mem_Ioc]
    rw [show (a < s + p.1) ↔ a - s < p.1 by
      simpa only [add_comm] using (tsub_lt_iff_right hsa).symm,
      show (s + p.1 ≤ b) ↔ p.1 ≤ b - s by
        simpa only [add_comm] using (le_tsub_iff_right (hsa.trans hab)).symm]
  by_cases hm : elapsedPoint s p ∈ Ioc a b ×ˢ F
  · rw [indicator_of_mem hm, indicator_of_mem (he.mp hm)]
  · rw [indicator_of_notMem hm, indicator_of_notMem (fun h ↦ hm (he.mpr h))]

theorem shiftScalar_rect_cross (s H : ℝ≥0) {a b : ℝ≥0} (hab : a ≤ b)
    (hb : b ≤ s + H) (has : a < s) {F : Set Ω} (hF : MeasurableSet[ℱ a] F) :
    shiftScalar s H (emb μ (s + H) (rect hab hb hF)) =
      emb μ H (rect (show 0 ≤ b - s from bot_le)
        (show b - s ≤ H by rw [tsub_le_iff_right]; simpa only [add_comm] using hb)
        (elapsed_known_zero has.le hF)) := by
  apply Lp.ext
  filter_upwards [shifted_emb_ae s H hab hb hF,
    coeFn_emb H (rect (show 0 ≤ b - s from bot_le)
      (show b - s ≤ H by rw [tsub_le_iff_right]; simpa only [add_comm] using hb)
      (elapsed_known_zero has.le hF)),
    ae_mem_pred_horizon (ℱ := elapsedFiltration ℱ s) (μ := μ) H] with p h1 h2 hp
  rw [h1, h2, uncurry_rect]
  have he : elapsedPoint s p ∈ Ioc a b ×ˢ F ↔ p ∈ Ioc 0 (b - s) ×ˢ F := by
    simp only [elapsedPoint, mem_prod, mem_Ioc]
    constructor
    · rintro ⟨⟨_, hpb⟩, hpf⟩
      exact ⟨⟨hp.1.1, (le_tsub_iff_right (le_self_add.trans hpb)).2
        (by simpa only [add_comm] using hpb)⟩, hpf⟩
    · rintro ⟨⟨_, hpb⟩, hpf⟩
      have hsb : s ≤ b := by
        by_contra h
        have he : b - s = 0 := tsub_eq_zero_of_le (le_of_not_ge h)
        rw [he] at hpb
        exact (not_le_of_gt hp.1.1) hpb
      exact ⟨⟨has.trans_le le_self_add,
        by simpa only [add_comm] using (le_tsub_iff_right hsb).1 hpb⟩, hpf⟩
  by_cases hm : elapsedPoint s p ∈ Ioc a b ×ˢ F
  · rw [indicator_of_mem hm, indicator_of_mem (he.mp hm)]
  · rw [indicator_of_notMem hm, indicator_of_notMem (fun h ↦ hm (he.mpr h))]

theorem shiftScalar_rect_zero (s H : ℝ≥0) {a b : ℝ≥0} (hab : a ≤ b)
    (hb : b ≤ s + H) (hbs : b ≤ s) {F : Set Ω} (hF : MeasurableSet[ℱ a] F) :
    shiftScalar s H (emb μ (s + H) (rect hab hb hF)) = 0 := by
  apply Lp.ext
  filter_upwards [shifted_emb_ae s H hab hb hF,
    ae_mem_pred_horizon (ℱ := elapsedFiltration ℱ s) (μ := μ) H,
    Lp.coeFn_zero ℝ 2 (predMeasure (elapsedFiltration ℱ s) μ H)] with p h1 hp hz
  rw [h1, hz]
  apply indicator_of_notMem
  intro hm
  have hh : s < s + p.1 := lt_add_of_pos_right _ hp.1.1
  exact (not_le_of_gt hh) (hm.1.2.trans hbs)

end
end MindFormal.A716RecallConsumers
