import MindFormal.Example.A617PaperConsumers.FormationSmallClosure

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

theorem small_calendar_input_bound {a r : ℝ} (ha : 0 ≤ a)
    (hprep : stage = 0 ∨ 14000 ≤ a) (hr : r ∈ Icc a (horizon : ℝ))
    (i : Fin 6) (hi : i.val < 2) : (G).input r i ≤ 1 / 2 := by
  rw [Q.input r ⟨ha.trans hr.1, hr.2⟩, received_letter _ _ _ _ _ i hi]
  have hstrong : ¬ (stage ≠ 0 ∧ r ∈ Icc (0 : ℝ) 4000) := by
    rintro ⟨hs, ht⟩
    rcases hprep with hprep | hprep
    · exact hs hprep
    · linarith only [hprep, hr.1, ht.2]
  split_ifs
  · simp only [preparation, hi, ite_true, hstrong, ite_false]
    split_ifs <;> norm_num
  · exact (word_input_bounds w r i).2

theorem small_calendar_blank {a t r : ℝ} (ha : 0 ≤ a) (ht : t ≤ ready)
    (hprep : stage = 0 ∨ 14000 ≤ a) (hr : r ∈ Ioo a t)
    (i : Fin 6) (hi : i.val < 2) : (G).input r i = 0 := by
  have hrH : r ∈ Icc (0 : ℝ) horizon :=
    ⟨ha.trans hr.1.le, hr.2.le.trans (ht.trans (by norm_num [ready, horizon]))⟩
  rw [Q.input r hrH]
  apply received_quiet _ _ _ _ _ (hr.2.trans_le ht) ?_ ?_ i hi
  · rcases hprep with hs | ha'
    · exact Or.inl hs
    · right
      intro hh
      linarith only [ha', hr.1, hh.2]
  · rcases hprep with hs | ha'
    · exact Or.inl (by rw [hs]; decide)
    · right
      intro hh
      linarith only [ha', hr.1, hh.2]

theorem small_blank_box {a t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc a ready)
    (hprep : stage = 0 ∨ 14000 ≤ a) (E : SmallSeed G a) :
    SmallBox G a t (601 / 1000) := by
  have htH := ht.2.trans (by norm_num [ready, horizon] : ready ≤ (horizon : ℝ))
  apply small_phase_box Q ha ht.1 htH E (by norm_num)
    (by linarith only [E.total])
    (fun r hr i hi ↦ small_calendar_input_bound Q ha hprep ⟨hr.1, hr.2.trans htH⟩ i hi)
  · intro s hs R r hr
    have hh := small_quiet_targets Q ha hs.1 (hs.2.trans htH) R hr
      (fun i hi ↦ small_calendar_blank Q ha ht.2 hprep ⟨hr.1, hr.2.trans_le hs.2⟩ i hi)
    have hS := R.total r ⟨hr.1.le, hr.2.le⟩
    linarith only [hh, hS]
  · intro s hs R
    exact (small_blank_dose Q ha hs.1 (hs.2.trans htH) R
      (fun r hr i hi ↦ small_calendar_blank Q ha ht.2 hprep
        ⟨hr.1, hr.2.trans_le hs.2⟩ i hi) E.total).trans (by norm_num)

theorem small_query_seed {a : ℝ} (ha : 0 ≤ a) (hat : a + 10 ≤ ready)
    (hprep : stage = 0 ∨ 14000 ≤ a) (E : SmallSeed G a)
    (hupper : ∀ i j : Fin 6, i.val < 2 → j.val < 2 → (G).W a i j ≤ 3291 / 10000)
    (hlower : ∀ i j : Fin 6, i.val < 2 → j.val < 2 → -(4 : ℝ) ≤ (G).W a i j)
    (hC : ∀ j : Fin 6, j.val < 2 → (G).W a 2 j ≤ -(6 / 100 : ℝ)) :
    SmallSeed G ready ∧
      ∀ i : Fin 6, i.val < 2 → (G).x ready i ≤ 1 / 10 ^ 10 ∧ (G).r ready i () ≤ 1 / 10 ^ 8 := by
  have har : a ≤ ready := by linarith only [hat]
  have htH : ready ≤ (horizon : ℝ) := by norm_num [ready, horizon]
  have R := small_blank_box Q ha ⟨har, le_rfl⟩ hprep E
  have hu := fun r (hr : r ∈ Ioo a ready) i hi ↦
    small_calendar_blank Q ha le_rfl hprep hr i hi
  have hdose := small_blank_dose Q ha har htH R hu E.total
  have hf := small_blank_filters Q ha hat htH R hu E.total
  refine ⟨⟨R.global, ?_, ?_, ?_, ?_⟩, hf⟩
  · intro i j hi hj
    have hh := small_AB_upper_budget Q ha har htH R i j hi hj
      (by norm_num) (hupper i j hi hj)
      (fun r hr ↦ small_calendar_input_bound Q ha hprep ⟨hr.1, hr.2.trans htH⟩ i hi)
    have hr := (Q.caps a ⟨ha, har.trans htH⟩ j).2.2
    norm_num [innovationAllowance, deliveryAmplitude] at hh
    linarith only [hh, hdose, hr]
  · intro i j hi hj
    have hh := small_AB_lower_budget Q ha har htH R i j hi hj (by norm_num) (hlower i j hi hj)
    have hlen : ready - a ≤ 14010 := by norm_num [ready] at *; linarith only [ha]
    norm_num [innovationAllowance, deliveryAmplitude] at hh
    linarith only [hh, hdose, hlen]
  · have h0 := (hf 0 (by norm_num)).1
    have h1 := (hf 1 (by norm_num)).1
    linarith only [h0, h1]
  · intro j hj
    have hh := small_C_budget Q ha har htH R j (hC j hj)
    have hlen : ready - a ≤ horizon := by linarith only [htH, ha]
    have hp := mul_le_mul_of_nonneg_left hlen delivery_pos.le
    norm_num [innovationAllowance, deliveryAmplitude, horizon] at hh hp
    linarith only [hh, hdose, hp]

theorem small_query_box {t : ℝ} (ht : t ∈ Icc ready (horizon : ℝ))
    (E : SmallSeed G ready) (hstart : (G).x ready 0 + (G).x ready 1 ≤ 3 / 10) :
    SmallBox G ready t (301 / 1000) := by
  apply small_phase_box Q (by norm_num [ready]) ht.1 ht.2 E (by norm_num)
    (by linarith only [hstart])
    (fun r hr i hi ↦ (query_input_bounds Q ⟨hr.1, hr.2.trans ht.2⟩ i hi).2)
  · intro s hs R r hr
    have hh := small_query_target_cap Q ⟨hs.1, hs.2.trans ht.2⟩ R ⟨hr.1.le, hr.2.le⟩
    norm_num
    exact hh
  · intro s hs R
    exact (small_query_dose Q ⟨hs.1, hs.2.trans ht.2⟩ R).trans (by norm_num)

end
end MindFormal.A617PaperConsumers.Formation
