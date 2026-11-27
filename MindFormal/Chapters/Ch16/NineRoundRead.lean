import MindFormal.Chapters.Ch16.LotteryAccounts
set_option linter.style.header false
namespace MindFormal.MarketLearning
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal ENNReal

/-- A committed triple contributes its same actual V mark to each of its
three rounds. The high - frequency arm uses stride one. -/
def nineRoundMean {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (c : Bool) (stride : ℕ) (bet : Fin N → ℝ) (z : Ω) : ℝ :=
  (∑ r : Fin 9, ((E.supportRecord H c (r.val / stride) z).2).elim bet (fun _ ↦ 0)) / 9

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

theorem nine_round_bounds (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (c : Bool) (stride : ℕ) (bet : Fin N → ℝ) {W : ℝ}
    (hW : 0 ≤ W) (bounds : ∀ j, 0 ≤ bet j ∧ bet j ≤ W) (z : Ω) :
    0 ≤ nineRoundMean E H c stride bet z ∧ nineRoundMean E H c stride bet z ≤ W := by
  have hb (mark : Fin N ⊕ Unit) : 0 ≤ mark.elim bet (fun _ ↦ 0) ∧
      mark.elim bet (fun _ ↦ 0) ≤ W := by
    cases mark with
    | inl j => exact bounds j
    | inr j => exact ⟨le_rfl, hW⟩
  unfold nineRoundMean
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun r _ ↦ (hb _).1)) (by norm_num)
  · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 9)).mpr
    calc
      _ ≤ ∑ _r : Fin 9, W := Finset.sum_le_sum (fun r _ ↦ (hb _).2)
      _ = W * 9 := by simp; ring

theorem nine_round_integrable (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (c : Bool) (stride : ℕ) (bet : Fin N → ℝ) {W : ℝ}
    (hW : 0 ≤ W) (bounds : ∀ j, 0 ≤ bet j ∧ bet j ≤ W)
    (mu : Measure Ω) [IsProbabilityMeasure mu] :
    Integrable (nineRoundMean E H c stride bet) mu := by
  have hm : Measurable (nineRoundMean E H c stride bet) := by
    apply Measurable.div_const
    apply Finset.measurable_sum
    intro r _
    exact (measurable_of_countable
      (f := fun mark : Fin N ⊕ Unit ↦ mark.elim bet (fun _ ↦ 0))).comp
        (E.support_record_measurable H c (r.val / stride)).snd
  apply Integrable.of_bound hm.aestronglyMeasurable W
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_of_nonneg (nine_round_bounds E H c stride bet hW bounds z).1]
  exact (nine_round_bounds E H c stride bet hW bounds z).2

theorem nine_round_constant (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (c : Bool) (stride : ℕ) (bet : Fin N → ℝ) (selected : Fin N)
    (z : Ω) (marks : ∀ r : Fin 9,
      (E.supportRecord H c (r.val / stride) z).2 = Sum.inl selected) :
    nineRoundMean E H c stride bet z = bet selected := by
  unfold nineRoundMean
  simp only [marks, Sum.elim_inl]
  simp

end
end MindFormal.MarketLearning
