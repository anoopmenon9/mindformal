import MindFormal.Example.A617PaperConsumers.FormationQuietCalendar

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem word_input_pair (w : Word) (r : ℝ) :
    wordInput w r 0 + wordInput w r 1 ≤ 1 / 2 := by
  have hn : ¬ (presented w r 0 ∧ presented w r 1) := by
    rintro ⟨⟨j, hj, htime⟩, h1⟩
    have hk := (presented_at_aperture w j r htime 1).mp h1
    have hh : (0 : Fin 6) = 1 := hj.trans hk.symm
    norm_num at hh
  unfold wordInput
  split_ifs <;> simp_all

theorem word_gap_input (w : Word) (k : ℕ) {r : ℝ}
    (hr : r ∈ Ioo (aperture k + 3 / 10) (aperture (k + 1))) (i : Fin 6) :
    wordInput w r i = 0 := by
  apply ite_eq_right
  rintro ⟨j, _, hj⟩
  rcases le_or_gt j.val k with hk | hk
  · have hcast : (j.val : ℝ) ≤ k := by exact_mod_cast hk
    dsimp only [aperture] at hr hj
    push_cast at hr
    linarith only [hcast, hr.1, hj.2]
  · have hcast : (k + 1 : ℕ) ≤ j.val := by omega
    have hreal : (k : ℝ) + 1 ≤ j.val := by exact_mod_cast hcast
    dsimp only [aperture] at hr hj
    push_cast at hr
    linarith only [hreal, hr.2, hj.1]

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

theorem query_input {r : ℝ} (hr : r ∈ Icc ready (horizon : ℝ))
    (i : Fin 6) (hi : i.val < 2) : (G).input r i = wordInput w r i := by
  rw [Q.input r ⟨(by norm_num [ready] : (0 : ℝ) ≤ ready).trans hr.1, hr.2⟩,
    received_letter deliveryAmplitude (1 / 10000) stage w _ i hi]
  exact ite_eq_right (not_lt.mpr hr.1)

theorem query_input_pair {r : ℝ} (hr : r ∈ Icc ready (horizon : ℝ)) :
    (G).input r 0 + (G).input r 1 ≤ 1 / 2 := by
  rw [query_input Q hr 0 (by norm_num), query_input Q hr 1 (by norm_num)]
  exact word_input_pair w r

theorem query_input_bounds {r : ℝ} (hr : r ∈ Icc ready (horizon : ℝ))
    (i : Fin 6) (hi : i.val < 2) : 0 ≤ (G).input r i ∧ (G).input r i ≤ 1 / 2 := by
  rw [query_input Q hr i hi]
  exact word_input_bounds w r i

theorem query_gap_input {r : ℝ} (hr : r ∈ Icc ready (horizon : ℝ))
    (k : ℕ) (hk : r ∈ Ioo (aperture k + 3 / 10) (aperture (k + 1)))
    (i : Fin 6) (hi : i.val < 2) : (G).input r i = 0 := by
  rw [query_input Q hr i hi]
  exact word_gap_input w k hk i

end
end MindFormal.A617PaperConsumers.Formation
