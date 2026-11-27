import MindFormal.Example.A595Carried.OmissionChosen
import MindFormal.Example.A595Carried.OmissionBox

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open scoped NNReal
open OmissionLeading

variable {N : ℕ} (hN : 0 < N) {c R β α : ℝ}
  (S : OmissionScale.SmallChoice N uniformAcquisition c R)
  (hβ : β ∈ Icc (1 / 2 : ℝ) (9 / 10)) (hα : 0 ≤ α)

local notation "C" => selectedCalendar N hN R S
local notation "P" => selectedParameters R β α S.m_lt_one hβ hα

theorem selected_entry_times :
    (C).enter ∈ Icc 1 (C).ceiling ∧ (10 : ℝ) ∈ Icc 0 (C).duration := by
  have hNR : (1 : ℝ)≤N := by exact_mod_cast hN
  have hg := (C).γ_pos
  constructor
  · refine ⟨(C).enter_gt_one.le,?_⟩
    dsimp only [Calendar.enter,Calendar.ceiling,selectedCalendar]
    linarith
  · dsimp only [Calendar.duration,selectedCalendar] at ⊢ hg
    constructor <;> nlinarith

theorem selected_tail_margin : (C).d < (P).m*uniformAcquisition/64 := by
  rw [selected_tail hN S]
  have hh := (div_lt_iff₀ (OmissionScale.gain_pos R)).mp S.tail_small
  simpa only [selectedParameters,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hh

/-- Strict activity margins are derived against the acquired entering
weight, which is itself a full zero-start native construction. -/
theorem selected_read_margins :
    let w := mindRelation ((reference P (C).display).state (C).enter) 1 0
    0<w ∧ mindActivity ((reference P (C).display).state (C).enter) 1<w/8 ∧
      w/8 < mindActivity ((reference P (C).display).state ((C).enter+10)) 1 ∧
      ∀ t ∈ Icc (0 : ℝ) (C).duration,
        mindActivity ((reference P (C).display).state ((C).enter+t)) 1<w/2 := by
  let w := mindRelation ((reference P (C).display).state (C).enter) 1 0
  have hw : (P).m*uniformAcquisition/2<w :=
    selected_positive hN S hβ hα (selected_entry_times hN S).1 1 0
  have hκ := uniformAcquisition_pos
  have hm := (P).m_pos
  have hw0 : 0<w := by nlinarith
  have B := selected_practice_bounds hN S hβ hα
  have hd := selected_tail_margin hN S hβ hα
  have hr := selected_read_error hN S hβ hα
  have hz : (3 : ℝ)/4<Z1 10 := by
    have hh := exp_ten.1
    dsimp only [Z1]
    norm_num
    linarith
  have hx10 := abs_le.mp (B.receiver_lead (selected_entry_times hN S).2 hw0.le)
  have hzx := mul_lt_mul_of_pos_left hz (by positivity : 0<w/4)
  refine ⟨hw0,?_,?_,?_⟩
  · have hx := B.initial_activity 1
    change mindActivity ((reference P (C).display).state (C).enter) 1<w/8
    linarith
  · change w/8 < mindActivity ((reference P (C).display).state ((C).enter+10)) 1
    nlinarith [hx10.1]
  · intro t ht
    have hx := (abs_le.mp (B.receiver_lead ht hw0.le)).2
    have hf := (omission_filter_bounds ht.1).2.2
    have hp := mul_le_mul_of_nonneg_left hf hw0.le
    change mindActivity ((reference P (C).display).state ((C).enter+t)) 1<w/2
    nlinarith

end
end MindFormal.A595Carried.Omission
