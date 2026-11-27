import MindFormal.Example.A595Carried.OmissionBlockSigns
import MindFormal.Example.A595Carried.OmissionContinuity
import MindFormal.Tools.A595Carried.OmissionEndpoints

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory OmissionLeading
open scoped NNReal

variable {N : ℕ} (hN : 0 < N) {c R β α : ℝ}
  (S : OmissionScale.SmallChoice N uniformAcquisition c R)
  (hβ : β ∈ Icc (1 / 2 : ℝ) (9 / 10)) (hα : 0 ≤ α)

local notation "C" => selectedCalendar N hN R S
local notation "P" => selectedParameters R β α S.m_lt_one hβ hα

theorem selected_duration_ten : 10 ≤ (C).duration := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hg := (C).γ_pos
  change 10 ≤ (N : ℝ)*(10+(C).γ)
  nlinarith

theorem selected_net_signs (hc : 0 < c) :
    (β = 1/2 → mindRelation ((reference P (C).display).state ((C).enter+(C).duration)) 1 0 <
      mindRelation ((reference P (C).display).state (C).enter) 1 0) ∧
    (β = 9/10 → mindRelation ((reference P (C).display).state (C).enter) 1 0 <
      mindRelation ((reference P (C).display).state ((C).enter+(C).duration)) 1 0) := by
  let w := mindRelation ((reference P (C).display).state (C).enter) 1 0
  have hw : (P).m*uniformAcquisition/2 < w :=
    selected_positive hN S hβ hα ⟨(C).enter_gt_one.le,by
      dsimp only [Calendar.enter,Calendar.ceiling]
      nlinarith [Nat.cast_nonneg N (α := ℝ)]⟩ 1 0
  have hm := (P).m_pos
  have hκ := uniformAcquisition_pos
  have hw0 : 0 < w := by nlinarith
  have B := selected_practice_bounds hN S hβ hα
  have he := abs_le.mp (B.net_error ⟨B.T_nonneg,le_rfl⟩ hw0.le)
  have hmargin := selected_error_margin hN S hβ hα hc
  have he0 := mul_nonneg B.error_nonnegative.2.2.2 B.T_nonneg
  have hp' := mul_lt_mul_of_pos_right hw (show 0 < (P).m*c/2 by positivity)
  have hz := S.blocks (⟨0,hN⟩ : Fin N)
  simp only [zero_block] at hz
  change -_ ≤ _-_- (P).m*w*net β (C).duration ∧
    _-_- (P).m*w*net β (C).duration ≤ _ at he
  have ht := net_ten_tail (selected_duration_ten hN S)
  constructor
  · intro hb
    have hs : c/2 < -net β (C).duration := by rw [hb]; linarith [hz.1,ht.1]
    have hp := mul_lt_mul_of_pos_left hs (mul_pos hm hw0)
    dsimp only [w] at he hp hp'
    nlinarith [he.2]
  · intro hb
    have hs : c/2 < net β (C).duration := by rw [hb]; linarith [hz.2,ht.2]
    have hp := mul_lt_mul_of_pos_left hs (mul_pos hm hw0)
    dsimp only [w] at he hp hp'
    nlinarith [he.1]

theorem selected_calendar_times :
    (C).enter ∈ Icc (0 : ℝ) (C).ceiling ∧
    (C).enter+(C).duration ∈ Icc (0 : ℝ) (C).ceiling := by
  have hT := (C).duration_pos
  have he := (C).enter_gt_one
  have ht : (C).duration ≤ 11*(N : ℝ) := (C).duration_le
  have hR := S.R_pos
  dsimp only [Calendar.enter,Calendar.ceiling,selectedCalendar] at *
  constructor <;> constructor <;> linarith

/-- The same finite, zero-start acquisition and complete practice calendar
has an interior binding fraction with exactly zero reference endpoint change. -/
theorem selected_intermediate (hc : 0 < c) :
    ∃ βstar : BindingInterval, (βstar : ℝ) ∈ Ioo (1/2 : ℝ) (9/10) ∧
      bindingNet (selectedParameters R (1/2) 1 S.m_lt_one (by norm_num) (by norm_num))
        (C).display (C).enter ((C).enter+(C).duration) βstar = 0 := by
  let P0 := selectedParameters R (1/2) 1 S.m_lt_one (by norm_num) (by norm_num)
  let H : ℝ≥0 := ⟨(C).ceiling,by
    change 0 ≤ 1+4*R+11*(N : ℝ)
    positivity [S.R_pos]⟩
  have hH : 0 < H := by
    change 0 < 1+4*R+11*(N : ℝ)
    positivity [S.R_pos]
  have hs : (2+1 : ℝ)*(4*P0.m*H) ≤ 1 := by
    have hh : 3*OmissionScale.relation (11*N) R ≤ 1 := by linarith [S.K_small]
    change (2+1 : ℝ)*(4*OmissionScale.gain R*(1+4*R+11*(N : ℝ))) ≤ 1
    norm_num only at ⊢
    exact hh
  let F := bindingNet P0 (C).display (C).enter ((C).enter+(C).duration)
  have hF : Continuous F := bindingNet_continuous P0 (C).display H hH hs
    (selected_calendar_times hN S).1 (selected_calendar_times hN S).2
  let low : BindingInterval := ⟨1/2,by norm_num⟩
  let high : BindingInterval := ⟨9/10,by norm_num⟩
  have hlo : F low < 0 := by
    have hh := (selected_net_signs hN S (by norm_num : (1/2 : ℝ) ∈ Icc (1/2 : ℝ) (9/10))
      (by norm_num : (0 : ℝ) ≤ 1) hc).1 rfl
    exact sub_neg.mpr hh
  have hhi : 0 < F high := by
    have hh := (selected_net_signs hN S (by norm_num : (9/10 : ℝ) ∈ Icc (1/2 : ℝ) (9/10))
      (by norm_num : (0 : ℝ) ≤ 1) hc).2 rfl
    exact sub_pos.mpr hh
  let : PreconnectedSpace BindingInterval := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨b,hb⟩ := intermediate_value_univ low high hF (show (0 : ℝ) ∈ Icc (F low) (F high) from
    ⟨hlo.le,hhi.le⟩)
  refine ⟨b,⟨lt_of_le_of_ne b.property.1 ?_,lt_of_le_of_ne b.property.2 ?_⟩,hb⟩
  · intro he
    have he' : b=low := Subtype.ext he.symm
    rw [he'] at hb
    linarith
  · intro he
    have he' : b=high := Subtype.ext he
    rw [he'] at hb
    linarith

end
end MindFormal.A595Carried.Omission
