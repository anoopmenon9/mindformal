import MindFormal.Example.A595Carried.OmissionChosen

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open OmissionLeading

variable {N : ℕ} (hN : 0 < N) {c R β α : ℝ}
  (S : OmissionScale.SmallChoice N uniformAcquisition c R)
  (hβ : β ∈ Icc (1 / 2 : ℝ) (9 / 10)) (hα : 0 ≤ α)

local notation "C" => selectedCalendar N hN R S
local notation "P" => selectedParameters R β α S.m_lt_one hβ hα

theorem selected_block_times (k : Fin N) :
    (k : ℝ)*(10+(C).γ) ∈ Icc (0 : ℝ) (C).duration ∧
      (k : ℝ)*(10+(C).γ)+10 ∈ Icc (0 : ℝ) (C).duration := by
  have hk : (0 : ℝ)≤k := Nat.cast_nonneg k.val
  have hkN : (k : ℝ)+1 ≤ N := by exact_mod_cast k.isLt
  have hg := (C).γ_pos
  dsimp only [Calendar.duration,selectedCalendar]
  change 0 < (OmissionScale.gain R)^2 at hg
  constructor <;> constructor <;> nlinarith

theorem selected_error_margin (hc : 0 < c) :
    2*writeError P ((C).K P) (C).d ((C).N*(C).γ) (C).duration*(C).duration <
      (P).m^2*uniformAcquisition*c/32 := by
  have hNR : (0 : ℝ)<N := by exact_mod_cast hN
  have hT : (0 : ℝ)<11*N := by positivity
  have B := selected_practice_bounds hN S hβ hα
  have herr := selected_write_error hN S hβ hα
  have he0 := B.error_nonnegative.2.2.2
  have htime : (C).duration ≤ 11*(N : ℝ) := (C).duration_le
  have hm := (P).m_pos
  have hκ := uniformAcquisition_pos
  have hh := mul_lt_mul_of_pos_right herr hT
  have he : ((P).m^2*(uniformAcquisition*c/(64*(11*N))))*(11*N)=
      (P).m^2*uniformAcquisition*c/64 := by
    field_simp [ne_of_gt hT]
  rw [he] at hh
  have ht := mul_le_mul_of_nonneg_left htime he0
  linarith

theorem selected_block_estimate (k : Fin N) :
    let l := (k : ℝ)*(10+(C).γ)
    let r := l+10
    let w := mindRelation ((reference P (C).display).state (C).enter) 1 0
    |mindRelation ((reference P (C).display).state ((C).enter+r)) 1 0-
      mindRelation ((reference P (C).display).state ((C).enter+l)) 1 0-
      (P).m*w*blockNet β k (C).γ| ≤
        2*writeError P ((C).K P) (C).d ((C).N*(C).γ) (C).duration*(C).duration := by
  have B := selected_practice_bounds hN S hβ hα
  have hw := selected_positive hN S hβ hα
    (t := (C).enter) ⟨(C).enter_gt_one.le,by
      dsimp only [Calendar.enter,Calendar.ceiling]
      nlinarith [Nat.cast_nonneg N (α := ℝ)]⟩ 1 0
  have hκ := uniformAcquisition_pos
  have hm := (P).m_pos
  have ht := selected_block_times hN S k
  exact B.block_error ht.1 ht.2 (by nlinarith)

/-- Every actual finite presentation block has the claimed reference
direction. No activity, trace, self-prediction or gap write is frozen. -/
theorem selected_decrease (hc : 0 < c) (hb : β = 1 / 2) (k : Fin N) :
    let l := (k : ℝ)*(10+(C).γ)
    mindRelation ((reference P (C).display).state ((C).enter+l+10)) 1 0 <
      mindRelation ((reference P (C).display).state ((C).enter+l)) 1 0 := by
  let w := mindRelation ((reference P (C).display).state (C).enter) 1 0
  have hw : (P).m*uniformAcquisition/2<w :=
    selected_positive hN S hβ hα ⟨(C).enter_gt_one.le,by
      dsimp only [Calendar.enter,Calendar.ceiling]
      nlinarith [Nat.cast_nonneg N (α := ℝ)]⟩ 1 0
  have hm := (P).m_pos
  have hκ := uniformAcquisition_pos
  have hw0 : 0<w := by nlinarith
  have hb' : c/2 < -blockNet β k (C).γ := by simpa only [hb,selectedCalendar] using (S.blocks k).1
  have hp := mul_lt_mul_of_pos_left hb' (mul_pos hm hw0)
  have hp' := mul_lt_mul_of_pos_right hw (show 0<(P).m*c/2 by positivity)
  have he := (abs_le.mp (selected_block_estimate hN S hβ hα k)).2
  have hmargin := selected_error_margin hN S hβ hα hc
  dsimp only at he ⊢
  change mindRelation ((reference P (C).display).state _) 1 0-
      mindRelation ((reference P (C).display).state _) 1 0-
      (P).m*w*blockNet β k (C).γ ≤ _ at he
  rw [show (C).enter+((k : ℝ)*(10+(C).γ)+10)=
    (C).enter+(k : ℝ)*(10+(C).γ)+10 by ring] at he
  nlinarith

theorem selected_increase (hc : 0 < c) (hb : β = 9 / 10) (k : Fin N) :
    let l := (k : ℝ)*(10+(C).γ)
    mindRelation ((reference P (C).display).state ((C).enter+l)) 1 0 <
      mindRelation ((reference P (C).display).state ((C).enter+l+10)) 1 0 := by
  let w := mindRelation ((reference P (C).display).state (C).enter) 1 0
  have hw : (P).m*uniformAcquisition/2<w :=
    selected_positive hN S hβ hα ⟨(C).enter_gt_one.le,by
      dsimp only [Calendar.enter,Calendar.ceiling]
      nlinarith [Nat.cast_nonneg N (α := ℝ)]⟩ 1 0
  have hm := (P).m_pos
  have hκ := uniformAcquisition_pos
  have hw0 : 0<w := by nlinarith
  have hb' : c/2 < blockNet β k (C).γ := by simpa only [hb,selectedCalendar] using (S.blocks k).2
  have hp := mul_lt_mul_of_pos_left hb' (mul_pos hm hw0)
  have hp' := mul_lt_mul_of_pos_right hw (show 0<(P).m*c/2 by positivity)
  have he := (abs_le.mp (selected_block_estimate hN S hβ hα k)).1
  have hmargin := selected_error_margin hN S hβ hα hc
  dsimp only at he ⊢
  change -(2*writeError P ((C).K P) (C).d ((C).N*(C).γ) (C).duration*(C).duration) ≤
    mindRelation ((reference P (C).display).state _) 1 0-
      mindRelation ((reference P (C).display).state _) 1 0-
      (P).m*w*blockNet β k (C).γ at he
  rw [show (C).enter+((k : ℝ)*(10+(C).γ)+10)=
    (C).enter+(k : ℝ)*(10+(C).γ)+10 by ring] at he
  nlinarith

end
end MindFormal.A595Carried.Omission
