import MindFormal.Example.A595Carried.OmissionFamily

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory OmissionLeading
open scoped NNReal

variable {N : ℕ} (F : Family N) (β : BindingInterval)

def Family.entry : ℝ :=
  mindRelation ((reference (F.parameters β) F.calendar.display).state F.calendar.enter) 1 0

theorem Family.entry_lower : OmissionScale.gain F.R*uniformAcquisition/2 < F.entry β :=
  selected_positive F.N_pos F.choice β.property (by norm_num : (0 : ℝ) ≤ 1)
    ⟨F.calendar.enter_gt_one.le,F.times.1.2⟩ 1 0

theorem Family.entry_pos : 0 < F.entry β := by
  have hh := F.entry_lower β
  have hm := OmissionScale.gain_pos F.R
  have hk := uniformAcquisition_pos
  nlinarith

def Family.allowance : ℝ :=
  min (OmissionScale.gain F.R*uniformAcquisition/256)
    ((OmissionScale.gain F.R)^2*uniformAcquisition*F.c/64)

theorem Family.allowance_pos : 0 < F.allowance := by
  have hm := OmissionScale.gain_pos F.R
  have hk := uniformAcquisition_pos
  have hc := F.c_pos
  exact lt_min (by positivity) (by positivity)

def Family.awareness (aware : Bool) : ℝ := if aware then F.entry β/8 else F.entry β/2

theorem Family.awareness_pos (aware : Bool) : 0 < F.awareness β aware := by
  have hw := F.entry_pos β
  cases aware <;> simp only [Family.awareness,Bool.false_eq_true,ite_false,ite_true]
    <;> positivity

def Family.variant (aware : Bool) : Parameters :=
  (F.parameters β).withAwareness (F.awareness β aware) (F.awareness_pos β aware).le

theorem Family.variant_reference (aware : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) F.horizon) :
    (reference (F.variant β aware) F.calendar.display).state t =
      (reference (F.parameters β) F.calendar.display).state t := by
  exact awareness_reference (F.parameters β) F.calendar.display (F.awareness β aware)
    (F.awareness_pos β aware).le F.horizon F.horizon_pos
    (by norm_num only; exact F.small β) t ht

theorem Family.practice_time {t : ℝ} (ht : t ∈ Icc (0 : ℝ) F.calendar.duration) :
    F.calendar.enter+t ∈ Icc (0 : ℝ) F.horizon := by
  constructor <;> linarith [F.times.1.1,F.times.2.2,ht.1,ht.2]

/-- The awareness clearance is order m, independently of the smaller
order m squared relation allowance. The threshold uses the derived acquired
link, and changing it leaves the complete native reference unchanged. -/
theorem Family.read_transfer (X : ℝ → State 2)
    (hx : ∀ t ∈ Icc (0 : ℝ) F.horizon,
      ‖X t - (reference (F.parameters β) F.calendar.display).state t‖ ≤ F.allowance) :
    mindActivity (X F.calendar.enter) 1 < F.awareness β true ∧
      F.awareness β true < mindActivity (X (F.calendar.enter+10)) 1 ∧
      ∀ t ∈ Icc (0 : ℝ) F.calendar.duration,
        mindActivity (X (F.calendar.enter+t)) 1 < F.awareness β false := by
  let P := F.parameters β
  let C := F.calendar
  let w := F.entry β
  have hw : P.m*uniformAcquisition/2 < w := F.entry_lower β
  have hw0 : 0 < w := F.entry_pos β
  have hm := P.m_pos
  have hk := uniformAcquisition_pos
  have hd := selected_tail_margin F.N_pos F.choice β.property (by norm_num : (0 : ℝ) ≤ 1)
  have hr := selected_read_error F.N_pos F.choice β.property (by norm_num : (0 : ℝ) ≤ 1)
  have B := selected_practice_bounds F.N_pos F.choice β.property (by norm_num : (0 : ℝ) ≤ 1)
  have he : F.allowance ≤ P.m*uniformAcquisition/256 := min_le_left _ _
  have hcoord (t : ℝ) (ht : t ∈ Icc (0 : ℝ) F.horizon) :
      |mindActivity (X t) 1-mindActivity ((reference P C.display).state t) 1| ≤ F.allowance := by
    simpa only [Real.norm_eq_abs,mindActivity,Pi.sub_apply,P,C] using
      (norm_le_pi_norm _ (.inr (.inl 1) : Coord 2)).trans (hx t ht)
  have h10 : (10 : ℝ) ∈ Icc (0 : ℝ) C.duration :=
    (selected_entry_times F.N_pos F.choice).2
  have hz : (3 : ℝ)/4 < Z1 10 := by
    have hh := exp_ten.1
    dsimp only [Z1]
    norm_num
    linarith
  have hzx := mul_lt_mul_of_pos_left hz (show 0 < w/4 by positivity)
  have hx0 := B.initial_activity 1
  have hx10 := abs_le.mp (B.receiver_lead h10 hw0.le)
  have he0 := abs_le.mp (hcoord _ F.times.1)
  have he10 := abs_le.mp (hcoord _ (F.practice_time h10))
  change mindActivity (X C.enter) 1 < w/8 ∧ w/8 < mindActivity (X (C.enter+10)) 1 ∧ _
  refine ⟨?_,?_,?_⟩
  · dsimp only [P,C,w,Family.parameters,Family.calendar,Family.entry] at *
    nlinarith
  · dsimp only [P,C,w,Family.parameters,Family.calendar,Family.entry] at *
    nlinarith
  intro t ht
  have hxt := (abs_le.mp (B.receiver_lead ht hw0.le)).2
  have het := (abs_le.mp (hcoord _ (F.practice_time ht))).2
  have hf := (omission_filter_bounds ht.1).2.2
  have hh := mul_le_mul_of_nonneg_left hf hw0.le
  change mindActivity (X (C.enter+t)) 1 < w/2
  dsimp only [P,C,w,Family.parameters,Family.calendar,Family.entry] at *
  nlinarith

theorem Family.positive_transfer (X : ℝ → State 2)
    (hx : ∀ t ∈ Icc (0 : ℝ) F.horizon,
      ‖X t - (reference (F.parameters β) F.calendar.display).state t‖ ≤ F.allowance) :
    ∀ t ∈ Icc 1 (F.horizon : ℝ),∀ i j,0 < mindRelation (X t) i j := by
  intro t ht i j
  have hr := selected_positive F.N_pos F.choice β.property (by norm_num : (0 : ℝ) ≤ 1) ht i j
  have he : F.allowance ≤ OmissionScale.gain F.R*uniformAcquisition/256 := min_le_left _ _
  have hc : |mindRelation (X t) i j-
      mindRelation ((reference (F.parameters β) F.calendar.display).state t) i j| ≤ F.allowance := by
    simpa only [Real.norm_eq_abs,mindRelation,Pi.sub_apply] using
      (norm_le_pi_norm _ (.inl (i,j) : Coord 2)).trans (hx t ⟨by linarith [ht.1],ht.2⟩)
  have hm := OmissionScale.gain_pos F.R
  have hk := uniformAcquisition_pos
  change OmissionScale.gain F.R*uniformAcquisition/2 < _ at hr
  dsimp only [Family.parameters,Family.calendar] at hc
  nlinarith [(abs_le.mp hc).1]

end
end MindFormal.A595Carried.Omission
