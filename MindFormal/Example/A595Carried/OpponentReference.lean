import MindFormal.Example.A595Carried.OpponentPrepared

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open OmissionScale OmissionLeading

namespace OpponentFamily
variable (F : OpponentFamily)

theorem reference_negative : mindRelation ((reference F.parameters F.display).state F.H) 1 2 < 0 := by
  let P := F.parameters
  let D := F.display
  let w := mindRelation ((reference P D).state F.cueStart) 1 0
  let x := mindActivity ((reference P D).state F.cueStart) 2
  let r := mindTrace ((reference P D).state F.cueStart) 2 ()
  have htime : F.cueStart ∈ Icc (1 : ℝ) F.H := by
    constructor <;> linarith [F.times.1,F.times.2.1,F.times.2.2]
  have hw : P.m*opponentAcquisition/2 < w := F.acquired htime 1 0 (by decide) (by decide)
  have hm := P.m_pos
  have hκ := opponentAcquisition_pos
  have hgap := opponentGap_pos
  have hw0 : 0 ≤ w := (by positivity : 0 ≤ P.m*opponentAcquisition/2).trans hw.le
  have he := (abs_le.mp (F.practice_bounds.endpoint_error hw0)).2
  have hfun : (fun t ↦ opponentRate P.β x r t)=fun t ↦ carriedPresence x r t*(Z1 t/8-Z0 t/4) := by
    funext t
    change carriedPresence x r t*((1/2)*Z1 t/4-(1-1/2)*Z0 t/2)=_
    ring
  have hi : (∫ t in (0 : ℝ)..1,opponentRate P.β x r t) ≤ -opponentGap := by
    rw [hfun]
    exact opponent_integral F.primed_activity.le F.primed_trace
  have hi' := mul_le_mul_of_nonneg_left hi (mul_nonneg hm.le hw0)
  have hstart := (le_abs_self (mindRelation ((reference P D).state F.cueStart) 1 2)).trans
    F.practice_bounds.initial_column
  have herr := opponent_envelope P F.R F.choice.R_pos.le rfl
  have hsmall := (div_lt_iff₀ (sq_pos_of_pos (gain_pos F.R))).mp F.choice.error_small
  have hmargin := mul_lt_mul_of_pos_right hw (mul_pos hm hgap)
  dsimp only [w,P,D] at he hi' hstart hmargin
  rw [F.times.2.2] at he
  change opponentWriteError F.parameters F.K (opponentTail F.R) (opponentEntering F.R) ≤ _ at herr
  change opponentEntering F.R+opponentEnvelope F.R <
    (opponentAcquisition*opponentGap/4)*F.parameters.m^2 at hsmall
  nlinarith

theorem reference_sender_active : 0 < mindActivity ((reference F.parameters F.display).state F.H) 2 := by
  let B := F.practice_bounds
  let x := mindActivity ((reference F.parameters F.display).state F.cueStart) 2
  have hh := expConv_mono (x₀ := x) (x₀' := x) (T := fun _ : ℝ ↦ 0)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1) le_rfl
    intervalIntegrable_const (B.shifted_target_integrable (by norm_num : (0 : ℝ) ≤ 1) 2)
    (fun _ _ ↦ le_max_right _ _)
  rw [← reference_activity_restart F.parameters F.display
    (by linarith [F.times.1,F.times.2.1] : 0 ≤ F.cueStart) (by norm_num : (0 : ℝ) ≤ 1) 2,
    F.times.2.2,conv_const,zero_mul,add_zero] at hh
  exact (mul_pos (Real.exp_pos _) F.primed_activity).trans_le hh

theorem reference_opposition :
    mindRelation ((reference F.parameters F.display).state F.H) 1 2*
      mindActivity ((reference F.parameters F.display).state F.H) 2 < 0 :=
  mul_neg_of_neg_of_pos F.reference_negative F.reference_sender_active

end OpponentFamily
end
end MindFormal.A595Carried.Omission
