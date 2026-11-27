import MindFormal.Example.A595Carried.OpponentBounds
import MindFormal.Tools.A595Carried.OmissionScale

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Filter Topology
open OmissionLeading OmissionScale

def opponentTail (R : ℝ) : ℝ := 2*Real.exp 5*tail R
def opponentEntering (R : ℝ) : ℝ := 5*gain R*tail R*Real.exp 5
def opponentEnvelope (R : ℝ) : ℝ :=
  100*(1+Real.exp 5)*writePoly (gain R) (relation 2 R) (tail R) 0 2

theorem opponent_envelope (P : Parameters) (R : ℝ) (hR : 0 ≤ R) (hm : P.m = gain R) :
    opponentWriteError P (relation 2 R) (opponentTail R) (opponentEntering R) ≤ opponentEnvelope R := by
  have hg := (gain_pos R).le
  have ht : 0 ≤ tail R := by unfold tail; positivity
  have hk : 0 ≤ relation 2 R := by unfold relation horizon; positivity
  have he := (Real.exp_pos 5).le
  suffices 0 ≤ opponentEnvelope R-
      opponentWriteError P (relation 2 R) (opponentTail R) (opponentEntering R) by linarith
  dsimp only [opponentEnvelope,opponentWriteError,opponentReceiverError,opponentPredictionError,
    opponentRowError,opponentTail,opponentEntering,writePoly]
  rw [hm]
  ring_nf
  positivity

theorem opponent_error_limit :
    Tendsto (fun R ↦ (opponentEntering R+opponentEnvelope R)/(gain R)^2) atTop (𝓝 0) := by
  have hb := tail_ratio_limit.const_mul (5*Real.exp 5)
  have he := (write_ratio_limit 0 2).const_mul (100*(1+Real.exp 5))
  have hh := hb.add he
  simp only [mul_zero,zero_add,gap,zero_mul] at hh
  refine hh.congr fun R ↦ ?_
  dsimp only [opponentEntering,opponentEnvelope]
  field_simp [(gain_pos R).ne']

structure OpponentChoice (κ R : ℝ) : Prop where
  R_pos : 0 < R
  gain_small : gain R < 1
  target_small : 9*relation 2 R+(gain R)^2 < 1/12
  acquired_small : 4*relation 2 R*horizon 2 R < κ/2
  error_small : (opponentEntering R+opponentEnvelope R)/(gain R)^2 < κ*opponentGap/4

theorem exists_opponent_choice {κ : ℝ} (hκ : 0 < κ) : ∃ R, OpponentChoice κ R := by
  have htarget : Tendsto (fun R ↦ 9*relation 2 R+(gain R)^2) atTop (𝓝 0) := by
    simpa using ((relation_limit 2).const_mul 9).add (gain_limit.pow 2)
  have hacq : Tendsto (fun R ↦ 4*relation 2 R*horizon 2 R) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_assoc] using (relation_horizon_limit 2).const_mul 4
  have h : ∀ᶠ R : ℝ in atTop,
      0 < R ∧ gain R < 1 ∧ 9*relation 2 R+(gain R)^2 < 1/12 ∧
      4*relation 2 R*horizon 2 R < κ/2 ∧
      (opponentEntering R+opponentEnvelope R)/(gain R)^2 < κ*opponentGap/4 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      gain_limit.eventually_lt_const (by norm_num : (0 : ℝ) < 1),
      htarget.eventually_lt_const (by norm_num : (0 : ℝ) < 1/12),
      hacq.eventually_lt_const (show 0 < κ/2 from div_pos hκ (by norm_num)),
      opponent_error_limit.eventually_lt_const
        (show 0 < κ*opponentGap/4 by have hg := opponentGap_pos; positivity)]
      with R hR hm ht ha he
    exact ⟨hR,hm,ht,ha,he⟩
  obtain ⟨R,hR,hm,ht,ha,he⟩ := h.exists
  exact ⟨R,hR,hm,ht,ha,he⟩

end
end MindFormal.A595Carried.Omission
