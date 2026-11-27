import MindFormal.Example.A640ImaginedGoal.Continuity
set_option linter.style.header false

/-! Strict source margins on one common finite neighborhood. Compact-time
residence is established separately from the original stochastic equations. -/
namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set Filter
open scoped Topology

def ActionSafe (s : State) : Prop :=
  65 / 1000 < outputSlope 1 s ∧ outputSlope 1 s < 76 / 1000 ∧
  outputSlope 3 s < -(3 / 100) ∧
  mindActivity (field false 1 (before false) (onlyPulse 0) s) 0 < -(1 / 5) ∧
  1 / 50 < mindActivity (field false 3 (before false) (onlyPulse 0) s) 0 ∧
  1 / 4 < mindRelation s 1 0

theorem action_safe_initial : ActionSafe (initial false 0) := by
  rcases action_output_slopes 0 with ⟨hl, hh⟩
  rcases action_goal_slopes 0 with ⟨hgl, hgh⟩
  norm_num [ActionSafe, hl, hh, hgl, hgh, mindRelation, initial]

theorem action_safe_open : IsOpen {s | ActionSafe s} := by
  exact (isOpen_lt continuous_const (outputSlope_continuous 1)).inter
    ((isOpen_lt (outputSlope_continuous 1) continuous_const).inter
    ((isOpen_lt (outputSlope_continuous 3) continuous_const).inter
    ((isOpen_lt ((continuous_apply _).comp
      (field_continuous false 1 (before false) (onlyPulse 0))) continuous_const).inter
    ((isOpen_lt continuous_const ((continuous_apply _).comp
      (field_continuous false 3 (before false) (onlyPulse 0)))).inter
    (isOpen_lt continuous_const (continuous_apply _))))))

theorem action_neighborhood : ∃ δ : ℝ, 0 < δ ∧
    ∀ s, ‖s - initial false 0‖ < δ → ActionSafe s := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (action_safe_open.mem_nhds action_safe_initial)
  exact ⟨δ, hδ, fun s hs ↦ hball (by simpa only [Metric.mem_ball, dist_eq_norm] using hs)⟩

theorem tanh_one_lower : 7 / 10 < Real.tanh 1 := by
  have he : 27 / 10 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hep := Real.exp_pos (1 : ℝ)
  rw [Real.tanh_eq, Real.exp_neg]
  apply (lt_div_iff₀ (by positivity : 0 < Real.exp 1 + (Real.exp 1)⁻¹)).mpr
  have hinv : (Real.exp 1)⁻¹ < 10 / 27 := by
    convert one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 27 / 10) he using 1 <;>
      norm_num [one_div]
  linarith

def AccessSafe (s : State) : Prop :=
  12 / 100 < target true 1 (after true) (onlyPulse 2) s 0 ∧
  12 / 100 < target true 3 (after true) (onlyPulse 2) s 0 ∧
  45 / 100 < target true 1 (after true) (onlyPulse 0) s 0 ∧
  45 / 100 < target true 3 (after true) (onlyPulse 0) s 0 ∧
  mindActivity s 0 < 101 / 1000 ∧
  3 / 2 < attentionScore true s 0 ∧
  attentionScore true s 1 < 3 / 5 ∧ attentionScore true s 2 < 3 / 5

theorem access_safe_initial : AccessSafe (initial true 0) := by
  rcases access_targets with ⟨ha, hb, hc, hd⟩
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · norm_num [mindActivity, initial]
  · norm_num [attentionScore, mindActivity, mindValue, initial]
    linarith [tanh_one_lower]
  · norm_num [attentionScore, mindActivity, mindValue, initial]
  · norm_num [attentionScore, mindActivity, mindValue, initial]

theorem access_safe_open : IsOpen {s | AccessSafe s} := by
  exact (isOpen_lt continuous_const (target_continuous true 1 (after true) (onlyPulse 2) 0)).inter
    ((isOpen_lt continuous_const (target_continuous true 3 (after true) (onlyPulse 2) 0)).inter
    ((isOpen_lt continuous_const (target_continuous true 1 (after true) (onlyPulse 0) 0)).inter
    ((isOpen_lt continuous_const (target_continuous true 3 (after true) (onlyPulse 0) 0)).inter
    ((isOpen_lt (continuous_apply _) continuous_const).inter
    ((isOpen_lt continuous_const (attentionScore_continuous true 0)).inter
    ((isOpen_lt (attentionScore_continuous true 1) continuous_const).inter
    (isOpen_lt (attentionScore_continuous true 2) continuous_const)))))))

theorem access_neighborhood : ∃ δ : ℝ, 0 < δ ∧
    ∀ s, ‖s - initial true 0‖ < δ → AccessSafe s := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (access_safe_open.mem_nhds access_safe_initial)
  exact ⟨δ, hδ, fun s hs ↦ hball (by simpa only [Metric.mem_ball, dist_eq_norm] using hs)⟩

theorem initial_change (access : Bool) (h : ℝ) :
    ‖initial access h - initial access 0‖ ≤ |h| / 100 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ |h| / 100)).mpr
  intro c
  rw [Real.norm_eq_abs]
  cases access <;> rcases c with ⟨i, j⟩ | (i | (⟨i, b, t⟩ | ⟨i, l⟩))
  all_goals simp only [Pi.sub_apply, initial]
  all_goals first | (norm_num; positivity) | skip
  fin_cases i <;> norm_num
  all_goals first | positivity |
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100)]

end
end MindFormal.A640ImaginedGoal
