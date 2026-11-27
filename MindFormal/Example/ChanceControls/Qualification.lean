import MindFormal.Example.ChanceControls.Calendar
import MindFormal.Example.ChanceControls.Contrast
set_option linter.style.header false

/-! Every one of the 400 prompts has a qualified physical response by
its deadline. This uses the complete pool and the inactive-direction
washout, including the seven noncritical pairs and all filler repeats. -/
namespace MindFormal.ChanceControls.Native
noncomputable section
open Set MeasureTheory Protocol
open scoped NNReal

theorem higher_prize_lower (q : Pair) : (17/4 : ℝ) ≤ prize (high q) := by
  fin_cases q <;> norm_num [prize, high]

theorem high_support (p : Plan) (j : Trial) :
    support p j true (command (position (side p j) 0)) =
      1/5+(1/100)*prize (high (pair p j)) := by
  cases hs : side p j <;> simp [support, command, gamble, position, hs]
  all_goals ring

theorem ideal_input_ge (z : Preparation) (u : Content → ℝ)
    (s : MindState Content 2 Unit Unit) (hs : PhysicalMindState s) (i : Content) :
    u i ≤ idealInputs z u s i := by
  unfold idealInputs
  split_ifs <;> nlinarith [mul_nonneg (chi_bounds z).1 (hs.1 2),
    mul_nonneg (chi_bounds z).1 (hs.1 3)]

theorem exp_one_three_eighths : Real.exp (-1 : ℝ) < 3/8 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
  norm_num [Finset.sum_range_succ] at h
  rw [Real.exp_neg]
  simpa only [one_div] using
    (one_div_lt (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 3/8)).mpr (by linarith)

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
  (z : Preparation) (p : Plan) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (experiment G hG z p) ω

theorem high_target_lower (hω : GoodRun G hG z p ω) (j : Trial) {t : ℝ}
    (ht : t ∈ Ioc (queryStart j) (queryStart j + 1)) :
    (807/10000 : ℝ) ≤ (R).target (command (position (side p j) 0)) t := by
  have htH := trial_horizon j ⟨by dsimp [queryStart] at *; linarith [ht.1], ht.2⟩
  let s := (R).state t
  let J := idealInputs z (support p j true) s
  have hsum : mindActivity s 2+mindActivity s 3 ≤ 101/1000+1/10^10 := by
    rw [contrast_pair_sum (side p j)]
    have ha := contrast_activity G hG z p ω hω htH (side p j)
    have hb := inactive_activity G hG z p ω hω j
      ⟨by dsimp [prepStart, queryStart] at *; linarith [ht.1], ht.2⟩
    linarith
  have hx : 0 ≤ mindActivity s 2+mindActivity s 3 :=
    add_nonneg (((R).realPath t).property.1 2) (((R).realPath t).property.1 3)
  have hχ := chi_bounds z
  have hP : MindFormal.pool (3/5) J ≤ 134051/100000 := by
    rw [show MindFormal.pool (3/5) J = Protocol.pool (pair p j)+
      chi z*(mindActivity s 2+mindActivity s 3) from support_pool z p j true s]
    have hp := (table_bounds (pair p j)).2.2.2.2.2
    nlinarith
  have hJ0 := ideal_nonnegative z (support p j true) s
    (fun k ↦ (support_bounds p j true k).1) ((R).realPath t).property
  have hP0 : 0 < MindFormal.pool (3/5) J := pool_pos _ _ (by norm_num) hJ0
  have hJi : (97/400 : ℝ) ≤ J (command (position (side p j) 0)) := by
    have hi := ideal_input_ge z (support p j true) s ((R).realPath t).property
      (command (position (side p j) 0))
    rw [high_support] at hi
    have hm := higher_prize_lower (pair p j)
    dsimp only [J]
    linarith
  have hT : (807/10000 : ℝ)+1/10^12 ≤ normalizedTarget (3/5) (1/10) J
      (command (position (side p j) 0)) := by
    apply le_max_of_le_left
    rw [le_sub_iff_add_le, le_div_iff₀ hP0]
    nlinarith
  have he := (abs_le.mp (target_error G hG z p ω hω htH
    (command (position (side p j) 0)))).1
  rw [displayed_query p j ht] at he
  change -(1/10^12 : ℝ) ≤ (R).target (command (position (side p j) 0)) t-
    normalizedTarget (3/5) (1/10) J (command (position (side p j) 0)) at he
  linarith

theorem qualified_deadline (hω : GoodRun G hG z p ω) (j : Trial) :
    (1/20 : ℝ) < (R).reads.scores false ((R).realPath (queryStart j+1))
      (command (position (side p j) 0)) := by
  have haH := trial_horizon j (t := queryStart j)
    ⟨by dsimp [queryStart]; linarith, by linarith⟩
  have htH := trial_horizon j ⟨by dsimp [queryStart]; linarith, le_rfl⟩
  have hu := ((R).activity_from_bounds (command (position (side p j) 0)) haH.1
    (by linarith : queryStart j ≤ queryStart j+1)
    (lo := 807/10000) (hi := 1) (by norm_num) (by norm_num) (by norm_num)
    (b := 2*allowance) (by norm_num [allowance])
    (fun s hs ↦ ⟨high_target_lower G hG z p ω hω j hs,
      ((R).target_bounds _ s).2.le.trans (by
        change 1-mind.activity.g ≤ 1
        norm_num [mind, data, RationalMind.toInstance])⟩)
    (fun s hs ↦ noise_increment G hG z p ω hω haH
      (trial_horizon j ⟨by dsimp [queryStart] at *; linarith [hs.1], hs.2⟩) _)).1
  rw [nu_eq] at hu
  dsimp only [referenceActivity] at hu
  norm_num only [add_sub_cancel_left, one_mul, mul_one] at hu
  have hx0 := ((R).realPath (queryStart j)).property.1 (command (position (side p j) 0))
  change 0 ≤ mindActivity ((R).state (queryStart j)) (command (position (side p j) 0)) at hx0
  have he := exp_one_three_eighths
  have he0 := (Real.exp_pos (-1 : ℝ)).le
  have hp := mul_nonneg hx0 he0
  have hr := (abs_le.mp (read_error G hG z p ω hω htH
    (command (position (side p j) 0)))).1
  norm_num [allowance] at hu
  nlinarith

end
end MindFormal.ChanceControls.Native
