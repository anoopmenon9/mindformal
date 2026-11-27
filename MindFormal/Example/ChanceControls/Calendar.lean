import MindFormal.Example.ChanceControls.Quiet
set_option linter.style.header false

/-! Separation of the finite query windows, and actual subthreshold reads
between the previous hit's release and the next prompt. -/
namespace MindFormal.ChanceControls.Native
noncomputable section
open Set MeasureTheory Protocol
open scoped NNReal

theorem query_mono {j k : Trial} (h : j.val ≤ k.val) : queryStart j ≤ queryStart k := by
  have hr : (j.val : ℝ) ≤ k.val := by exact_mod_cast h
  have hs : ((session j).val : ℝ) ≤ (session k).val := by
    exact_mod_cast (Nat.div_le_div_right h : j.val/80 ≤ k.val/80)
  dsimp [queryStart, washStart]
  linarith

theorem query_gap {j k : Trial} (h : j.val < k.val) : queryStart j + 1000 ≤ queryStart k := by
  have hr : (j.val : ℝ)+1 ≤ k.val := by exact_mod_cast h
  have hs : ((session j).val : ℝ) ≤ (session k).val := by
    exact_mod_cast (Nat.div_le_div_right h.le : j.val/80 ≤ k.val/80)
  dsimp [queryStart, washStart]
  linarith

theorem outside_query_response (p : Plan) {t : ℝ}
    (ht : ∀ j : Trial, t ∉ Ioc (queryStart j) (queryStart j + 1)) (i : Fin 2) :
    displayed p t (command i) = 0 := by
  by_cases h : ∃ j : Trial, t ∈ stageWindow j
  · obtain ⟨j,hj⟩ := h
    rw [displayed_at p hj]
    have hs : t ≤ queryStart j := by
      by_contra hn
      exact ht j ⟨lt_of_not_ge hn, hj.2⟩
    simp only [decide_eq_false (not_lt_of_ge hs)]
    exact support_response_prep p j i
  · rw [displayed_off p (by simpa only [not_exists] using h)]
    rfl

theorem first_response_off (p : Plan) {t : ℝ} (ht : t < queryStart 0) (i : Fin 2) :
    displayed p t (command i) = 0 := by
  apply outside_query_response p
  intro j hj
  have h := query_mono (j := 0) (k := j) (Nat.zero_le _)
  linarith [hj.1]

theorem between_response_off (p : Plan) {j k : Trial} (hjk : k.val = j.val + 1)
    {t : ℝ} (ht : t ∈ Ioc (queryStart j + 1) (queryStart k)) (i : Fin 2) :
    displayed p t (command i) = 0 := by
  apply outside_query_response p
  intro l hl
  by_cases hlj : l.val ≤ j.val
  · have h := query_mono hlj
    linarith [ht.1, hl.2]
  · have h := query_mono (j := k) (k := l) (by omega)
    linarith [ht.2, hl.1]

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
  (z : Preparation) (p : Plan) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (experiment G hG z p) ω

theorem first_quiet_score (hω : GoodRun G hG z p ω) {t : ℝ}
    (ht : t ∈ Ico 0 (queryStart 0)) (i : Fin 2) :
    (R).reads.scores false ((R).realPath t) (command i) < 1/20 := by
  have htH := trial_horizon 0 ⟨by norm_num [washStart, session]; exact ht.1,
    by linarith [ht.2]⟩
  have hu := ((R).activity_from_bounds (command i) (by norm_num) ht.1
    (lo := 0) (hi := 1/10^12) (by norm_num) (by norm_num) (by norm_num)
    (b := 2*allowance) (by norm_num [allowance])
    (fun s hs ↦ ⟨((R).target_bounds _ s).1,
      quiet_response G hG z p ω hω ⟨hs.1.le, hs.2.trans htH.2⟩ i
        (first_response_off p (hs.2.trans_lt ht.2) i)⟩)
    (fun s hs ↦ noise_increment G hG z p ω hω ⟨le_rfl, by norm_num [horizon]⟩
      ⟨hs.1, hs.2.trans htH.2⟩ _)).2
  have hz : mindActivity ((R).state 0) (command i) = 0 := by
    rw [physicalGlobal_state_zero]
    rfl
  rw [nu_eq, hz] at hu
  dsimp only [referenceActivity] at hu
  norm_num only [zero_sub, one_mul, neg_one_mul, sub_zero] at hu
  have he := (Real.exp_pos (-t)).le
  have hr := (abs_le.mp (read_error G hG z p ω hω htH (command i))).2
  norm_num [allowance] at hu
  nlinarith

theorem between_quiet_score (hω : GoodRun G hG z p ω) {j k : Trial}
    (hjk : k.val = j.val + 1) {t : ℝ}
    (ht : t ∈ Ico (queryStart j + 10) (queryStart k)) (i : Fin 2) :
    (R).reads.scores false ((R).realPath t) (command i) < 1/20 := by
  let a := queryStart j + 1
  have haH := trial_horizon j ⟨by dsimp [queryStart]; linarith, le_rfl⟩
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨by linarith [haH.1, ht.1], ht.2.le.trans
      ((trial_horizon k ⟨by dsimp [queryStart]; linarith, by linarith⟩).2)⟩
  have hx := decay_nine (R) (command i) (nu_eq G hG z p ω) haH.1 (by linarith [ht.1])
    (by norm_num [allowance] : 0 ≤ 2*allowance) (by norm_num [allowance])
    ((le_abs_self _).trans ((box_arrays (hω.2 a haH).1).2.1 _))
    (fun s hs ↦ quiet_response G hG z p ω hω
      ⟨haH.1.trans hs.1.le, hs.2.trans htH.2⟩ i
      (between_response_off p hjk ⟨hs.1, hs.2.trans ht.2.le⟩ i))
    (fun s hs ↦ noise_increment G hG z p ω hω haH
      ⟨haH.1.trans hs.1, hs.2.trans htH.2⟩ _)
  have hr := (abs_le.mp (read_error G hG z p ω hω htH (command i))).2
  linarith

end
end MindFormal.ChanceControls.Native
