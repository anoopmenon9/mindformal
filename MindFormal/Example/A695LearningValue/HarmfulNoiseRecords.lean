import MindFormal.Example.A695LearningValue.HarmfulNoisePrefix

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Harmful
noncomputable section
open Set MeasureTheory ProbabilityTheory RetellingSeparation
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

theorem actual_guard_formula (eps : ℝ) (heps : 0 < eps)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (t : ℝ) (i : Fin 3) :
    (actual eps heps G hG ω).reads.guards true ((actual eps heps G hG ω).realPath t) i =
      min (mindActivity ((actual eps heps G hG ω).state t) i-1/40)
        ((actual eps heps G hG ω).reads.scores true
          ((actual eps heps G hG ω).realPath t) i+7) := by
  change min (mindActivity ((actual eps heps G hG ω).state t) i-((1/40:ℚ):ℝ))
    ((actual eps heps G hG ω).reads.scores true
      ((actual eps heps G hG ω).realPath t) i-(-7)) = _
  norm_num

theorem noisy_focus_slot (eps : ℝ) (heps : 0 < eps) (H : ℝ≥0) (hH : (H : ℝ) ≤ horizon)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (noiseData eps heps G hG).Good ω)
    {dw : ℝ} (hdw : 0 ≤ dw)
    (hdriver : ∀ t : ℝ≥0, t ≤ H → ‖(actual eps heps G hG ω).driver t‖ ≤ dw)
    (hclose : corridorError H recordRadius dw < recordRadius)
    (m : ℕ) (hm : m < 3) (hmH : (m : ℝ) * (fixedPause : ℝ) ≤ H) :
    (((actual eps heps G hG ω).native H true).search m).event =
      some ((m : ℝ) * (fixedPause : ℝ),turn m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    let D := actual eps heps G hG ω
    let S := D.native H true
    let T := (R 1 fixedPause).native H true
    have hprev (k : ℕ) (hk : k < m) : (S.search k).event = some ((k : ℝ) * (fixedPause : ℝ),turn
      k) := by
      apply ih k hk (hk.trans hm)
      have hh : (k : ℝ) ≤ m := by exact_mod_cast hk.le
      exact (mul_le_mul_of_nonneg_right hh fixedPause.property.1.le).trans hmH
    have heq (k : ℕ) (hk : k < m) : (S.search k).event = (T.search k).event := by
      rw [hprev k hk]
      exact (native_focus_slot 1 fixedPause H k (hk.trans hm) (by
        have hh : (k : ℝ) ≤ m := by exact_mod_cast hk.le
        exact (mul_le_mul_of_nonneg_right hh fixedPause.property.1.le).trans hmH)).symm
    have hp : ∀ s ∈ Ioo 0 ((m : ℝ) * (fixedPause : ℝ)), D.pulse s = (R 1 fixedPause).pulse s := by
      intro s hs
      have hsH : s ∈ Icc 0 (H : ℝ) := ⟨hs.1.le,hs.2.le.trans hmH⟩
      funext i
      rw [physicalGlobal_native_focus_field D H s hsH i,
        physicalGlobal_native_focus_field (R 1 fixedPause) H s hsH i]
      exact native_prefix_pulse_eq S T m heq (by
        change s < (m : ℝ) * (fixedPause : ℝ)
        linarith [hs.2]) i
    have hc := prefix_close eps heps H G hG ω hg recordRadius_positive.le hdw hdriver hclose
      (b := ⟨(m : ℝ) * (fixedPause : ℝ),by have hh := fixedPause.property.1; positivity⟩)
      hmH hp ((m : ℝ) * (fixedPause : ℝ)) ⟨by have hh := fixedPause.property.1; positivity,le_rfl⟩
    have hact (i : Fin 3) :
        |mindActivity (D.state ((m : ℝ) * (fixedPause : ℝ))) i-x 1 fixedPause i ((m : ℝ) *
          (fixedPause : ℝ))| < 1/100 :=
      ((norm_le_pi_norm (D.state ((m : ℝ) * (fixedPause : ℝ))-(R 1 fixedPause).state ((m : ℝ) *
        (fixedPause : ℝ)))
        (.inr (.inl i))).trans hc).trans_lt (hclose.trans_le recordRadius_small)
    have hscore (i : Fin 3) :
        |D.reads.scores true (D.realPath ((m : ℝ) * (fixedPause : ℝ))) i-
          (R 1 fixedPause).reads.scores true ((R 1 fixedPause).realPath ((m : ℝ) * (fixedPause :
            ℝ))) i| ≤ 1/100 :=
      (score_difference D rfl _ i).trans
        ((mul_le_mul_of_nonneg_left (hc.trans hclose.le) scoreLip.coe_nonneg).trans
          score_radius_small)
    have hrel : S.release m = (m : ℝ) * (fixedPause : ℝ) := by
      cases m with
      | zero => simpa using S.initial_release
      | succ k =>
        rw [S.next_release k _ _ (hprev k (Nat.lt_succ_self k))]
        change (k : ℝ) * (fixedPause : ℝ)+(fixedPause : ℝ)=((k+1:ℕ):ℝ) * (fixedPause : ℝ)
        push_cast
        ring
    let l : Fin 4 := ⟨m,by omega⟩
    have hwin : (R 1 fixedPause).reads.scores true
        ((R 1 fixedPause).realPath ((m : ℝ) * (fixedPause : ℝ))) (turn m) = -3*(m : ℝ)+1 := by
      have hh := score_at_release 1 fixedPause l (turn m)
      simpa [HoldingClock.score,HoldingClock.bonus,hm,turn,choose,l] using hh
    have hm2 : (m : ℝ) ≤ 2 := by exact_mod_cast (show m ≤ 2 by omega)
    apply event_at_release (S.search m) hrel hmH (turn m)
    · rw [actual_guard_formula]
      apply le_min
      · have ha := (abs_lt.mp (hact (turn m))).1
        have ht0 : 0 ≤ (m : ℝ) * (fixedPause : ℝ) := by
          have hp := fixedPause.property.1
          positivity
        linarith [(early_lower 1 fixedPause (turn m) ht0 (hmH.trans hH)).1]
      · have hs := (abs_le.mp (hscore (turn m))).1
        linarith
    · intro j hj _
      have hr : (R 1 fixedPause).reads.scores true
          ((R 1 fixedPause).realPath ((m : ℝ) * (fixedPause : ℝ))) j = -3*(m : ℝ) := by
        have hh := score_at_release 1 fixedPause l j
        have hj' : j ≠ choose l := hj
        simpa [HoldingClock.score,HoldingClock.bonus,hj',l] using hh
      have hs := (abs_le.mp (hscore (turn m))).1
      have ht := (abs_le.mp (hscore j)).2
      change D.reads.scores true (D.realPath ((m : ℝ) * (fixedPause : ℝ))) j <
        D.reads.scores true (D.realPath ((m : ℝ) * (fixedPause : ℝ))) (turn m)
      linarith

/-- The first hypothetical extra event supplies its own causal prefix.
The resulting score estimate contradicts attainment, proving absence rather
than assuming the stopped record in the noise estimate. -/
theorem noisy_stop (eps : ℝ) (heps : 0 < eps) (H : ℝ≥0) (hH : (H : ℝ) ≤ horizon)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (noiseData eps heps G hG).Good ω)
    {dw : ℝ} (hdw : 0 ≤ dw)
    (hdriver : ∀ t : ℝ≥0, t ≤ H → ‖(actual eps heps G hG ω).driver t‖ ≤ dw)
    (hclose : corridorError H recordRadius dw < recordRadius) :
    (((actual eps heps G hG ω).native H true).search 3).event = none := by
  let D := actual eps heps G hG ω
  let S := D.native H true
  let T := (R 1 fixedPause).native H true
  cases he : (S.search 3).event with
  | none => rfl
  | some z =>
    obtain ⟨t,i⟩ := z
    have hl := native_event_time_lower S 3 t i he
    change (3:ℝ) * (fixedPause : ℝ) ≤ t at hl
    have ht : (horizon : ℝ) ≤ t := hl
    have ha := (S.search 3).attained t i he
    have heq (k : ℕ) (hk : k < 3) : (S.search k).event = (T.search k).event := by
      have hkH : (k : ℝ) * (fixedPause : ℝ) ≤ H := by
        have hkr : (k : ℝ) ≤ 3 := by exact_mod_cast hk.le
        exact ((mul_le_mul_of_nonneg_right hkr fixedPause.property.1.le).trans hl).trans ha.2.1
      rw [noisy_focus_slot eps heps H hH G hG ω hg hdw hdriver hclose k hk hkH,
        native_focus_slot 1 fixedPause H k hk hkH]
    have hn : (T.search 3).event = none := by
      rw [native_focus_record 1 fixedPause H hH]
      norm_num
    have hp : ∀ s ∈ Ioo 0 t, D.pulse s = (R 1 fixedPause).pulse s := by
      intro s hs
      have hsH : s ∈ Icc 0 (H : ℝ) := ⟨hs.1.le,hs.2.le.trans ha.2.1⟩
      funext j
      rw [physicalGlobal_native_focus_field D H s hsH j,
        physicalGlobal_native_focus_field (R 1 fixedPause) H s hsH j]
      exact native_pulse_eq_before_current S T 3 heq he hn hs.2 j
    have hc := prefix_close eps heps H G hG ω hg recordRadius_positive.le hdw hdriver hclose
      (b := ⟨t,by linarith⟩) ha.2.1 hp t ⟨by linarith,le_rfl⟩
    have hscore : |D.reads.scores true (D.realPath t) i-
        (R 1 fixedPause).reads.scores true ((R 1 fixedPause).realPath t) i| ≤ 1/100 :=
      (score_difference D rfl _ i).trans
        ((mul_le_mul_of_nonneg_left (hc.trans hclose.le) scoreLip.coe_nonneg).trans
          score_radius_small)
    have hq := ha.2.2
    change 0 ≤ D.reads.guards true (D.realPath t) i at hq
    rw [actual_guard_formula] at hq
    have hnonneg := (le_min_iff.mp hq).2
    have hupper := (abs_le.mp hscore).2
    have htime : t = (horizon : ℝ) := by linarith [ha.2.1,hH]
    have hs := final_score 1 fixedPause i
    change (R 1 fixedPause).reads.scores true
      ((R 1 fixedPause).realPath (horizon : ℝ)) i = -9 at hs
    rw [htime,hs] at hupper
    rw [htime] at hnonneg
    exact False.elim (by linarith)

theorem noisy_focus_record (eps : ℝ) (heps : 0 < eps) (H : ℝ≥0) (hH : (H : ℝ) ≤ horizon)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (noiseData eps heps G hG).Good ω)
    {dw : ℝ} (hdw : 0 ≤ dw)
    (hdriver : ∀ t : ℝ≥0, t ≤ H → ‖(actual eps heps G hG ω).driver t‖ ≤ dw)
    (hclose : corridorError H recordRadius dw < recordRadius) (m : ℕ) :
    (((actual eps heps G hG ω).native H true).search m).event =
      if m < 3 ∧ (m : ℝ) * (fixedPause : ℝ) ≤ H then some ((m : ℝ) * (fixedPause : ℝ),turn m) else
        none := by
  by_cases hm : m < 3 ∧ (m : ℝ) * (fixedPause : ℝ) ≤ H
  · rw [ite_eq_left hm]
    exact noisy_focus_slot eps heps H hH G hG ω hg hdw hdriver hclose m hm.1 hm.2
  rw [ite_eq_right hm]
  by_cases hm3 : 3 ≤ m
  · exact native_terminal_after _ 3 m hm3
      (noisy_stop eps heps H hH G hG ω hg hdw hdriver hclose)
  cases he : (((actual eps heps G hG ω).native H true).search m).event with
  | none => rfl
  | some z =>
    have hl := native_event_time_lower ((actual eps heps G hG ω).native H true)
      m z.1 z.2 he
    change (m : ℝ) * (fixedPause : ℝ) ≤ z.1 at hl
    have ha := (((actual eps heps G hG ω).native H true).search m).attained z.1 z.2 he
    exact False.elim (hm ⟨by omega,by linarith [ha.2.1]⟩)

theorem noisy_full_close (eps : ℝ) (heps : 0 < eps) (H : ℝ≥0) (hH : (H : ℝ) ≤ horizon)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (noiseData eps heps G hG).Good ω)
    {dw : ℝ} (hdw : 0 ≤ dw)
    (hdriver : ∀ t : ℝ≥0, t ≤ H → ‖(actual eps heps G hG ω).driver t‖ ≤ dw)
    (hclose : corridorError H recordRadius dw < recordRadius) :
    ∀ t ∈ Icc 0 (H : ℝ), ‖(actual eps heps G hG ω).state t-(R 1 fixedPause).state t‖ ≤
      corridorError H recordRadius dw := by
  apply prefix_close eps heps H G hG ω hg recordRadius_positive.le hdw hdriver hclose le_rfl
  intro t ht
  funext i
  rw [physicalGlobal_native_focus_field (actual eps heps G hG ω) H t ⟨ht.1.le,ht.2.le⟩ i,
    physicalGlobal_native_focus_field (R 1 fixedPause) H t ⟨ht.1.le,ht.2.le⟩ i]
  apply native_pulse_of_records
  intro k
  rw [noisy_focus_record eps heps H hH G hG ω hg hdw hdriver hclose,
    native_focus_record 1 fixedPause H hH]

end
end MindFormal.A695LearningValue.Harmful
