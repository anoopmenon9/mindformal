import MindFormal.Run.CompanionNoisePilot.OneSetup
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {G : PhysicalGlobalData 1 2 Unit Unit} {a m γ : ℝ}

theorem exp_neg_linear_bound {t : ℝ} : (1 + t) * Real.exp (-t) ≤ 1 := by
  have he : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_pos (-t)).le
  nlinarith

theorem OneSetup.focused_score (P : OneSetup G a m γ) (hξ : OneTube G)
    (hp : mindValue (G.state 0) 0 0 () = 0)
    (hn : mindValue (G.state 0) 0 1 () = 0) :
    ∀ t ∈ Icc (0 : ℝ) 2, oneScore G t ≤ 3 / 5 * Real.exp (-t) + 3 / 500 := by
  intro t ht
  have hx := (P.filters hξ).1 t ht
  have hvp := P.value_filter hξ t ht 0
  have hvn := P.value_filter hξ t ht 1
  rw [hp, mul_zero, sub_zero] at hvp
  rw [hn, mul_zero, sub_zero] at hvn
  unfold oneScore
  linarith [(abs_le.mp hx).2, (abs_le.mp hvp).2, (abs_le.mp hvn).1]

theorem OneSetup.quiet_score (P : OneSetup G a m γ) (hξ : OneTube G)
    (hp : mindValue (G.state 0) 0 0 () = -1 / 5)
    (hn : mindValue (G.state 0) 0 1 () = 0) :
    ∀ t ∈ Icc (0 : ℝ) 2, oneScore G t < 1 / 2 := by
  intro t ht
  have hx := (P.filters hξ).1 t ht
  have hvp := P.value_filter hξ t ht 0
  have hvn := P.value_filter hξ t ht 1
  rw [hp] at hvp
  rw [hn, mul_zero, sub_zero] at hvn
  have hret := (P.retention hξ t ht).1
  have hretP : 0 < doseRetention (oneValueLoss G) t := Real.exp_pos _
  unfold oneScore
  by_cases htq : t ≤ 1 / 4
  · have he := Real.add_one_le_exp (-(11 / 10) * t)
    have hxU := (one_reference_bounds ht).2.1
    linarith [(abs_le.mp hx).2, (abs_le.mp hvp).2, (abs_le.mp hvn).1]
  · have hge : 1 / 4 ≤ t := (lt_of_not_ge htq).le
    have he := exp_neg_linear_bound (t := t)
    have hexp : Real.exp (-t) ≤ 4 / 5 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hge) (Real.exp_pos (-t)).le]
    linarith [(abs_le.mp hx).2, (abs_le.mp hvp).2, (abs_le.mp hvn).1]

/-- The first start has precisely one focus and one act, both at zero;
every later native search defers through time two. -/
theorem OneSetup.focused_records (P : OneSetup G a m γ) (hξ : OneTube G)
    (hp : mindValue (G.state 0) 0 0 () = 0)
    (hn : mindValue (G.state 0) 0 1 () = 0) :
    (∀ c : Bool, ((G.native 2 c).search 0).event = some (0, 0)) ∧
    (∀ c : Bool, ∀ k : ℕ, ((G.native 2 c).search (k + 1)).event = none) ∧
    (∀ t ∈ Icc (0 : ℝ) 2, G.pulse t 0 = if t < 1 then 1 else 0) := by
  have hs0 : oneScore G 0 = 3 / 5 := by simp only [oneScore, P.activity, hp, hn]; ring
  have hfocus := one_native_clock (G.native 2 true) (by norm_num)
    (by rw [P.guards_focus, P.activity, hs0]; norm_num) (by
      intro t ht
      rw [P.focus_pause] at ht
      have hscore := P.focused_score hξ hp hn t ⟨by linarith [ht.1], ht.2⟩
      have he := exp_neg_linear_bound (t := t)
      have hexp : Real.exp (-t) ≤ 1 / 2 := by
        nlinarith [mul_nonneg (show 0 ≤ t - 1 by linarith [ht.1]) (Real.exp_pos (-t)).le]
      rw [P.guards_focus]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have haction := one_native_clock (G.native 2 false) (by norm_num)
    (by rw [P.guards_action, hs0]; norm_num) (by
      intro t ht
      rw [P.action_pause] at ht
      have hscore := P.focused_score hξ hp hn t ⟨by linarith [ht.1], ht.2⟩
      have he := exp_neg_linear_bound (t := t)
      have hexp : Real.exp (-t) ≤ 10 / 13 := by
        nlinarith [mul_nonneg (show 0 ≤ t - 3 / 10 by linarith [ht.1]) (Real.exp_pos (-t)).le]
      rw [P.guards_action]
      linarith)
  refine ⟨(fun c ↦ by cases c with
    | false => exact haction.1
    | true => exact hfocus.1), (fun c ↦ by cases c with
    | false => exact haction.2
    | true => exact hfocus.2), ?_⟩
  intro t ht
  rw [physicalGlobal_native_focus_field G 2 t ht 0,
    one_native_pulse _ hfocus.1 hfocus.2, P.focus_pause]
  simp only [ht.1, true_and]

/-- The quiet start has neither kind of native event. Its moving values
are bounded by their realized stable factor, not held at their starts. -/
theorem OneSetup.quiet_records (P : OneSetup G a m γ) (hξ : OneTube G)
    (hp : mindValue (G.state 0) 0 0 () = -1 / 5)
    (hn : mindValue (G.state 0) 0 1 () = 0) :
    (∀ c : Bool, ∀ k : ℕ, ((G.native 2 c).search k).event = none) ∧
    (∀ t ∈ Icc (0 : ℝ) 2, G.pulse t 0 = 0) := by
  have hc : ∀ c : Bool, ∀ k : ℕ, ((G.native 2 c).search k).event = none := by
    intro c
    apply empty_native_clock
    intro t ht
    have hs := P.quiet_score hξ hp hn t ht
    cases c
    · rw [P.guards_action]; linarith
    · rw [P.guards_focus]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨hc, ?_⟩
  intro t ht
  rw [physicalGlobal_native_focus_field G 2 t ht 0, empty_native_pulse _ (hc true)]

end
end MindFormal.CompanionNoisePilot
