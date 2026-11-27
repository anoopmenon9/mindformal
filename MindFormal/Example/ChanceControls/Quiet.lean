import MindFormal.Example.ChanceControls.Activity
set_option linter.style.header false

/-! Finite washout on the same carried run, and subthreshold response
targets whenever the response display is withheld. -/
namespace MindFormal.ChanceControls.Native
noncomputable section
open Set MeasureTheory Protocol
open scoped NNReal BigOperators

theorem trial_horizon (j : Trial) {t : ℝ}
    (ht : t ∈ Icc (washStart j) (queryStart j + 1)) :
    t ∈ Icc (0 : ℝ) horizon := by
  have h := query_horizon j
  constructor
  · exact h.1.trans ht.1
  · change t ≤ 5000001
    exact ht.2.trans h.2.le

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
  (z : Preparation) (p : Plan) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (experiment G hG z p) ω

theorem quiet_response (hω : GoodRun G hG z p ω) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) horizon) (i : Fin 2)
    (hinput : displayed p t (command i) = 0) :
    (R).target (command i) t ≤ 1/10^12 := by
  let J := idealInputs z (displayed p t) ((R).state t)
  have hJ : ∀ k, 0 ≤ J k := ideal_nonnegative z _ _
    (fun k ↦ (displayed_bounds p t k).1) ((R).realPath t).property
  have hP : (3/5 : ℝ) ≤ MindFormal.pool (3/5) J := by
    dsimp [MindFormal.pool]
    linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) ↦ hJ k)]
  have hJi : J (command i) ≤ 101/2000 := by
    have h0 := contrast_activity G hG z p ω hω ht true
    have h1 := contrast_activity G hG z p ω hω ht false
    norm_num [contrastContent] at h0 h1
    have hc := chi_bounds z
    have hx0 := ((R).realPath t).property.1 2
    have hx1 := ((R).realPath t).property.1 3
    change 0 ≤ mindActivity ((R).state t) 2 at hx0
    change 0 ≤ mindActivity ((R).state t) 3 at hx1
    dsimp only [J, idealInputs]
    rw [hinput]
    fin_cases i <;> norm_num [command] <;> nlinarith
  have hzero : normalizedTarget (3/5) (1/10) J (command i) = 0 := by
    unfold normalizedTarget
    apply max_eq_right
    rw [sub_nonpos, div_le_iff₀ (by linarith : 0 < MindFormal.pool (3/5) J)]
    linarith
  have he := (abs_le.mp (target_error G hG z p ω hω ht (command i))).2
  change (R).target (command i) t - normalizedTarget (3/5) (1/10) J (command i) ≤ _ at he
  rw [hzero] at he
  linarith

theorem inactive_activity (hω : GoodRun G hG z p ω) (j : Trial) {t : ℝ}
    (ht : t ∈ Icc (prepStart j) (queryStart j + 1)) :
    mindActivity ((R).state t) (oppositeContrast (side p j)) ≤ 1/10^10 := by
  have hwindow : ∀ s ∈ Ioc (washStart j) t,
      (R).target (oppositeContrast (side p j)) s ≤ 1/10^12 := by
    intro s hs
    have hsH := trial_horizon j ⟨hs.1.le, hs.2.trans ht.2⟩
    have he := (abs_le.mp (target_error G hG z p ω hω hsH
      (oppositeContrast (side p j)))).2
    have hz : normalizedTarget (3/5) (1/10)
        (idealInputs z (displayed p s) ((R).state s))
        (oppositeContrast (side p j)) = 0 := by
      by_cases hp : s ≤ prepStart j
      · rw [displayed_wash p j ⟨hs.1, hp⟩]
        have hb : oppositeContrast (side p j) = contrastContent (!(side p j)) := by
          cases side p j <;> rfl
        rw [hb, zero_contrast_target]
      · rw [displayed_at p ⟨lt_of_not_ge hp, hs.2.trans ht.2⟩, inactive_target]
    rw [hz] at he
    linarith
  apply decay_two_hundred (R) (oppositeContrast (side p j)) (nu_eq G hG z p ω)
    (query_horizon j).1 (by dsimp [prepStart] at ht; linarith [ht.1])
    (by norm_num [allowance] : 0 ≤ 2*allowance) (by norm_num [allowance])
    ((le_abs_self _).trans ((box_arrays (hω.2 (washStart j)
      (trial_horizon j ⟨le_rfl, by dsimp [queryStart]; linarith⟩)).1).2.1 _))
    hwindow
  intro s hs
  exact noise_increment G hG z p ω hω
    (trial_horizon j ⟨le_rfl, by dsimp [queryStart]; linarith⟩)
    (trial_horizon j ⟨hs.1, hs.2.trans ht.2⟩) _

theorem query_initial (hω : GoodRun G hG z p ω) (j : Trial) (i : Fin 2) :
    mindActivity ((R).state (queryStart j)) (command i) ≤ 1/10^10 := by
  have hpH : prepStart j ∈ Icc (0 : ℝ) horizon :=
    trial_horizon j ⟨by dsimp [prepStart]; linarith,
      by dsimp [prepStart, queryStart]; linarith⟩
  apply decay_two_hundred (R) (command i) (nu_eq G hG z p ω) hpH.1
    (by dsimp [prepStart, queryStart]; linarith)
    (by norm_num [allowance] : 0 ≤ 2*allowance) (by norm_num [allowance])
    ((le_abs_self _).trans ((box_arrays (hω.2 (prepStart j) hpH).1).2.1 _))
  · intro s hs
    apply quiet_response G hG z p ω hω
      (trial_horizon j ⟨by dsimp [prepStart] at hs; linarith [hs.1], by linarith [hs.2]⟩) i
    rw [displayed_prep p j hs, support_response_prep]
  · intro s hs
    exact noise_increment G hG z p ω hω hpH
      (trial_horizon j ⟨by dsimp [prepStart] at hs; linarith [hs.1], by linarith [hs.2]⟩) _

end
end MindFormal.ChanceControls.Native
