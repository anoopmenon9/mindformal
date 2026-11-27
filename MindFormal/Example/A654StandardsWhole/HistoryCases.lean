import MindFormal.Example.A654StandardsWhole.HistoryReads

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A654StandardsWhole.History
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

def rateChoice : Fin 5 → ℚ := ![1 / 1000, 10000, 1 / 1000, 10000, 1 / 1000]
def residueChoice : Fin 5 → ℚ := ![1, 1, -1, -1, 0]
def startChoice : Fin 5 → ℚ := ![0, 0, 0, 0, 4 / 5]
def inputChoice : Fin 5 → ℚ := ![0, 0, 10, 10, 0]

theorem rate_positive (j : Fin 5) : 0 < rateChoice j := by
  fin_cases j <;> norm_num [rateChoice]
theorem start_nonnegative (j : Fin 5) : 0 ≤ startChoice j := by
  fin_cases j <;> norm_num [startChoice]
theorem start_upper (j : Fin 5) : startChoice j ≤ 9 / 10 := by
  fin_cases j <;> norm_num [startChoice]
theorem input_nonnegative (j : Fin 5) : 0 ≤ inputChoice j := by
  fin_cases j <;> norm_num [inputChoice]

set_option maxRecDepth 8192 in
theorem writers_checked (j : Fin 5) :
    DriftChecked (rateChoice j) (residueChoice j) (startChoice j) (inputChoice j) := by
  fin_cases j <;> decide +kernel

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)

abbrev trial (j : Fin 5) := episode (rate_positive j) (residueChoice j) (startChoice j)
  G hG (inputChoice j) (start_nonnegative j) (input_nonnegative j)

abbrev trialBox (j : Fin 5) := box (rate_positive j) (residueChoice j) (startChoice j)
  G hG (inputChoice j) (start_nonnegative j) (start_upper j)
    (input_nonnegative j) (writers_checked j)

abbrev TrialEnclosed (j : Fin 5) (ω : Ω) := Enclosed (rate_positive j)
  (residueChoice j) (startChoice j) G hG (inputChoice j)
    (start_nonnegative j) (input_nonnegative j) ω

theorem trial_bill (j : Fin 5) : (trialBox G hG j).errorProbability ≤ 1 / 100 := by
  apply (min_le_right _ _).trans
  have he := exp_negative_bound (by norm_num : (0 : ℝ) ≤ 500000000000 / 3)
  norm_num [OwnBox.errorProbability,trialBox,box,Finset.sum_filter,
    Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_succ] at he ⊢
  linarith

/-- All five actual continuations share the original Brownian ground.
The finite union bill uses no independence between trials or coordinates. -/
theorem trials_event : ∃ good : Set Ω, MeasurableSet good ∧
    19 / 20 ≤ G.μ.real good ∧ ∀ ω ∈ good, ∀ j, TrialEnclosed G hG j ω := by
  let : IsProbabilityMeasure G.μ := G.probability
  have hj (j : Fin 5) := (trialBox G hG j).event (by rfl)
  choose good hm hsub hmass hgood using hj
  have hbad (j : Fin 5) : G.μ.real (good j)ᶜ ≤ 1 / 100 := by
    have he := hmass j
    have hb := trial_bill G hG j
    have hc := probReal_add_probReal_compl (μ := G.μ) (hm j)
    change 1 - (trialBox G hG j).errorProbability ≤ G.μ.real (good j) at he
    linarith
  obtain ⟨all,ham,_,ha,hamass⟩ := finite_certificate_event G.μ univ
    MeasurableSet.univ (ε := 0) (by simp) (fun j ↦ (good j)ᶜ)
    (fun _ : Fin 5 ↦ (1 / 100 : ℝ)) hbad (Q := fun _ ↦ True) (.of_forall fun _ ↦ trivial)
  refine ⟨all,ham,?_,?_⟩
  · norm_num at hamass
    exact hamass
  · intro ω hω j
    have hw : ω ∈ good j := by simpa using (ha ω hω).2 j
    exact hgood j ω hw

end
end MindFormal.A654StandardsWhole.History
