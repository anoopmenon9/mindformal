import MindFormal.Example.A630TwoRaces.PulseWinner
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def raceWeakTargets : Fin 3 → ℝ := ![7 / 30, 1 / 2, 0]

theorem race_weak_targets (i : Fin 3) :
    normalizedTarget 1 (1 / 10)
      (fun j ↦ (![10, 8, 1] : Fin 3 → ℝ) j + 10 * (if j = 1 then 1 else 0)) i =
        raceWeakTargets i := by
  fin_cases i <;> norm_num [normalizedTarget, pool, Fin.sum_univ_succ, raceWeakTargets]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}
  {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}
  {noise : ℝ} {hn : 0 < noise} {ω : Ω}
  (G : RacePath hB hnull hn (by norm_num : (0 : ℝ) < 10) (by norm_num)
    (1 + 297 / 1990) false ω)

include G in
theorem race_weak_focus :
    ∃ F, Real.log (1989 / 1000) < F ∧ F ≤ Real.log (1991 / 1000) ∧
      (firstSearch (raceExperiment hB hnull hn (by norm_num : (0 : ℝ) < 10)
        (1 + 297 / 1990) false).observed 1 ω () true rfl).event = some (F, 1) := by
  have heL : Real.exp (-Real.log (1989 / 1000 : ℝ)) = 1000 / 1989 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have heU : Real.exp (-Real.log (1991 / 1000 : ℝ)) = 1000 / 1991 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  apply race_focus_window G (Real.log_nonneg (by norm_num))
    (Real.log_le_log (by norm_num) (by norm_num))
    (log_le_one_of_le_nine_fourths (by norm_num) (by norm_num))
  all_goals norm_num [heL, heU, raceError, raceQ, raceEW, raceWriterBudget,
    raceInputCap, raceSmall, raceEv]

include G in
/-- In the fully writing positive-noise variant the pulsed target of L
exceeds H's, but H still produces the first native act. Its accumulated
activity advantage survives all writers, noise and the moving value read. -/
theorem race_weak_native :
    ∃ F T, Real.log (1989 / 1000) < F ∧ F ≤ Real.log (1991 / 1000) ∧
      Real.log (1991 / 1000) < T ∧ T ≤ Real.log (21 / 10) ∧
      (firstSearch (raceExperiment hB hnull hn (by norm_num : (0 : ℝ) < 10)
        (1 + 297 / 1990) false).observed 1 ω () true rfl).event = some (F, 1) ∧
      (firstSearch (raceExperiment hB hnull hn (by norm_num : (0 : ℝ) < 10)
        (1 + 297 / 1990) false).observed 1 ω () false rfl).event = some (T, 0) := by
  obtain ⟨F,hFL,hFU,hit⟩ := race_weak_focus G
  have hF : 0 < F := (Real.log_pos (by norm_num : (1 : ℝ) < 1989 / 1000)).trans hFL
  have hlow : twoStage 1 (raceTargets 0) (raceWeakTargets 0) F
      (Real.log (21 / 10)) ≥ 281 / 1400 := by
    have hh := twoStage_switch_monotone (ν := (1 : ℝ)) (a := (2 / 5 : ℝ)) (b := (7 / 30 : ℝ))
      (t := Real.log (21 / 10)) (by norm_num) (by norm_num) hFL.le
    dsimp only at hh
    rw [twoStage_log_value _ _ (by norm_num) (by norm_num) (by norm_num)] at hh
    norm_num [raceTargets, raceWeakTargets] at ⊢
    norm_num at hh
    exact hh
  have hup (t) (ht : t ∈ Icc (0 : ℝ) (Real.log (21 / 10))) :
      twoStage 1 (raceTargets 1) (raceWeakTargets 1) F t ≤ 587 / 3500 := by
    have htime := twoStage_time_monotone (ν := (1 : ℝ)) (a := (3 / 10 : ℝ)) (b := (1 / 2 : ℝ))
      (F := F) (by norm_num) (by norm_num) (by norm_num) ht.2
    have hswitch := twoStage_switch_antitone (ν := (1 : ℝ)) (a := (3 / 10 : ℝ)) (b := (1 / 2 : ℝ))
      (t := Real.log (21 / 10)) (by norm_num) (by norm_num) hFL.le
    dsimp only at hswitch
    rw [twoStage_log_value _ _ (by norm_num) (by norm_num) (by norm_num)] at hswitch
    norm_num [raceTargets, raceWeakTargets] at ⊢
    norm_num at hswitch
    linarith
  have hhead (t) (ht : t ∈ Icc (0 : ℝ) (Real.log (1991 / 1000))) :
      twoStage 1 (raceTargets 0) (raceWeakTargets 0) F t ≤ (2 / 5) * (1 - 1000 / 1991) := by
    have hh := twoStage_le_baseline (ν := (1 : ℝ)) (a := (2 / 5 : ℝ))
      (b := (7 / 30 : ℝ)) (F := F) (t := t) (by norm_num) (by norm_num)
    have he : Real.exp (-Real.log (1991 / 1000 : ℝ)) ≤ Real.exp (-t) :=
      Real.exp_le_exp.mpr (by linarith [ht.2])
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at he
    norm_num [raceTargets, raceWeakTargets] at ⊢
    norm_num only [neg_one_mul] at hh
    norm_num at he
    linarith
  obtain ⟨T,hTL,hTU,hact⟩ := race_pulsed_winner
    (L := Real.log (1991 / 1000)) (U := Real.log (21 / 10)) G hF hit
    (Real.log_nonneg (by norm_num)) (Real.log_le_log (by norm_num) (by norm_num))
    (log_le_one_of_le_nine_fourths (by norm_num) (by norm_num)) raceWeakTargets
    race_weak_targets 0 (by decide) (by
      norm_num [raceError, raceQ, raceEW, raceWriterBudget, raceInputCap, raceSmall] at ⊢
      linarith) (by
      intro t ht i hi
      fin_cases i
      · have hh := hhead t ht
        norm_num [raceError, raceQ, raceEW, raceWriterBudget, raceInputCap, raceSmall] at ⊢
        linarith
      · have hh := hup t ⟨ht.1, ht.2.trans (Real.log_le_log (by norm_num) (by norm_num))⟩
        norm_num [raceError, raceQ, raceEW, raceWriterBudget, raceInputCap, raceSmall] at ⊢
        linarith
      · exact False.elim (hi rfl)) (by
      intro t ht i hi hp
      fin_cases i
      · exact False.elim (hi rfl)
      · have hh := hup t ht
        norm_num [raceError, raceQ, raceEW, raceWriterBudget, raceInputCap, raceSmall] at ⊢
        linarith
      · exact False.elim (hp rfl))
  exact ⟨F,T,hFL,hFU,hTL,hTU,hit,hact⟩

end
end MindFormal.A630TwoRaces
