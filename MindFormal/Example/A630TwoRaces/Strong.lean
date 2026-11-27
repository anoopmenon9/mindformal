import MindFormal.Example.A630TwoRaces.PulseWinner
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def raceStrongTargets : Fin 3 → ℝ := ![0, 4 / 5, 0]

theorem race_strong_targets (i : Fin 3) :
    normalizedTarget 1 (1 / 10)
      (fun j ↦ (![10, 8, 1] : Fin 3 → ℝ) j + 100 * (if j = 1 then 1 else 0)) i =
        raceStrongTargets i := by
  fin_cases i <;> norm_num [normalizedTarget, pool, Fin.sum_univ_succ, raceStrongTargets]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}
  {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}
  {noise : ℝ} {hn : 0 < noise} {ω : Ω}
  (G : RacePath hB hnull hn (by norm_num : (0 : ℝ) < 100) (by norm_num)
    (21 / 20) false ω)

include G in
theorem race_strong_focus :
    ∃ F, Real.log (20 / 17) < F ∧ F ≤ Real.log (5 / 4) ∧
      (firstSearch (raceExperiment hB hnull hn (by norm_num : (0 : ℝ) < 100)
        (21 / 20) false).observed 1 ω () true rfl).event = some (F, 1) := by
  have heL : Real.exp (-Real.log (20 / 17 : ℝ)) = 17 / 20 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have heU : Real.exp (-Real.log (5 / 4 : ℝ)) = 4 / 5 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  apply race_focus_window G (Real.log_nonneg (by norm_num))
    (Real.log_le_log (by norm_num) (by norm_num))
    (log_le_one_of_le_nine_fourths (by norm_num) (by norm_num))
  all_goals norm_num [heL, heU, raceError, raceQ, raceEW, raceWriterBudget,
    raceInputCap, raceSmall, raceEv]

theorem race_strong_head_upper {F t : ℝ} (hF : 0 ≤ F) (hFU : F ≤ Real.log (5 / 4))
    (ht : 0 ≤ t) :
    twoStage 1 (raceTargets 0) (raceStrongTargets 0) F t ≤ 2 / 25 := by
  have hh := twoStage_zero_after_upper (ν := (1 : ℝ)) (a := (2 / 5 : ℝ))
    (by norm_num) (by norm_num) hF ht
  have he : Real.exp (-Real.log (5 / 4 : ℝ)) ≤ Real.exp (-F) :=
    Real.exp_le_exp.mpr (by linarith)
  have hval : Real.exp (-Real.log (5 / 4 : ℝ)) = 4 / 5 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  norm_num [raceTargets, raceStrongTargets] at ⊢
  norm_num only [neg_one_mul] at hh
  rw [hval] at he
  linarith

include G in
/-- The unmodified fixed positive-writer TR1.19 mind focuses natively on
L, then acts on L before log(5 / 3); the actual head remains subthreshold.
Every activity estimate includes its own noise and all II/III motion. -/
theorem race_strong_native :
    ∃ F T, Real.log (20 / 17) < F ∧ F ≤ Real.log (5 / 4) ∧
      Real.log (5 / 4) < T ∧ T ≤ Real.log (5 / 3) ∧
      (firstSearch (raceExperiment hB hnull hn (by norm_num : (0 : ℝ) < 100)
        (21 / 20) false).observed 1 ω () true rfl).event = some (F, 1) ∧
      (firstSearch (raceExperiment hB hnull hn (by norm_num : (0 : ℝ) < 100)
        (21 / 20) false).observed 1 ω () false rfl).event = some (T, 1) := by
  obtain ⟨F,hFL,hFU,hit⟩ := race_strong_focus G
  have hF : 0 < F := (Real.log_pos (by norm_num : (1 : ℝ)<20 / 17)).trans hFL
  have hlow : twoStage 1 (raceTargets 1) (raceStrongTargets 1) F (Real.log (5 / 3)) ≥ 49 / 200 := by
    have hh := twoStage_switch_antitone (ν := (1 : ℝ)) (a := (3 / 10 : ℝ)) (b := (4 / 5 : ℝ))
      (t := Real.log (5 / 3)) (by norm_num) (by norm_num) hFU
    dsimp only at hh
    rw [twoStage_log_value _ _ (by norm_num) (by norm_num) (by norm_num)] at hh
    norm_num [raceTargets, raceStrongTargets] at ⊢
    norm_num at hh
    exact hh
  have hup (t) (ht : t ∈ Icc (0 : ℝ) (Real.log (5 / 4))) :
      twoStage 1 (raceTargets 1) (raceStrongTargets 1) F t ≤ 3 / 50 + 1 / 34 := by
    have htime := twoStage_time_monotone (ν := (1 : ℝ)) (a := (3 / 10 : ℝ)) (b := (4 / 5 : ℝ))
      (F := F) (by norm_num) (by norm_num) (by norm_num) ht.2
    have hswitch := twoStage_switch_antitone (ν := (1 : ℝ)) (a := (3 / 10 : ℝ)) (b := (4 / 5 : ℝ))
      (t := Real.log (5 / 4)) (by norm_num) (by norm_num) hFL.le
    dsimp only at hswitch
    rw [twoStage_log_value _ _ (by norm_num) (by norm_num) (by norm_num)] at hswitch
    norm_num [raceTargets, raceStrongTargets] at ⊢
    norm_num at hswitch
    linarith
  obtain ⟨T,hTL,hTU,hact⟩ := race_pulsed_winner
    (L := Real.log (5 / 4)) (U := Real.log (5 / 3)) G hF hit
    (Real.log_nonneg (by norm_num)) (Real.log_le_log (by norm_num) (by norm_num))
    (log_le_one_of_le_nine_fourths (by norm_num) (by norm_num)) raceStrongTargets
    race_strong_targets 1 (by decide) (by
      norm_num [raceError, raceQ, raceEW, raceWriterBudget, raceInputCap, raceSmall] at ⊢
      linarith) (by
      intro t ht i hi
      fin_cases i
      · have hh := race_strong_head_upper hF.le hFU ht.1
        norm_num [raceError, raceQ, raceEW, raceWriterBudget, raceInputCap, raceSmall] at ⊢
        linarith
      · have hh := hup t ht
        norm_num [raceError, raceQ, raceEW, raceWriterBudget, raceInputCap, raceSmall] at ⊢
        linarith
      · exact False.elim (hi rfl)) (by
      intro t ht i hi hp
      fin_cases i
      · have hh := race_strong_head_upper hF.le hFU ht.1
        norm_num [raceError, raceQ, raceEW, raceWriterBudget, raceInputCap, raceSmall] at ⊢
        linarith
      · exact False.elim (hi rfl)
      · exact False.elim (hp rfl))
  exact ⟨F,T,hFL,hFU,hTL,hTU,hit,hact⟩

end
end MindFormal.A630TwoRaces
