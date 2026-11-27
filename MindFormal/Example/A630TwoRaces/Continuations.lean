import MindFormal.Example.A630TwoRaces.UnfocusedWinner
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem race_switched_head_upper {t : ℝ} (ht : 0 ≤ t) :
    raceReference true t 0 ≤ 899 / 1010 := by
  exact twoStage_upper (by norm_num) (by norm_num) ht
    (by norm_num) (by norm_num [raceTargets]) (by norm_num [raceSwitchedTargets])

theorem race_switched_follower_upper {t : ℝ} (ht : 0 ≤ t) :
    raceReference true t 1 ≤ 3 / 1000 := by
  have hh := twoStage_zero_after_upper (ν := (1 : ℝ)) (a := (3 / 10 : ℝ))
    (F := (1 / 100 : ℝ)) (t := t) (by norm_num) (by norm_num) (by norm_num) ht
  have he := Real.add_one_le_exp (-(1 / 100 : ℝ))
  norm_num [raceReference, raceTargets, raceSwitchedTargets] at ⊢
  norm_num only [neg_one_mul] at hh
  linarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}
  {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}
  {noise f : ℝ} {hn : 0 < noise} {hf : 0 < f} {hf100 : f ≤ 100} {ω : Ω}

theorem race_high_bar_native
    (G : RacePath hB hnull hn hf hf100 2 false ω) :
    (1 : WithTop ℝ≥0) <
      firstQualification (raceExperiment hB hnull hn hf 2 false).observed () true ω ∧
    ∃ T, 0 < T ∧ T ≤ Real.log (9 / 4) ∧
      (firstSearch (raceExperiment hB hnull hn hf 2 false).observed 1 ω () false rfl).event =
        some (T, 0) := by
  have hE : raceError f false ≤ raceError 100 false := by
    norm_num [raceError, raceQ, raceEW, raceWriterBudget, raceInputCap, raceSmall] at ⊢
    linarith
  have quiet := race_constant_quiet G (by
    norm_num [raceError, raceQ, raceEW, raceWriterBudget, raceInputCap, raceSmall,
      raceEv] at ⊢
    norm_num [raceError, raceQ, raceEW, raceWriterBudget, raceInputCap, raceSmall] at hE
    linarith)
  refine ⟨quiet, ?_⟩
  have heU : Real.exp (-Real.log (9 / 4 : ℝ)) = 4 / 9 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  apply race_unfocused_winner (L := 0) (U := Real.log (9 / 4)) G quiet
    le_rfl (Real.log_nonneg (by norm_num))
    (log_le_one_of_le_nine_fourths (by norm_num) le_rfl) 0 (by decide)
  · norm_num [raceReference, raceTargets, twoStage, heU] at ⊢
    norm_num [raceError, raceQ, raceEW, raceWriterBudget, raceInputCap, raceSmall] at hE ⊢
    linarith
  · intro t ht i _
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst t
    norm_num [raceReference, twoStage] at ⊢
    norm_num [raceError, raceQ, raceEW, raceWriterBudget, raceInputCap, raceSmall] at hE ⊢
    linarith
  · intro t ht i hi hp
    have he : (4 / 9 : ℝ) ≤ Real.exp (-t) := by
      rw [← heU]
      exact Real.exp_le_exp.mpr (by linarith [ht.2])
    fin_cases i
    · exact False.elim (hi rfl)
    · norm_num [raceReference, raceTargets, twoStage] at ⊢
      norm_num [raceError, raceQ, raceEW, raceWriterBudget, raceInputCap, raceSmall] at hE ⊢
      linarith
    · exact False.elim (hp rfl)

theorem race_switched_quiet
    (G : RacePath hB hnull hn (by norm_num : (0 : ℝ) < 100) (by norm_num)
      (21 / 20) true ω) :
    (1 : WithTop ℝ≥0) < firstQualification
      (raceExperiment hB hnull hn (by norm_num : (0 : ℝ) < 100) (21 / 20) true).observed
        () true ω := by
  apply race_no_focus G
  intro t ht i
  fin_cases i
  · have hh := race_switched_head_upper ht.1
    norm_num [raceError, raceQ, raceEW, raceWriterBudget, raceInputCap, raceSmall,
      raceEv] at ⊢
    linarith
  · have hh := race_switched_follower_upper ht.1
    norm_num [raceError, raceQ, raceEW, raceWriterBudget, raceInputCap, raceSmall,
      raceEv] at ⊢
    linarith
  · norm_num [raceReference, raceTargets, raceSwitchedTargets, twoStage,
      raceError, raceQ, raceEW, raceWriterBudget, raceInputCap, raceSmall, raceEv]

theorem race_switched_native
    (G : RacePath hB hnull hn (by norm_num : (0 : ℝ) < 100) (by norm_num)
      (21 / 20) true ω) :
    (1 : WithTop ℝ≥0) < firstQualification
      (raceExperiment hB hnull hn (by norm_num : (0 : ℝ) < 100) (21 / 20) true).observed
        () true ω ∧
    ∃ T, 1 / 100 < T ∧ T ≤ 1 / 2 ∧
      (firstSearch (raceExperiment hB hnull hn (by norm_num : (0 : ℝ) < 100)
        (21 / 20) true).observed 1 ω () false rfl).event = some (T, 0) := by
  have quiet := race_switched_quiet G
  refine ⟨quiet, ?_⟩
  have hlower : raceReference true (1 / 2) 0 ≥ 44051 / 150490 := by
    have hh := twoStage_after_lower (ν := (1 : ℝ)) (a := (2 / 5 : ℝ))
      (b := (899 / 1010 : ℝ)) (F := (1 / 100 : ℝ)) (t := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have he : Real.exp (-(49 / 100 : ℝ)) ≤ 100 / 149 := by
      rw [Real.exp_neg, inv_eq_one_div]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      linarith [Real.add_one_le_exp (49 / 100 : ℝ)]
    norm_num [raceReference, raceTargets, raceSwitchedTargets] at ⊢
    norm_num at hh
    linarith
  apply race_unfocused_winner (L := 1 / 100) (U := 1 / 2) G quiet
    (by norm_num) (by norm_num) (by norm_num) 0 (by decide)
  · norm_num [raceError, raceQ, raceEW, raceWriterBudget, raceInputCap, raceSmall] at ⊢
    linarith
  · intro t ht i hi
    have he := Real.add_one_le_exp (-t)
    unfold raceReference
    rw [twoStage_before ht.2]
    fin_cases i <;>
      norm_num [raceTargets, raceError, raceQ, raceEW, raceWriterBudget,
        raceInputCap, raceSmall] at ⊢ <;> linarith [ht.2]
  · intro t ht i hi hp
    fin_cases i
    · exact False.elim (hi rfl)
    · have hh := race_switched_follower_upper ht.1
      norm_num [raceError, raceQ, raceEW, raceWriterBudget, raceInputCap, raceSmall] at ⊢
      linarith
    · exact False.elim (hp rfl)

end
end MindFormal.A630TwoRaces
