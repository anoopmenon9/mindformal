import MindFormal.Chapters.Ch13.A792EllsbergWording.Mind

set_option linter.style.header false

/-! 16.20.5: each preparation's complete Eq. I targets and its derived native
first act. -/
namespace MindFormal.A792EllsbergWording
noncomputable section
open Set MeasureTheory A617Choice
open scoped NNReal BigOperators

variable {e s : ℝ} (he : 0 < e) (hs : 0 < s)

/-- Unattended, with every value bank and trace at zero, each content's
transformed input is its received input plus its learned reads. -/
theorem inputs_eq (owned q : Bool) (u : Fin 11 → ℝ) (i : Fin 11) :
    assembledInputs (mindOf he hs).drift u (fun _ ↦ 0) (prep owned q).val i =
      max (u i + ∑ j, link i j * act owned q j) 0 := by
  simp [assembledInputs, rawInput, EquationInstance.drift, DescriptionFamily.mind,
    DescriptionFamily.drive, DescriptionFamily.magnitude, Saturation.ratio, mindValue, mindTrace,
    mindRelation, mindActivity, prep, positivePartTransform, oneContentDriftData]

/-- The transformed inputs of the four preparations, evaluated. -/
theorem inputs_values :
    (fun i ↦ assembledInputs (mindOf he hs).drift (input false false) (fun _ ↦ 0)
        (prep false false).val i) = ![0, 0, 1 / 5, 5 / 48, 13 / 120, 0, 0, 1 / 4, 19 / 80, 0, 0] ∧
    (fun i ↦ assembledInputs (mindOf he hs).drift (input false true) (fun _ ↦ 0)
        (prep false true).val i) = ![0, 0, 1 / 5, 5 / 48, 13 / 120, 0, 0, 0, 0, 1 / 4, 19 / 80] ∧
    (fun i ↦ assembledInputs (mindOf he hs).drift (input true false) (fun _ ↦ 0)
        (prep true false).val i) = ![0, 0, 1 / 5, 0, 0, 7 / 50, 3 / 20, 1 / 5, 21 / 100, 0, 0] ∧
    (fun i ↦ assembledInputs (mindOf he hs).drift (input true true) (fun _ ↦ 0)
        (prep true true).val i) = ![0, 0, 1 / 5, 0, 0, 7 / 40, 9 / 50, 0, 0, 17 / 100, 7 / 40] := by
  obtain ⟨a1, a2, a3, a4⟩ := act_values
  obtain ⟨u1, u2, u3, u4⟩ := input_values
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> rw [inputs_eq] <;>
    simp only [a1, a2, a3, a4, u1, u2, u3, u4] <;> fin_cases i <;>
    simp [link, Fin.sum_univ_succ] <;> norm_num

/-- Every preparation's activity is its complete Eq. I target at the query's
input, unattended; the pool is one in each. -/
theorem settled (owned q : Bool) (i : Fin 11) :
    pool (mindOf he hs).activity.σ
        (assembledInputs (mindOf he hs).drift (input owned q) (fun _ ↦ 0) (prep owned q).val) = 1 ∧
    mindActivity (prep owned q).val i =
      normalizedTarget (mindOf he hs).activity.σ (mindOf he hs).activity.g
        (assembledInputs (mindOf he hs).drift (input owned q) (fun _ ↦ 0)
          (prep owned q).val) i := by
  obtain ⟨j1, j2, j3, j4⟩ := inputs_values he hs
  obtain ⟨a1, a2, a3, a4⟩ := act_values
  have hσ : (mindOf he hs).activity.σ = 1 / 10 := rfl
  have hg : (mindOf he hs).activity.g = 1 / 10 := rfl
  have hx : mindActivity (prep owned q).val i = act owned q i := rfl
  rw [hσ, hg, hx]
  cases owned <;> cases q
  · rw [show assembledInputs (mindOf he hs).drift (input false false) (fun _ ↦ 0)
        (prep false false).val = _ from j1, a1]
    refine ⟨by simp [pool, Fin.sum_univ_succ]; norm_num, ?_⟩
    fin_cases i <;> simp [normalizedTarget, pool, Fin.sum_univ_succ] <;> norm_num
  · rw [show assembledInputs (mindOf he hs).drift (input false true) (fun _ ↦ 0)
        (prep false true).val = _ from j2, a2]
    refine ⟨by simp [pool, Fin.sum_univ_succ]; norm_num, ?_⟩
    fin_cases i <;> simp [normalizedTarget, pool, Fin.sum_univ_succ] <;> norm_num
  · rw [show assembledInputs (mindOf he hs).drift (input true false) (fun _ ↦ 0)
        (prep true false).val = _ from j3, a3]
    refine ⟨by simp [pool, Fin.sum_univ_succ]; norm_num, ?_⟩
    fin_cases i <;> simp [normalizedTarget, pool, Fin.sum_univ_succ] <;> norm_num
  · rw [show assembledInputs (mindOf he hs).drift (input true true) (fun _ ↦ 0)
        (prep true true).val = _ from j4, a4]
    refine ⟨by simp [pool, Fin.sum_univ_succ]; norm_num, ?_⟩
    fin_cases i <;> simp [normalizedTarget, pool, Fin.sum_univ_succ] <;> norm_num

/-- The bet chosen: the known bet under the comparative reference, the
ambiguous bet under the owned one. -/
def chosen (owned q : Bool) : Fin 11 := if owned then ambPort q else knownPort q

/-- Every action score is the content's activity; every guard is its score
less the bar on the four bets, `-1` elsewhere. -/
theorem reads_eq (owned q : Bool) (i : Fin 11) :
    ((mindOf he hs).reads.scores false (prep owned q)) i = act owned q i ∧
    ((mindOf he hs).reads.guards false (prep owned q)) i =
      if 7 ≤ i.val then act owned q i - 1 / 100 else -1 := by
  constructor
  · simp [PhysicalNativeReads.scores, physicalReadState, DescriptionFamily.mind,
      DescriptionFamily.score, mindActivity, mindValue, prep]
  · simp only [PhysicalNativeReads.guards, physicalReadState, DescriptionFamily.mind,
      DescriptionFamily.score, mindActivity, mindValue, prep, params, Bool.false_eq_true,
      ↓reduceIte, ContinuousMap.coe_mk, decide_eq_true_eq]
    split_ifs <;> simp

/-- Only the two offered bets qualify at the start: every other output is
below the bar and no other content is an output. -/
theorem eligible (owned q : Bool) (j : Fin 11)
    (hj : 0 ≤ ((mindOf he hs).reads.guards false (prep owned q)) j) :
    j = knownPort q ∨ j = ambPort q := by
  rw [(reads_eq he hs owned q j).2] at hj
  obtain ⟨a1, a2, a3, a4⟩ := act_values
  revert hj
  cases owned <;> cases q <;> fin_cases j <;> norm_num [knownPort, ambPort, a1, a2, a3, a4]

/-- The finite-priority native winner of each preparation's initial action
race is its chosen bet: both offered bets qualify and the chosen one has
the strictly larger score; the two unoffered bets are below the bar. -/
theorem winner (owned q : Bool) :
    NativeWinner ((mindOf he hs).reads.guards false (prep owned q))
      ((mindOf he hs).reads.scores false (prep owned q)) (chosen owned q) := by
  have hs' := fun i ↦ (reads_eq he hs owned q i).1
  obtain ⟨a1, a2, a3, a4⟩ := act_values
  refine ⟨?_, fun j hj ↦ ?_, fun j hj he' ↦ ?_⟩
  · rw [(reads_eq he hs owned q _).2]
    cases owned <;> cases q <;> norm_num [chosen, knownPort, ambPort, a1, a2, a3, a4]
  · rw [hs', hs']
    rcases eligible he hs owned q j hj with rfl | rfl <;> cases owned <;> cases q <;>
      norm_num [chosen, knownPort, ambPort, a1, a2, a3, a4]
  · rw [hs', hs'] at he'
    revert he'
    rcases eligible he hs owned q j hj with rfl | rfl <;> cases owned <;> cases q <;>
      norm_num [chosen, knownPort, ambPort, a1, a2, a3, a4]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The query's complete native experiment: the mind on its own original
noise from the prepared state, with the query's input and a strictly causal
return after the first act, on any completed ground. -/
abbrev experiment (owned q : Bool) (G : EquationGround Ω (PageFamily.Coord 11))
    (hG : CompletedEquationGround G) :=
  DescriptionFamily.experiment (params he hs) false false (prep owned q) (input owned q)
    (input_nonneg owned q) G hG

/-- On every path and at every horizon, the first native act is the chosen
bet at time zero. -/
theorem first_act (owned q : Bool) (G : EquationGround Ω (PageFamily.Coord 11))
    (hG : CompletedEquationGround G) (H : ℝ≥0) (ω : Ω) :
    (experiment he hs owned q G hG).supportRecord H false 0 ω = (0, Sum.inl (chosen owned q)) := by
  have he' := DescriptionFamily.own_initial_event (params he hs) false false (prep owned q)
    (input owned q) (input_nonneg owned q) G hG false (chosen owned q) (winner he hs owned q) ω H
  unfold StateExperiment.supportRecord
  rw [A595Carried.finite_history_native]
  simp [nativeActionHistory, he']

end
end MindFormal.A792EllsbergWording
