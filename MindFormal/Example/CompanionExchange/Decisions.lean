import MindFormal.Example.CompanionExchange.Trial
import MindFormal.Example.CompanionExchange.Endpoint

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ReceiptTiming
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {K : Fin 2 → ℝ} {hε : 0 < epsilon} {hε1 : epsilon ≤ 1}
  {hK : ∀ j, K j ∈ Icc (0 : ℝ) 1}
  {B : PairSource → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {r : PrimitiveGroup.NativeContinuation (exchangeGroup hε hε1 hK) hB}
  {L : r.Regulator} {ω : Ω} (P : ∀ j, NativeSample L ω j) (j : Fin 2)

theorem focus_records (T : SharpTube (trialPath P j)) :
    ∀ k : ℕ, k ≤ 10 →
      ((completeExchange L).observed.records 11 ω j true).val.val k =
        ((k : ℝ), Sum.inl a) := by
  intro k
  induction k with
  | zero => intro _; simpa only [Nat.cast_zero] using (P j).initial_act true
  | succ k ih =>
    intro hk
    have hm := ih (by omega)
    have hr := A678NativeEncounter.release_next (completeExchange L) 11 ω j true k k a hm
    have hr' : (completeExchange L).observed.nativeRelease 11 ω j true (k+1) =
        ((k+1 : ℕ) : ℝ) := by
      change (completeExchange L).observed.nativeRelease 11 ω j true (k+1) =
        (k : ℝ) + ((1 : ℚ) : ℝ) at hr
      simpa only [Nat.cast_add, Nat.cast_one, Rat.cast_one] using hr
    have ht : ((k+1 : ℕ) : ℝ) ∈ Icc 0 (10 : ℝ) :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast hk⟩
    have hf := T.focus_margins ht
    apply (P j).at_release true (k+1) ⟨ht.1, by linarith [ht.2]⟩ a hr'
    · rw [pair_focus_guard j epsilon _ ((P j).sharp.physical _)]
      change 0 ≤ min (mindActivity ((trialPath P j).state _) a - 1/5)
        (mindActivity ((trialPath P j).state _) a - 3/10)
      exact le_min (by linarith [hf.1]) (by linarith [hf.1])
    · intro i hi _
      rw [pair_focus_score j epsilon _ ((P j).sharp.physical _),
        pair_focus_score j epsilon _ ((P j).sharp.physical _)]
      change mindActivity ((trialPath P j).state _) i <
        mindActivity ((trialPath P j).state _) a
      linarith [hf.2 i hi, hf.1]

theorem next_return (T : SharpTube (trialPath P j)) (hKj : K j = 1 / 25) :
    ((completeExchange L).observed.records 11 ω j false).val.val 1 =
      (10, Sum.inl b) := by
  have hm := T.low_at hKj
  apply (P j).at_release false 1 (by norm_num) b (P j).test_release
  · rw [pair_action_guard j epsilon _ ((P j).sharp.physical _)]
    norm_num only [b, show (0 : Content) < 2 by decide, ite_true]
    change 0 ≤ output ((trialPath P j).state 10) b - 1/2
    linarith [hm.2.1]
  · intro i hi hgi
    rw [pair_action_guard j epsilon _ ((P j).sharp.physical _)] at hgi
    rw [pair_action_score j epsilon _ ((P j).sharp.physical _),
      pair_action_score j epsilon _ ((P j).sharp.physical _)]
    fin_cases i
    · exact (hi rfl).elim
    · change output ((trialPath P j).state 10) a <
        output ((trialPath P j).state 10) b
      linarith [hm.1]
    · norm_num at hgi
    · norm_num at hgi

theorem next_retain (T : SharpTube (trialPath P j)) (hKj : K j = 4 / 5) :
    ((completeExchange L).observed.records 11 ω j false).val.val 1 =
      (10, Sum.inl a) := by
  have hm := T.high_at hKj
  apply (P j).at_release false 1 (by norm_num) a (P j).test_release
  · rw [pair_action_guard j epsilon _ ((P j).sharp.physical _)]
    norm_num only [a, show (1 : Content) < 2 by decide, ite_true]
    change 0 ≤ output ((trialPath P j).state 10) a - 1/2
    linarith [hm.1]
  · intro i hi hgi
    rw [pair_action_guard j epsilon _ ((P j).sharp.physical _)] at hgi
    rw [pair_action_score j epsilon _ ((P j).sharp.physical _),
      pair_action_score j epsilon _ ((P j).sharp.physical _)]
    fin_cases i
    · change output ((trialPath P j).state 10) b <
        output ((trialPath P j).state 10) a
      linarith [hm.1, hm.2]
    · exact (hi rfl).elim
    · norm_num at hgi
    · norm_num at hgi

theorem approval_intervals (T : SharpTube (trialPath P j)) :
    let D := output ((trialPath P j).state 10) a - output ((trialPath P j).state 10) b
    (rewardThreshold + signAllowance < K j → 0 < D) ∧
      (K j < rewardThreshold - signAllowance → D < 0) ∧
      (rewardThreshold - signAllowance ≤ K j ∧ K j ≤ rewardThreshold + signAllowance →
        |D| ≤ rewardSlope * |K j - rewardThreshold| + 4*valueError) := by
  apply approval_sign_intervals
  simpa only [printed_radii.2] using T.approval_bound

theorem next_of_positive (T : SharpTube (trialPath P j))
    (hgap : 0 < output ((trialPath P j).state 10) a -
      output ((trialPath P j).state 10) b) :
    ((completeExchange L).observed.records 11 ω j false).val.val 1 =
      (10, Sum.inl a) := by
  have hb := T.original_above
  apply (P j).at_release false 1 (by norm_num) a (P j).test_release
  · rw [pair_action_guard j epsilon _ ((P j).sharp.physical _)]
    norm_num only [a, show (1 : Content) < 2 by decide, ite_true]
    change 0 ≤ output ((trialPath P j).state 10) a - 1/2
    linarith
  · intro i hi hgi
    rw [pair_action_guard j epsilon _ ((P j).sharp.physical _)] at hgi
    rw [pair_action_score j epsilon _ ((P j).sharp.physical _),
      pair_action_score j epsilon _ ((P j).sharp.physical _)]
    fin_cases i
    · change output ((trialPath P j).state 10) b <
        output ((trialPath P j).state 10) a
      linarith
    · exact (hi rfl).elim
    · norm_num at hgi
    · norm_num at hgi

theorem next_of_negative (T : SharpTube (trialPath P j))
    (hgap : output ((trialPath P j).state 10) a -
      output ((trialPath P j).state 10) b < 0) :
    ((completeExchange L).observed.records 11 ω j false).val.val 1 =
      (10, Sum.inl b) := by
  have hb := T.original_above
  apply (P j).at_release false 1 (by norm_num) b (P j).test_release
  · rw [pair_action_guard j epsilon _ ((P j).sharp.physical _)]
    norm_num only [b, show (0 : Content) < 2 by decide, ite_true]
    change 0 ≤ output ((trialPath P j).state 10) b - 1/2
    linarith
  · intro i hi hgi
    rw [pair_action_guard j epsilon _ ((P j).sharp.physical _)] at hgi
    rw [pair_action_score j epsilon _ ((P j).sharp.physical _),
      pair_action_score j epsilon _ ((P j).sharp.physical _)]
    fin_cases i
    · exact (hi rfl).elim
    · change output ((trialPath P j).state 10) a <
        output ((trialPath P j).state 10) b
      linarith
    · norm_num at hgi
    · norm_num at hgi

end
end MindFormal.CompanionExchange
