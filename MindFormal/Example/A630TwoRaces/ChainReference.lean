import MindFormal.Example.A630TwoRaces.ChainFamily
import MindFormal.Tools.A617Judgment.EpisodeCalendarConvolution
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal BigOperators

def chainBar : C(ℝ,Fin 3 → ℝ) :=
  ⟨fun t i ↦ if i = 0 then chainParameters.head (max t 0) else 0, by
    have hc : Continuous (fun t : ℝ ↦ chainParameters.head (max t 0)) :=
      chainParameters.head_solution.1.continuous.comp_continuous
        (continuous_id.max continuous_const) (fun t ↦ le_max_right t 0)
    exact continuous_pi fun i ↦ by
      by_cases hi : i = 0
      · simpa only [hi,ite_true] using hc
      · simpa only [hi,ite_false] using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℝ)))⟩

theorem chain_bar_head {t : ℝ} (ht : 0 ≤ t) : chainBar t 0 = chainParameters.head t := by
  simp [chainBar,max_eq_left ht]

theorem chain_early {t : ℝ} (ht : t ∈ Icc 0 (1 / 100 : ℝ)) :
    chainParameters.head t ≤ 13 / 7000 ∧
      chainParameters.followTarget (chainParameters.head t) = 0 := by
  have hh := (chainParameters.head_envelope ht.1).2.trans (min_le_right _ _)
  rw [chain_constants.2.2.2] at hh
  have he := Real.add_one_le_exp (-t)
  have hx : chainParameters.head t ≤ 13 / 7000 := by nlinarith [ht.2]
  refine ⟨hx,chainParameters.follow_zero_of_below (chainParameters.head_nonneg ht.1) ?_⟩
  rw [chain_constants.2.2.1]
  linarith

theorem chain_follow_early {t : ℝ} (ht : t ∈ Icc 0 (1 / 100 : ℝ)) :
    chainParameters.follow t = 0 := by
  unfold ChainParameters.follow
  rw [A617Judgment.Episodes.expConv_congr_on 1 0 ht.1
    (fun s hs ↦ (chain_early ⟨hs.1,hs.2.trans ht.2⟩).2),
    expConv_constant (by norm_num : (0 : ℝ) < 1),zero_mul]

theorem chain_deadline : 3 / 8000 < chainBar (1 / 100) 0 := by
  rw [chain_bar_head (by norm_num)]
  have hh := (chainParameters.head_envelope (t := 1 / 100) (by norm_num)).1
  have he : Real.exp (-(1 / 100 : ℝ)) ≤ 100 / 101 := by
    rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
    nlinarith [Real.add_one_le_exp (1 / 100 : ℝ)]
  change 1 / 10 * (1 - Real.exp (-(1 / 100 : ℝ))) ≤ _ at hh
  linarith

theorem chain_frozen_target (a : ℚ) (ha : 0 < a) (noise : ℝ)
    (x : Fin 3 → ℝ) (hx : 0 ≤ x 0) (t : ℝ) (i : Fin 3) :
    frozenTarget (chainMind a ha noise).drift chainInitial.val (fun _ ↦ chainInput 0) t x i =
      if i = 0 then chainParameters.headTarget (x 0)
      else if i = 1 then chainParameters.followTarget (x 0) else 0 := by
  have h6 : 0 ≤ 6 * x 0 := mul_nonneg (by norm_num) hx
  fin_cases i <;>
    norm_num [frozenTarget,assembledInputs,rawInput,normalizedTarget,pool,
      heldState,chainMind,chainData,RationalMind.toInstance,raceData,
      A595Carried.Nonidentification.data,EquationInstance.drift,
      chainInitial,chainInput,mindActivity,mindTrace,mindRelation,mindValue,
      positivePartTransform,oneContentDriftData,Fin.sum_univ_succ,
      ChainParameters.headTarget,ChainParameters.followTarget,
      chain_constants.1,chain_constants.2.1,show chainParameters.g = 1 / 10 from rfl,
      max_eq_left hx,max_eq_left h6] <;> congr 3 <;> ring

def chainTarget (i : Fin 3) (t : ℝ) : ℝ :=
  if i = 0 then chainParameters.headTarget (chainParameters.head t) else 0

theorem chain_target_integrable (i : Fin 3) :
    IntervalIntegrable (chainTarget i) volume 0 (1 / 100) := by
  by_cases hi : i = 0
  · subst i
    change IntervalIntegrable (fun t ↦ chainParameters.headTarget (chainParameters.head t))
      volume 0 (1 / 100)
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 100)]
    exact (chainParameters.target_lipschitz.continuous.comp_continuousOn
      chainParameters.head_solution.1.continuous).mono Icc_subset_Ici_self
  · convert (intervalIntegrable_const :
      IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 (1 / 100)) using 1
    ext t
    simp [chainTarget,hi]

theorem chain_bar_formula {t : ℝ} (ht : t ∈ Icc 0 (1 / 100 : ℝ)) (i : Fin 3) :
    chainBar t i = expConv 1 0 (chainTarget i) t := by
  by_cases hi : i = 0
  · subst i
    rw [chain_bar_head ht.1]
    exact chainParameters.head_formula ht.1
  · simp [chainBar,hi,chainTarget,expConv]

theorem chain_bar_target (a : ℚ) (ha : 0 < a) (noise : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 (1 / 100 : ℝ)) (i : Fin 3) :
    frozenTarget (chainMind a ha noise).drift chainInitial.val
      (fun _ ↦ chainInput 0) t (chainBar t) i = chainTarget i t := by
  rw [chain_frozen_target a ha noise _
    (by rw [chain_bar_head ht.1]; exact chainParameters.head_nonneg ht.1),chain_bar_head ht.1]
  by_cases hi : i = 0
  · simp [hi,chainTarget]
  · simp [hi,chainTarget,(chain_early ht).2]

end
end MindFormal.A630TwoRaces
