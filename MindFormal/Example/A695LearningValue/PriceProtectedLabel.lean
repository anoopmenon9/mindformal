import MindFormal.Example.A695LearningValue.PriceProtectedWorld

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

structure Protection where
  δ : ℝ
  ρ : ℝ
  P : ReadBudget false
  δ_positive : 0 < δ
  δ_small : δ ≤ 1
  ρ_positive : 0 < ρ
  ρ_small : ρ ≤ 1
  ρ_margin : ρ < δ
  state_margin : P.C ≤ δ
  margin : ∀ view u z, ‖u - queryInput false false view‖ < δ →
    ‖z - queryCenter false false view‖ < δ → ∀ i : Fin 3,
    if winner false false view=some i then 1/4000 < target false u z (concept i)
    else target false u z (concept i)=0

theorem protection_exists : Nonempty Protection := by
  obtain ⟨C₀,h₀,hm₀⟩ := protected_margin 0 (queryTrace false false 0)
  obtain ⟨C₁,h₁,hm₁⟩ := protected_margin 1 (queryTrace false false 1)
  let δ := min 1 (min C₀ C₁)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hd1 : δ ≤ 1 := min_le_left _ _
  have hd0 : δ ≤ C₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hd2 : δ ≤ C₁ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨P,hP⟩ := read_budget_at_most false hd
  refine ⟨⟨δ,δ/2,P,hd,hd1,half_pos hd,by linarith,by linarith,hP,?_⟩⟩
  intro view u z hu hz
  fin_cases view
  · exact hm₀ u z (hu.trans_le hd0) (hz.trans_le hd0)
  · exact hm₁ u z (hu.trans_le hd2) (hz.trans_le hd2)

variable {Ω : Type*} [MeasurableSpace Ω]

def protectedLabel (view : Fin 2) (Q : Protection) {noise : ℝ} (hn : 0 < noise)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) : Fin 4 :=
  activityLabel (protectedGlobal view Q.ρ_positive.le Q.ρ_small Q.P hn G hG ω)
    (8+pulseLength) Q.P.H_positive.le Q.P.α concept

theorem protectedLabel_measurable (view : Fin 2) (Q : Protection) {noise : ℝ} (hn : 0 < noise)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    Measurable (protectedLabel view Q hn G hG) := by
  let S := (protectedExperiment view Q.ρ_positive.le Q.ρ_small Q.P hn G hG).data.toPhysicalNoiseData
  have hstate (t : ℝ) : Measurable (fun ω ↦ (S.globalData ω).state t) := by
    have hp := (physicalBrownian_adapted_stopping S).2.2.2.1
    exact continuous_subtype_val.measurable.comp
      ((ContinuousMap.measurable_eval t.toNNReal).comp hp)
  have hg : Measurable (fun ω ↦
      activityGuard (S.globalData ω) (8+pulseLength) Q.P.H Q.P.α concept) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    apply Measurable.of_eval
    intro i
    exact ((measurable_pi_apply (.inr (.inl (concept i)))).comp (hstate _)).sub_const _
  exact (compactNativeRecord_measurable_parameters Q.P.H_positive.le
    (fun _ : Ω ↦ 0) (fun ω ↦ activityGuard (S.globalData ω) (8+pulseLength) Q.P.H Q.P.α concept)
    (fun _ _ _ ↦ 0) measurable_const hg measurable_const).snd

def protectedLaw (view : Fin 2) (Q : Protection) {noise : ℝ} (hn : 0 < noise)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) :
    PriceStatistics.Law (Fin 4) :=
  letI := G.probability
  ConditionalLabels.law (μ := G.μ) (G.filtration 8)
    (protectedLabel view Q hn G hG) (Fin.last 3) ω

/-- The displayed price is strictly positive, while its complete native
state and pool effects fit the derived open margins. No winner or
successful state corridor is assumed. -/
theorem protected_success (view : Fin 2) (Q : Protection) {noise : ℝ} (hn : 0 < noise)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (nativeExperiment false false view Q.P.s_positive hn G hG).data.toPhysicalNoiseData.Good
      ω)
    (hstart : ‖(nativeGlobal false false view Q.P.s_positive hn G hG ω).state 8 -
      pulseState false false view (fun _ ↦ Q.P.v) (trainingTrace false) 0‖ ≤ Q.P.d)
    (hw : ∀ t ∈ Icc 8 (8 + pulseLength + Q.P.H),
      ‖(nativeGlobal false false view Q.P.s_positive hn G hG ω).driver t.toNNReal -
        (nativeGlobal false false view Q.P.s_positive hn G hG ω).driver 8‖ ≤ Q.P.b) :
    protectedLabel view Q hn G hG ω=labelCode (winner false false view) := by
  let R := nativeGlobal false false view Q.P.s_positive hn G hG ω
  let Z := protectedGlobal view Q.ρ_positive.le Q.ρ_small Q.P hn G hG ω
  let a := 8+pulseLength
  have ha : 0 ≤ a := by dsimp [a]; linarith [pulseLength_positive]
  have hp := protected_good view Q.ρ_positive.le Q.ρ_small Q.P hn G hG ω hg
  obtain ⟨hdr,hpre⟩ := protected_prefix view Q.ρ_positive.le Q.ρ_small Q.P hn G hG ω hg
  have hEnd : Z.state a=R.state a := hpre a ⟨ha,le_rfl⟩
  have hpp := native_pulse_enclosure false false view Q.P.s_positive Q.P.s_small hn G hG ω hg
    (fun _ ↦ Q.P.v) (fun _ ↦ by rw [abs_of_pos Q.P.v_positive]; exact Q.P.v_small)
    Q.P.d_positive.le Q.P.b_positive.le hstart
    (fun t ht ↦ hw t ⟨ht.1,by linarith [ht.2,Q.P.H_positive]⟩) Q.P.pulse_small
  apply protected_read_certificate view (Q.margin view) Q.P Q.state_margin Z ha
    (slow_mind_drift false Q.P.s_positive noise)
    (fun t ht ↦ protected_quiet view Q.ρ_positive.le Q.ρ_small Q.P hn G hG ω (ha.trans ht.1))
  · intro t ht
    rw [protected_actual_input view Q.ρ_positive.le Q.ρ_small Q.P hn G hG ω hp (ha.trans ht.1)]
    exact ⟨protectedInput_norm view Q.ρ_positive.le Q.ρ_small t,
      fun i ↦ (protectedInput_bounds view Q.ρ_positive.le Q.ρ_small t i).1⟩
  · intro t ht
    rw [protected_actual_input view Q.ρ_positive.le Q.ρ_small Q.P hn G hG ω hp
      (ha.trans ht.1.le)]
    rw [protectedInput,ite_eq_right (not_le.mpr ht.1)]
    apply lt_of_le_of_lt _ Q.ρ_margin
    apply (pi_norm_le_iff_of_nonneg Q.ρ_positive.le).mpr
    intro i
    change |(queryInput false false view i+(if i=hub then Q.ρ else 0))-
      queryInput false false view i| ≤ Q.ρ
    split_ifs <;> simp [abs_of_pos Q.ρ_positive,Q.ρ_positive.le]
  · rw [hEnd]
    exact (norm_sub_le_norm_sub_add_norm_sub (R.state a)
      (pulseState false false view (fun _ ↦ Q.P.v) (trainingTrace false) pulseLength)
      (queryCenter false false view)).trans (add_le_add
        (hpp ⟨pulseLength,pulseLength_positive.le,le_rfl⟩)
        (pulse_endpoint_distance false false view (fun _ ↦ Q.P.v) Q.P.v_positive.le
          (fun _ ↦ le_of_eq (abs_of_pos Q.P.v_positive))))
  · intro i
    rw [hEnd]
    have hc := (norm_le_pi_norm (R.state a-
      pulseState false false view (fun _ ↦ Q.P.v) (trainingTrace false) pulseLength)
      (.inr (.inl (concept i)))).trans (hpp ⟨pulseLength,pulseLength_positive.le,le_rfl⟩)
    have hz : mindActivity
        (pulseState false false view (fun _ ↦ Q.P.v) (trainingTrace false) pulseLength)
        (concept i)=0 := by
      fin_cases i <;> fin_cases view <;> norm_num [mindActivity,pulseState,concept,f,fine,hub]
    change |mindActivity (R.state a) (concept i)-mindActivity
      (pulseState false false view (fun _ ↦ Q.P.v) (trainingTrace false) pulseLength)
      (concept i)| ≤ pulseError false Q.P.s Q.P.d Q.P.b at hc
    rw [hz,sub_zero] at hc
    exact (le_abs_self _).trans hc
  · intro t ht
    rw [hdr]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (R.driver 8) _).trans (by
      rw [norm_sub_rev (R.driver 8)]
      linarith [hw t ⟨by linarith [ht.1,pulseLength_positive],ht.2⟩,
        hw a ⟨by dsimp [a]; linarith [pulseLength_positive],
          by dsimp [a]; linarith [Q.P.H_positive]⟩])

end
end MindFormal.A695LearningValue.Price
