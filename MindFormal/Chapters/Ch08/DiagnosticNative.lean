import MindFormal.Example.ValueWitnesses.DiagnosticPair
import MindFormal.Chapters.Ch08.EnteringNullContrast
import MindFormal.Run.ReferenceConvolution
import MindFormal.Tools.MatrixExcursion

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ValueWitnesses.DiagnosticPair
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Both complete reference value writers have equal rates/responses;
subtracting their actual integral equations preserves the opponent read. -/
theorem reference_read (reward : Bool) (t : ℝ) (ht : t ∈ Icc 0 1) :
    mind.reads.output (physicalReadState 0 ((reference reward).realPath t)) =
      if reward then 2 else -2 := by
  have hp := learningReference_coordinate (reference reward) ⟨t, ht⟩
    (.inr (.inr (.inl (0,0,()))))
  have hm := learningReference_coordinate (reference reward) ⟨t, ht⟩
    (.inr (.inr (.inl (0,1,()))))
  simp only [mindFloor, Sum.elim_inr, Sum.elim_inl, Bool.false_eq_true,
    ite_false, add_zero] at hp hm
  have hd (s : ℝ) : learningForcing mind.drift (by norm_num) (reference reward).input
      (reference reward).mode (reference reward).path s
        (.inr (.inr (.inl (0,0,())))) =
      learningForcing mind.drift (by norm_num) (reference reward).input
      (reference reward).mode (reference reward).path s
        (.inr (.inr (.inl (0,1,())))) := by
    exact ChoicePreparations.Awareness.value_drift_eq 1 _ _ _ 0
  have he := intervalIntegral.integral_congr (μ := volume)
    (a := (0:ℝ)) (b := t) (fun s _ ↦ hd s)
  rw [(ChoicePreparations.Awareness.reads 1 _).1]
  have hte := Set.IccExtend_val (NNReal.coe_nonneg (1:ℝ≥0))
    (reference reward).path ⟨t, ht⟩
  change ((reference reward).path.IccExtend (NNReal.coe_nonneg 1) t) _ -
    ((reference reward).path.IccExtend (NNReal.coe_nonneg 1) t) _ = _
  apply (congrArg (fun s : MindState (Fin 2) 2 Unit Unit ↦
    s (.inr (.inr (.inl (0,0,())))) - s (.inr (.inr (.inl (0,1,()))))) hte).trans
  rw [hp, hm, he]
  cases reward <;> norm_num [reference, learningReferenceFromInput, start, state]

abbrev nativeHistory (reward : Bool) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) :=
  (experiment reward G hG).data.toPhysicalNoiseData.globalData ω

/-- The complete own history has its constructed entering contrast plus
the two independent source innovations, with all event feedback retained. -/
theorem native_output (reward : Bool) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t →
      mind.reads.output (physicalReadState 0 ((nativeHistory reward G hG ω).realPath t)) =
        (if reward then 2 else -2) + EnteringNullContrast.innovation G 0 1 1 t.toNNReal ω := by
  have hn := EnteringNullContrast.native_identity G hG
    (⟨fun _ ↦ start reward, measurable_const⟩ : EquationStart G 2 2 Unit Unit)
  filter_upwards [hn] with ω hω t ht
  have hh := hω t ht 0
  rw [(ChoicePreparations.Awareness.reads 1 _).1]
  change EnteringNullContrast.projection 0
    ((nativeHistory reward G hG ω).state t) = _
  convert hh using 1 <;> first
  | rfl
  | cases reward <;> norm_num [EnteringNullContrast.projection, start, state, mindValue]

theorem native_guard (reward : Bool) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (t : ℝ) (i : Fin 2) :
    (nativeHistory reward G hG ω).reads.guards false
      ((nativeHistory reward G hG ω).realPath t) i =
      if i = 0 then mind.reads.output (physicalReadState i
        ((nativeHistory reward G hG ω).realPath t)) - 1 else -1 := by
  simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, Bool.false_eq_true,
    ite_false]
  change (if mind.reads.outputs i then _ - mind.reads.actionBar else -1) = _
  have ho : mind.reads.outputs i = decide (i = 0) := rfl
  have hb : mind.reads.actionBar = 1 := by norm_num [mind,
    ChoicePreparations.Awareness.mind, ChoicePreparations.Awareness.data,
    RationalMind.toInstance]
  simp only [ho, hb, decide_eq_true_eq]
  rfl

/-- The first common eligible release is exactly zero. The reward
preparation qualifies there; masked rivals cannot precede or displace it. -/
theorem reward_event_zero (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) (ω : Ω) :
    (((nativeHistory true G hG ω).native H false).search 0).event = some (0,0) := by
  let R := nativeHistory true G hG ω
  let S := R.native H false
  apply (native_event_iff (S.search 0) 0).mpr
  have hs : R.realPath 0 = start true := by
    apply Subtype.ext
    exact physicalGlobal_state_zero R
  have hg : R.reads.guards false (R.realPath 0) 0 = 1 := by
    rw [native_guard, ite_eq_left rfl]
    rw [hs, entering_read]
    norm_num
  refine ⟨by rw [S.initial_release], H.coe_nonneg, hg.symm ▸ (by norm_num), ?_, ?_, ?_⟩
  · intro s hs0 hslt
    rw [S.initial_release] at hs0
    exact False.elim ((not_lt_of_ge hs0) hslt)
  · intro j hj
    have hj0 : j = 0 := by
      by_contra hn
      rw [native_guard, ite_eq_right hn] at hj
      norm_num at hj
    subst j
    exact le_rfl
  · intro j _ _
    exact Fin.zero_le j

/-- A full source path bound excludes every eligible action in the cost
history. It does not assert that the unchosen value drift has ceased. -/
theorem cost_none (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (ω : Ω)
    (hout : ∀ t : ℝ, 0 ≤ t →
      mind.reads.output (physicalReadState 0 ((nativeHistory false G hG ω).realPath t)) =
        -2 + EnteringNullContrast.innovation G 0 1 1 t.toNNReal ω)
    (small : ∀ t ≤ H, |EnteringNullContrast.innovation G 0 1 1 t ω| ≤ 1) :
    (((nativeHistory false G hG ω).native H false).search 0).event = none := by
  let S := (nativeHistory false G hG ω).native H false
  apply (native_none_iff (S.search 0)).mpr
  intro t ht i
  rw [S.initial_release] at ht
  rw [native_guard]
  split_ifs with hi
  · subst i
    rw [hout t ht.1]
    have hb := abs_le.mp (small t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2))
    linarith
  · norm_num

/-- Only the two value sources used by the opponent read are bounded.
All other independent coordinates remain unrestricted on this event. -/
def readNoise (G : EquationGround Ω Coord) :
    ConstantNoise G.μ G.filtration (Fin 2) (Fin 2) where
  matrix := fun i j ↦ if j = i then 1 else 0
  brownian := fun b ↦ G.brownian (.inr (.inr (.inl (0,b,()))))
  isBrownian := fun _ ↦ G.isBrownian _
  adapted := fun _ ↦ G.adapted _

theorem read_noise_bound (G : EquationGround Ω Coord) (H : ℝ≥0) (ω : Ω)
    (h : ∀ t ≤ H, ∀ i, |(readNoise G).driver.path t ω i| ≤
      (readNoise G).driver.allow (fun _ ↦ 1/8) i) :
    ∀ t ≤ H, |EnteringNullContrast.innovation G 0 1 1 t ω| ≤ 1/4 := by
  intro t ht
  have hp := h t ht 0
  have hm := h t ht 1
  simp [readNoise, ConstantNoise.driver, constantLoading] at hp hm
  dsimp [EnteringNullContrast.innovation]
  simpa only [one_mul] using (abs_sub _ _).trans (by linarith :
    |G.brownian (.inr (.inr (.inl (0,0,())))) t ω| +
      |G.brownian (.inr (.inr (.inl (0,1,())))) t ω| ≤ 1/4)

theorem read_noise_failure : sourceExcursionFailure (1/16000) (fun _ : Fin 2 ↦ 1/8) < 1/4 := by
  norm_num [sourceExcursionFailure, Fin.sum_univ_succ]
  rw [Real.exp_neg]
  have he : 16 < Real.exp 125 := by
    have hh := Real.add_one_lt_exp (by norm_num : (125:ℝ) ≠ 0)
    linarith
  have hi : (Real.exp 125)⁻¹ < (1/16 : ℝ) :=
    (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by norm_num; exact he)
  linarith

/-- A measurable event of mass above three quarters, derived from the
original Brownian sources, protects the complete native cost/reward action
asymmetry. Reference and actual release zero agree exactly. -/
theorem finite_native_pair (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧ (3/4 : ℝ) < G.μ.real good ∧
      ∀ᵐ ω ∂G.μ, ω ∈ good →
        (((nativeHistory false G hG ω).native (1/16000) false).search 0).event = none ∧
        (((nativeHistory true G hG ω).native (1/16000) false).search 0).event = some (0,0) := by
  let := G.probability
  obtain ⟨good, hm, _, hmass, hb⟩ := noise_excursion_event (readNoise G).driver
    (1/16000) (fun _ ↦ 1/8) (fun _ ↦ by norm_num)
    univ univ MeasurableSet.univ MeasurableSet.univ (Filter.Eventually.of_forall fun _ ↦ mem_univ _)
    (εu := 0) (by simp)
  have hf := read_noise_failure
  have he : (readNoise G).driver.failure (1/16000) (fun _ ↦ 1/8) =
      sourceExcursionFailure (1/16000) (fun _ : Fin 2 ↦ 1/8) := rfl
  rw [he, zero_add, min_eq_right (by linarith)] at hmass
  refine ⟨good, hm, by linarith, ?_⟩
  filter_upwards [native_output false G hG] with ω hω hgood
  refine ⟨cost_none G hG _ ω hω (fun t ht ↦ (read_noise_bound G _ ω (hb ω hgood) t ht).trans
      (by norm_num)), ?_⟩
  simpa only [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one] using
    reward_event_zero G hG (1/16000) ω

/-- The constructed global input is the original strict-past diagnostic
rule applied to its own native finite action history. -/
theorem native_input (reward : Bool) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) (ω : Ω)
    (good : (experiment reward G hG).data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Icc 0 (H:ℝ)) :
    (nativeHistory reward G hG ω).input t = ChoicePreparations.Awareness.input
      (actionPast t (((nativeHistory reward G hG ω).toFinite H).coupledHistory false).val) := by
  classical
  rw [physicalGlobal_input_eq _ H t ht]
  change (nativeHistory reward G hG ω).read (max t 0)
    (actionPast (max t 0)
      (((nativeHistory reward G hG ω).toFinite H).coupledHistory false).val) = _
  rw [max_eq_left ht.1]
  change (if (experiment reward G hG).data.toPhysicalNoiseData.Good ω then _ else 0) = _
  rw [ite_eq_left good]
  rfl

/-- Native finite histories are the histories obtained from their
observed native schedules; this is derived by coupled construction. -/
theorem native_history_slot (reward : Bool) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) (ω : Ω) (k : ℕ) :
    ((((nativeHistory reward G hG ω).toFinite H).coupledHistory false).val.val k) =
      match ((((nativeHistory reward G hG ω).native H false).search k).event) with
      | none => emptyActionSlot (Fin 2)
      | some p => (p.1,Sum.inl p.2) := by
  classical
  let R := nativeHistory reward G hG ω
  let D := R.toFinite H
  have hh : (D.coupledHistory false).val = nativeActionHistory (D.observe D.coupledPath false) :=
    (physical_coupled_solution D).2 false
  rw [hh]
  simp only [nativeActionHistory]
  rw [physicalGlobal_native_event R H false k]
  unfold PhysicalGlobalData.finiteEvent
  cases he : ((D.observe D.coupledPath false).search k).event <;> rfl

theorem no_action_no_diagnostic (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) (ω : Ω)
    (good : (experiment false G hG).data.toPhysicalNoiseData.Good ω)
    (none : (((nativeHistory false G hG ω).native H false).search 0).event = none) :
    ∀ t ∈ Icc (0:ℝ) H, (nativeHistory false G hG ω).input t 1 = 1 := by
  intro t ht
  rw [native_input false G hG H ω good t ht]
  apply (ChoicePreparations.Awareness.input_response _).2.1
  rintro ⟨k,i,hki⟩
  have hn := native_terminal_after ((nativeHistory false G hG ω).native H false)
    0 k (Nat.zero_le k) none
  have hs := native_history_slot false G hG H ω k
  rw [hn] at hs
  simp [actionPast,hs,emptyActionSlot] at hki

theorem action_gives_diagnostic (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) (ω : Ω)
    (good : (experiment true G hG).data.toPhysicalNoiseData.Good ω) :
    ∀ t ∈ Ioc (0:ℝ) H, (nativeHistory true G hG ω).input t 1 = 2 := by
  intro t ht
  rw [native_input true G hG H ω good t ⟨ht.1.le,ht.2⟩]
  apply (ChoicePreparations.Awareness.input_response _).2.2
  refine ⟨0,0,?_⟩
  have hs := native_history_slot true G hG H ω 0
  rw [reward_event_zero] at hs
  simp only [actionPast,hs,ite_eq_left ht.1]

/-- The finite result includes the returned input, not just an
independent assertion about an abstract diagnostic rule. No passive
diagnostic increment is delivered in the cost history. -/
theorem finite_native_observations (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧ (3/4 : ℝ) < G.μ.real good ∧
      ∀ᵐ ω ∂G.μ, ω ∈ good →
        ((((nativeHistory false G hG ω).native (1/16000) false).search 0).event = none ∧
        (((nativeHistory true G hG ω).native (1/16000) false).search 0).event = some (0,0)) ∧
        (∀ t ∈ Icc (0:ℝ) (1/16000), (nativeHistory false G hG ω).input t 1 = 1) ∧
        (∀ t ∈ Ioc (0:ℝ) (1/16000), (nativeHistory true G hG ω).input t 1 = 2) := by
  obtain ⟨good,hm,hp,hh⟩ := finite_native_pair G hG
  refine ⟨good,hm,hp,?_⟩
  filter_upwards [hh,
    physicalBrownian_good_ae (experiment false G hG).data.toPhysicalNoiseData,
    physicalBrownian_good_ae (experiment true G hG).data.toPhysicalNoiseData]
    with ω hω hc hr hgood
  refine ⟨hω hgood, ?_, ?_⟩
  · simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using
      no_action_no_diagnostic G hG (1/16000) ω hc (by
        simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using (hω hgood).1)
  · simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using
      action_gives_diagnostic G hG (1/16000) ω hr

end
end MindFormal.ValueWitnesses.DiagnosticPair
