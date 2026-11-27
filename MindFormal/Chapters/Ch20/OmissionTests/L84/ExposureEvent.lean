import MindFormal.Chapters.Ch20.OmissionTests.L84.ExposureControl

set_option linter.style.header false

/-! Positive-noise native examination of the original omitted answer.
This establishes the examination phase only; no later answer is assigned. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal Topology

/-- A rational Taylor-free exponential estimate certifies a substantial
link loss by time three. The reference is the solved full-II row. -/
theorem exam_link_three : examLink 3 < 2000 := by
  have hk : exposureRate 100000 exposureBeta exposureLevel = 289/400 := by
    norm_num [exposureRate,exposureBeta,exposureLevel]
  have he := Real.add_one_le_exp (289/400:ℝ)
  have hp : (5:ℝ) < Real.exp (3*(289/400)) := by
    calc
      _ < (1+(289/400:ℝ))^3 := by norm_num
      _ ≤ (Real.exp (289/400))^3 := by
        simpa only [add_comm] using pow_le_pow_left₀ (by norm_num) he 3
      _ = _ := (Real.exp_nat_mul (289/400) 3).symm
  have hi : Real.exp (-(3*(289/400))) < 1/5 := by
    rw [Real.exp_neg,←one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hp
  dsimp [examLink,exposureLink]
  rw [hk]
  have hneg : -(289/400:ℝ)*3 = -(3*(289/400)) := by ring
  rw [hneg]
  linarith

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam)
variable {Ω : Type*} [MeasurableSpace Ω]

theorem exposure_required_noise (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (z : InstanceArguments 6 1 Unit Unit) :
    let I := (exposureExperiment hν hlam G hG).mind
    (∀ i j, 0 < I.amplitude z (.inl (i,j)) ()) ∧
    (∀ i, 0 < I.amplitude z (.inr (.inl i)) ()) ∧
    (∀ i, 0 < I.amplitude z (.inr (.inr (.inl (i,0,())))) ()) ∧
    (∀ i, I.amplitude z (.inr (.inr (.inr (i,())))) () = 0) := by
  simp [exposureExperiment,exposureInstance,exposureData,omissionData,RationalMind.toInstance,
    (exposure_noise_budget hν hlam).1]

/-- The moving value bank is paid by the same full-state corridor as
activity. No value coordinate of the actual noisy run is held at zero. -/
theorem exposure_output_margin (noise : ℝ) (s : PhysicalState 6 1 Unit Unit) (t : ℝ)
    (hclose : ‖s.val - examState t‖ ≤ 1 / 1000) (i : Fin 6)
    (hout : (exposureInstance hν hlam noise).reads.outputs i = true) :
    (exposureInstance hν hlam noise).reads.output (physicalReadState i s) <
      (exposureInstance hν hlam noise).reads.actionBar := by
  have hi : i ≠ (2:Fin 6) := by
    intro he
    subst i
    norm_num [exposureInstance,exposureData,omissionData,RationalMind.toInstance] at hout
  have hx := (norm_le_pi_norm (s.val-examState t) (.inr (.inl i))).trans hclose
  have hv := (norm_le_pi_norm (s.val-examState t) (.inr (.inr (.inl (i,0,()))))).trans hclose
  have hx' : |mindActivity s.val i| ≤ 1/1000 := by
    simpa [examState,exposureState,mindActivity,hi] using hx
  change |mindValue s.val i 0 ()-0| ≤ 1/1000 at hv
  have ho : (exposureInstance hν hlam noise).reads.output (physicalReadState i s) =
      mindActivity s.val i+(1/1000000)*mindValue s.val i 0 () := by
    simp [exposureInstance,exposureData,omissionData,RationalMind.toInstance,
      RationalMind.readMap,linearRead_apply,physicalReadState]
  rw [ho]
  change _ < (↑(1/10:ℚ):ℝ)
  norm_num only [Rat.cast_div,Rat.cast_ofNat]
  linarith [(abs_le.mp hx').2,(abs_le.mp hv).2]

/-- An admitted exposure with positive noise in every required row has
one measurable event of mass at least 49/51. Native IV selects the question,
the unanswered route weakens, and the unused route retains its learned band.
The stop/quench/common native-test construction remains outside this theorem. -/
theorem exposure_native_event (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    let A := exposureExperiment hν hlam G hG
    let S := A.data.toPhysicalBrownianData
    ∃ good : Set Ω, MeasurableSet good ∧ (49/51:ℝ) ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        (∀ t ∈ Icc (0:ℝ) 3,
          ‖(S.globalData ω).state t-examState t‖ ≤ 1/1000 ∧
          (S.globalData ω).pulse t = heldMode (some 2) ∧
          (S.globalData ω).input t = exposureKnownInput t ∧
          (∀ i, A.mind.reads.outputs i = true →
            A.mind.reads.output (physicalReadState i ((S.globalData ω).realPath t)) <
              A.mind.reads.actionBar)) ∧
        (S.globalData ω).W 0 0 2 = 10000 ∧
        (S.globalData ω).W 3 0 2 < 2001 ∧
        3999 < (S.globalData ω).W 3 1 3 ∧
        (S.globalData ω).W 3 1 3 < 4001 := by
  intro A S
  have : IsProbabilityMeasure S.μ := G.probability
  obtain ⟨good,hgm,hgs,hm,hp⟩ := physical_learning_held_event S
    (fun _ ↦ exposureHeldReference hν hlam 1 3) (exposureControl hν hlam G hG)
  have hb (ω : Ω) (hω : ω ∈ good) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 3) :
      ‖(S.globalData ω).state t-examState t‖ ≤ 1/1000 := by
    have htH : t ∈ Icc 0 ((3:ℝ≥0):ℝ) := by simpa using ht
    have h := (hp ω hω t ht).1
    rw [exposureControl_error] at h
    change ‖(S.globalData ω).state t-
      (exposureHeldReference hν hlam 1 3).path.IccExtend (3:ℝ≥0).coe_nonneg t‖ ≤ _ at h
    rw [ContinuousMap.coe_IccExtend,IccExtend_of_mem _ _ htH,exposureHeld_path] at h
    exact h
  refine ⟨good,hgm,?_,?_⟩
  · change 1-(exposureControl hν hlam G hG).failure ≤ G.μ.real good at hm
    linarith [exposureControl_failure hν hlam G hG]
  · intro ω hω
    have hzero : (S.globalData ω).state 0 = examState 0 := by
      rw [physicalGlobal_state_zero]
      change (exposureHeldReference hν hlam 1 3).start.val = _
      rw [←learningReference_initial]
      exact exposureHeld_path hν hlam 1 3 _
    have hc := norm_le_pi_norm ((S.globalData ω).state 3-examState 3) (.inl (0,2))
    have ha := norm_le_pi_norm ((S.globalData ω).state 3-examState 3) (.inl (1,3))
    have hcb := hc.trans (hb ω hω 3 (by norm_num))
    have hab := ha.trans (hb ω hω 3 (by norm_num))
    change |(S.globalData ω).W 3 0 2-examLink 3| ≤ 1/1000 at hcb
    change |(S.globalData ω).W 3 1 3-4000| ≤ 1/1000 at hab
    refine ⟨fun t ht ↦ ⟨hb ω hω t ht,(hp ω hω t ht).2,
      exposure_actual_input hν hlam G hG ω (hgs hω) t ht.1,
      fun i hi ↦ exposure_output_margin hν hlam _ _ t (hb ω hω t ht) i hi⟩,?_,?_,?_,?_⟩
    · change mindRelation ((S.globalData ω).state 0) 0 2 = 10000
      rw [hzero]
      simp [examState,exposureState,mindRelation,examLink,exposureLink]
    · linarith [(abs_le.mp hcb).2,exam_link_three]
    · linarith [(abs_le.mp hab).1]
    · linarith [(abs_le.mp hab).2]

end
end MindFormal.OmissionTests.L84
