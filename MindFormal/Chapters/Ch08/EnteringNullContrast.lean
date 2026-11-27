import MindFormal.Chapters.Ch08.NullValueLaw
import MindFormal.Run.ChapterBundles

set_option linter.style.header false

/-! The nonzero equal-response example at arbitrary entering information.
The constant-noise adapter needs a measurable physical start and no moment
condition. Both relation writers, the nonconstant gain and native clocks are
retained. The Gaussian increment is identified before stationarity is tested. -/

namespace MindFormal.EnteringNullContrast
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

abbrev CoordN (N : ℕ) := CoordinateIndex (Fin N) 2 Unit Unit
abbrev Coord := CoordN 2
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- A weighted contrast of the two original independent Brownian sources. -/
def innovation (G : EquationGround Ω (CoordN N)) (i : Fin N) (ap am : ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ap * G.brownian (.inr (.inr (.inl (i,0,())))) t ω -
    am * G.brownian (.inr (.inr (.inl (i,1,())))) t ω

theorem innovation_law (G : EquationGround Ω (CoordN N)) (i : Fin N)
    (ap am : ℝ) (t : ℝ≥0) :
    HasLaw (innovation G i ap am t)
      (gaussianReal 0 (ap ^ 2 * (t : ℝ) + am ^ 2 * (t : ℝ)).toNNReal) G.μ := by
  have hp := (G.isBrownian (.inr (.inr (.inl (i,0,()))))).hasLaw_eval t
  have hm := (G.isBrownian (.inr (.inr (.inl (i,1,()))))).hasLaw_eval t
  have hi := (G.joint_independent.indepFun (show
    (Sum.inr (Sum.inr (Sum.inl (i,0,()))) : CoordN N) ≠
      .inr (.inr (.inl (i,1,()))) by simp)).comp
        (measurable_pi_apply t) (measurable_pi_apply t)
  have hsum := gaussianReal_add_gaussianReal_of_indepFun
    (hi.comp (by fun_prop : Measurable (fun x : ℝ ↦ ap * x))
      (by fun_prop : Measurable (fun x : ℝ ↦ -am * x)))
    (gaussianReal_const_mul hp ap) (gaussianReal_const_mul hm (-am))
  refine ⟨(hp.aemeasurable.const_mul ap).sub (hm.aemeasurable.const_mul am), ?_⟩
  have hv : (ap ^ 2 * (t : ℝ) + am ^ 2 * (t : ℝ)).toNNReal =
      NNReal.mk (ap ^ 2) (sq_nonneg ap) * t +
        NNReal.mk ((-am) ^ 2) (sq_nonneg (-am)) * t := by
    apply NNReal.eq
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, neg_sq]
    exact Real.coe_toNNReal _ (add_nonneg
      (mul_nonneg (sq_nonneg ap) t.coe_nonneg)
      (mul_nonneg (sq_nonneg am) t.coe_nonneg))
  change Measure.map (fun ω ↦ ap * G.brownian _ t ω - am * G.brownian _ t ω) G.μ = _
  simpa only [Function.comp_def, Pi.add_def, sub_eq_add_neg,
    neg_mul, mul_zero, zero_add, hv] using hsum

theorem innovation_variance (G : EquationGround Ω (CoordN N)) (i : Fin N)
    (ep em ηp ηm : ℝ) (t : ℝ≥0) :
    Var[innovation G i (ep / ηp) (em / ηm) t; G.μ] =
      (t : ℝ) * (ep ^ 2 / ηp ^ 2 + em ^ 2 / ηm ^ 2) := by
  rw [(innovation_law G i (ep / ηp) (em / ηm) t).variance_eq,
    variance_id_gaussianReal, Real.coe_toNNReal _ (by positivity)]
  ring

theorem innovation_independent (G : EquationGround Ω (CoordN N)) (i : Fin N)
    (ap am : ℝ) (t : ℝ≥0) {X : Ω → ℝ}
    (entering : Measurable[G.filtration 0] X) :
    IndepFun X (innovation G i ap am t) G.μ := by
  let hB : BrownianFiltration G.μ G.filtration G.brownian :=
    ⟨G.isBrownian, G.adapted, G.joint_independent, G.future_independent⟩
  have hi := hB.indepFun_future entering (H := fun f ↦
    ap * f ((.inr (.inr (.inl (i,0,())))),t) -
      am * f ((.inr (.inr (.inl (i,1,())))),t))
    (by fun_prop)
  apply hi.congr (ae_eq_refl X)
  filter_upwards [(G.isBrownian (.inr (.inr (.inl (i,0,()))))).eval_zero_ae_eq_zero,
    (G.isBrownian (.inr (.inr (.inl (i,1,()))))).eval_zero_ae_eq_zero] with ω hp hm
  simp only [innovation, zero_add, hp, hm, sub_zero]

abbrev historyOf (E : AdmittedExperiment Ω N 2 Unit Unit (CoordN N)) (ω : Ω) :=
  E.data.toPhysicalNoiseData.globalData ω

def projectionOf (E : AdmittedExperiment Ω N 2 Unit Unit (CoordN N)) (i : Fin N)
    (s : MindState (Fin N) 2 Unit Unit) : ℝ :=
  mindValue s i 0 () / E.mind.η 0 - mindValue s i 1 () / E.mind.η 1

theorem projectionOf_measurable (E : AdmittedExperiment Ω N 2 Unit Unit (CoordN N))
    (i : Fin N) : Measurable (projectionOf E i) := by
  exact ((measurable_pi_apply _).div_const _).sub
    ((measurable_pi_apply _).div_const _)

/-- Rates and both independent value amplitudes are arbitrary. Equal response
and constant diagonal value rows are primitive source choices. The actual
contrast, including its entering value, is derived from the complete III. -/
theorem weighted_native_identity (E : AdmittedExperiment Ω N 2 Unit Unit (CoordN N))
    (ep em : ℝ)
    (equalResponse : ∀ z, E.mind.response z 0 = E.mind.response z 1)
    (valueRows : ∀ i b j, E.constant.matrix (.inr (.inr (.inl (i, b, ())))) j =
      if j = .inr (.inr (.inl (i, b, ()))) then (if b = 0 then ep else em) else 0) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ, 0 ≤ t → ∀ i : Fin N,
      projectionOf E i ((historyOf E ω).state t) =
        projectionOf E i (E.start.state ω).val +
          innovation E.ground i (ep / E.mind.η 0) (em / E.mind.η 1) t.toNNReal ω := by
  let S := E.data.toPhysicalNoiseData
  filter_upwards [physicalBrownian_global_identification S] with ω hω t ht i
  let R := historyOf E ω
  have hp : R.data.η 0 ≠ 0 := (E.admission.learning_positive 0).ne'
  have hm : R.data.η 1 ≠ 0 := (E.admission.learning_positive 1).ne'
  have he := actual_swap_contrast R t ht i () 0 1 hp hm equalResponse
  have hd (b : Fin 2) : R.driver t.toNNReal (.inr (.inr (.inl (i, b, ())))) =
      (if b = 0 then ep else em) *
        E.ground.brownian (.inr (.inr (.inl (i, b, ())))) t.toNNReal ω := by
    rw [hω.1]
    change (∑ j, E.constant.matrix (.inr (.inr (.inl (i, b, ())))) j *
      E.ground.brownian j t.toNNReal ω) = _
    simp only [valueRows, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  rw [physicalGlobal_state_zero R] at he
  simp only [hd, ite_true, Fin.isValue, one_ne_zero, ite_false] at he
  change projectionOf E i (R.state t) - projectionOf E i (E.start.state ω).val =
    ep * E.ground.brownian _ t.toNNReal ω / E.mind.η 0 -
      em * E.ground.brownian _ t.toNNReal ω / E.mind.η 1 at he
  dsimp only [innovation]
  change projectionOf E i (R.state t) = _
  linear_combination he

theorem weighted_no_stationary_state (E : AdmittedExperiment Ω N 2 Unit Unit (CoordN N))
    (ep em : ℝ) (positive : 0 < ep)
    (equalResponse : ∀ z, E.mind.response z 0 = E.mind.response z 1)
    (valueRows : ∀ i b j, E.constant.matrix (.inr (.inr (.inl (i, b, ())))) j =
      if j = .inr (.inr (.inl (i, b, ()))) then (if b = 0 then ep else em) else 0)
    (i : Fin N) (t : ℝ≥0) (ht : 0 < t) :
    ¬ IdentDistrib (fun ω ↦ (E.start.state ω).val)
      (fun ω ↦ (historyOf E ω).state t) E.ground.μ E.ground.μ := by
  let := E.ground.probability
  intro hs
  have hX := (projectionOf_measurable E i).comp E.start.measurable
  have hsame := hs.comp (projectionOf_measurable E i)
  have he : (fun ω ↦ projectionOf E i ((historyOf E ω).state t)) =ᵐ[E.ground.μ]
      (fun ω ↦ projectionOf E i (E.start.state ω).val +
        innovation E.ground i (ep / E.mind.η 0) (em / E.mind.η 1) t ω) := by
    filter_upwards [weighted_native_identity E ep em equalResponse valueRows] with ω hω
    simpa only [Real.toNNReal_coe] using hω t t.coe_nonneg i
  have hpositive : 0 < ((ep / E.mind.η 0) ^ 2 * (t : ℝ) +
      (em / E.mind.η 1) ^ 2 * (t : ℝ)).toNNReal := by
    apply Real.toNNReal_pos.mpr
    exact add_pos_of_pos_of_nonneg
      (mul_pos (sq_pos_of_pos (div_pos positive (E.admission.learning_positive 0))) ht)
      (mul_nonneg (sq_nonneg _) t.coe_nonneg)
  apply not_identDistrib_add_gaussian
    ((hX.mono (E.ground.filtration.le 0) le_rfl).aemeasurable)
    (innovation_independent E.ground i _ _ t hX)
    (innovation_law E.ground i _ _ t) hpositive
  exact hsame.trans (IdentDistrib.of_ae_eq hsame.aemeasurable_snd he)

/-- The complete admitted mind with nonconstant surprise gain and both writers.
Only the entering physical information varies; no square moment is requested. -/
def experiment (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (X : EquationStart G 2 2 Unit Unit) : AdmittedExperiment Ω 2 2 Unit Unit Coord where
  mind := ChoicePreparations.Awareness.mind 1
  admission := ChoicePreparations.Awareness.admitted (by norm_num)
  constant := ChoicePreparations.Awareness.constant 1
  ground := G
  completed := hG
  world := ChoicePreparations.Awareness.world 1 G
  start := X

abbrev history (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (X : EquationStart G 2 2 Unit Unit) (ω : Ω) :=
  (experiment G hG X).data.toPhysicalNoiseData.globalData ω

/-- This is the nonzero equal-response corner, rather than the
zero-response Brownian witness. Both response elements equal the full sum. -/
theorem concrete_response_nonzero (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (X : EquationStart G 2 2 Unit Unit) :
    (∀ z,(experiment G hG X).mind.response z 0 =
      (experiment G hG X).mind.response z 1) ∧
    ∃ z,(experiment G hG X).mind.response z 0 ≠ 0 := by
  refine ⟨fun _ ↦ rfl,fun _ ↦ (1:ℝ),?_⟩
  norm_num [experiment,ChoicePreparations.Awareness.mind,
    ChoicePreparations.Awareness.data,RationalMind.toInstance,Fin.sum_univ_succ]

theorem concrete_value_rows (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (X : EquationStart G 2 2 Unit Unit) :
    ∀ i b j,(experiment G hG X).constant.matrix (.inr (.inr (.inl (i,b,())))) j =
      if j = .inr (.inr (.inl (i,b,()))) then 1 else 0 := by
  intro i b j
  simp [experiment,ChoicePreparations.Awareness.constant,ChoicePreparations.Awareness.loading]

def projection (i : Fin 2) (s : MindState (Fin 2) 2 Unit Unit) : ℝ :=
  mindValue s i 0 () - mindValue s i 1 ()

theorem projection_measurable (i : Fin 2) : Measurable (projection i) := by
  exact (measurable_pi_apply _).sub (measurable_pi_apply _)

theorem native_identity (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (X : EquationStart G 2 2 Unit Unit) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 2,
      projection i ((history G hG X ω).state t) =
        projection i (X.state ω).val + innovation G i 1 1 t.toNNReal ω := by
  let S := (experiment G hG X).data.toPhysicalNoiseData
  filter_upwards [physicalBrownian_global_identification S] with ω hω t ht i
  let R := history G hG X ω
  have hη (b : Fin 2) : R.data.η b = 1 := by
    change ((1 : ℚ) : ℝ) = 1
    norm_num
  have hp : R.data.η 0 ≠ 0 := by rw [hη]; norm_num
  have hm : R.data.η 1 ≠ 0 := by rw [hη]; norm_num
  have hk : ∀ z, R.data.response z 0 = R.data.response z 1 := fun _ ↦ rfl
  have he := actual_swap_contrast R t ht i () 0 1 hp hm hk
  have hd (b : Fin 2) : R.driver t.toNNReal (.inr (.inr (.inl (i, b, ())))) =
      G.brownian (.inr (.inr (.inl (i, b, ())))) t.toNNReal ω := by
    rw [hω.1]
    simp [S, PhysicalNoiseData.driver, experiment, AdmittedExperiment.data,
      AdmittedExperiment.toNoise, NoiseExperiment.data, admittedData,
      AmplitudeData.toPhysicalNoiseData, ConstantInstanceNoise.noise,
      ChoicePreparations.Awareness.constant, ConstantNoise.driver,
      constantLoading, ChoicePreparations.Awareness.loading]
  rw [physicalGlobal_state_zero R] at he
  simp only [hη, div_one, hd] at he
  change projection i (R.state t) - projection i (X.state ω).val =
    G.brownian _ t.toNNReal ω - G.brownian _ t.toNNReal ω at he
  change projection i (R.state t) = _
  dsimp only [innovation]
  linarith

/-- No stationary whole-state distribution, including entering distributions
without first or second moments. Stationarity is tested on the constructed
complete path, and the projected independent increment is derived above. -/
theorem no_stationary_state (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (X : EquationStart G 2 2 Unit Unit)
    (t : ℝ≥0) (ht : 0 < t) :
    ¬ IdentDistrib (fun ω ↦ (X.state ω).val)
      (fun ω ↦ (history G hG X ω).state t) G.μ G.μ := by
  let := G.probability
  intro hs
  have hX := (projection_measurable 0).comp X.measurable
  have hsame := hs.comp (projection_measurable 0)
  have he : (fun ω ↦ projection 0 ((history G hG X ω).state t)) =ᵐ[G.μ]
      (fun ω ↦ projection 0 (X.state ω).val + innovation G 0 1 1 t ω) := by
    filter_upwards [native_identity G hG X] with ω hω
    simpa only [Real.toNNReal_coe] using hω t t.coe_nonneg 0
  have hlaw := innovation_law G 0 1 1 t
  have hpositive : 0 < (1 ^ 2 * (t : ℝ) + 1 ^ 2 * (t : ℝ)).toNNReal := by
    apply Real.toNNReal_pos.mpr
    positivity
  apply not_identDistrib_add_gaussian
    ((hX.mono (G.filtration.le 0) le_rfl).aemeasurable)
    (innovation_independent G 0 1 1 t hX) hlaw hpositive
  exact hsame.trans (IdentDistrib.of_ae_eq hsame.aemeasurable_snd he)

/-- Positive-loading version of (5) on the actual weighted contrast. -/
theorem weighted_contrast_result
    (E : AdmittedExperiment Ω N 2 Unit Unit (CoordN N)) (i : Fin N) (ep em : ℝ)
    (positive : 0 < ep ∧ 0 < em)
    (equalResponse : ∀ z, E.mind.response z 0 = E.mind.response z 1)
    (valueRows : ∀ i b j, E.constant.matrix (.inr (.inr (.inl (i, b, ())))) j =
      if j = .inr (.inr (.inl (i, b, ()))) then (if b = 0 then ep else em) else 0) :
    (∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ, 0 ≤ t → ∀ i : Fin N,
      projectionOf E i ((historyOf E ω).state t) =
        projectionOf E i (E.start.state ω).val +
          innovation E.ground i (ep / E.mind.η 0) (em / E.mind.η 1) t.toNNReal ω) ∧
    (∀ i t, HasLaw (innovation E.ground i (ep / E.mind.η 0) (em / E.mind.η 1) t)
      (gaussianReal 0 ((t : ℝ) *
        (ep ^ 2 / E.mind.η 0 ^ 2 + em ^ 2 / E.mind.η 1 ^ 2)).toNNReal) E.ground.μ ∧
      Var[innovation E.ground i (ep / E.mind.η 0) (em / E.mind.η 1) t; E.ground.μ] =
        (t : ℝ) * (ep ^ 2 / E.mind.η 0 ^ 2 + em ^ 2 / E.mind.η 1 ^ 2) ∧
      ((0 < t) → 0 < (t : ℝ) *
        (ep ^ 2 / E.mind.η 0 ^ 2 + em ^ 2 / E.mind.η 1 ^ 2))) ∧
    (∀ i t, IndepFun (fun ω ↦ projectionOf E i (E.start.state ω).val)
      (innovation E.ground i (ep / E.mind.η 0) (em / E.mind.η 1) t) E.ground.μ) ∧
    (∀ t : ℝ≥0, 0 < t → ¬ IdentDistrib (fun ω ↦ (E.start.state ω).val)
      (fun ω ↦ (historyOf E ω).state t) E.ground.μ E.ground.μ) := by
  refine ⟨weighted_native_identity E ep em equalResponse valueRows, ?_, ?_, ?_⟩
  · intro i t
    have he : (ep / E.mind.η 0) ^ 2 * (t : ℝ) +
        (em / E.mind.η 1) ^ 2 * (t : ℝ) =
        (t : ℝ) * (ep ^ 2 / E.mind.η 0 ^ 2 + em ^ 2 / E.mind.η 1 ^ 2) := by ring
    refine ⟨?_, innovation_variance E.ground i ep em _ _ t, ?_⟩
    · simpa only [he] using (innovation_law E.ground i
        (ep / E.mind.η 0) (em / E.mind.η 1) t)
    · intro ht
      exact mul_pos ht (add_pos
        (div_pos (sq_pos_of_pos positive.1) (sq_pos_of_pos (E.admission.learning_positive 0)))
        (div_pos (sq_pos_of_pos positive.2) (sq_pos_of_pos (E.admission.learning_positive 1))))
  · intro i t
    exact innovation_independent E.ground i _ _ t
      ((projectionOf_measurable E i).comp E.start.measurable)
  · exact fun t ht ↦ weighted_no_stationary_state E ep em positive.1
      equalResponse valueRows i t ht

end
end MindFormal.EnteringNullContrast
