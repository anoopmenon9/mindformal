import MindFormal.Example.BaseInstance
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- 02.9, a built case with two contents and two value elements: one independent source for
every relation, activity and value coordinate, with unit loading; traces have no source. -/
def rankTwoMatrix :
    CoordinateIndex (Fin 2) 2 Unit Unit → CoordinateIndex (Fin 2) 2 Unit Unit → ℝ :=
  Sum.elim (fun ij j ↦ if j = .inl ij then 1 else 0)
    (Sum.elim (fun i j ↦ if j = .inr (.inl i) then 1 else 0)
      (Sum.elim (fun iba j ↦ if j = .inr (.inr (.inl iba)) then 1 else 0) (fun _ _ ↦ 0)))

/-- 02.9, a built case: the base witness's coefficients on two contents and two value
elements (positive-part transform, drive u+q, zero residue, presence and delivery, identity
response, unit gain, constant zero reads with bars one), all contents sensed, primary and
outputs, with the unit coordinate loading `rankTwoMatrix`. -/
def rankTwoInstance :
    EquationInstance 2 2 Unit Unit (CoordinateIndex (Fin 2) 2 Unit Unit) where
  activity := oneContentDriftData.activity
  transform := oneContentDriftData.transform
  β := 1/2
  η := fun _ ↦ 1
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  sensed := Finset.univ
  primary := Finset.univ
  drive := fun u q _ ↦ u+q
  residue := fun _ ↦ 0
  presence := fun _ ↦ 0
  delivery := fun _ _ ↦ 0
  response := id
  gain := fun _ ↦ 1
  reads := ⟨⟨fun _ ↦ 0,continuous_const⟩,⟨fun _ ↦ 0,continuous_const⟩,
    fun _ ↦ true,1,1,1⟩
  pause := fun _ ↦ 1
  amplitude := fun _ ↦ rankTwoMatrix

/-- 02.9, the built case's primitive regularity: constant presence, delivery, residue and
gain, a projection-plus-constant drive, identity response and positive-part transform. -/
theorem rankTwo_regular : PresenceIndependentRegularity rankTwoInstance.drift := by
  refine ⟨oneContent_primitives_lipschitz.1.locallyLipschitz,?_,?_,?_,?_,
    LipschitzWith.id.locallyLipschitz,?_,by norm_num [rankTwoInstance,EquationInstance.drift],
    by norm_num [rankTwoInstance,EquationInstance.drift],?_,?_,?_,?_⟩
  · intro q hq
    exact admitted_lipschitz_on_balls (LipschitzWith.prod_fst.add (LipschitzWith.const q)) _
  · exact admitted_lipschitz_on_balls (LipschitzWith.const _) _
  · exact admitted_lipschitz_on_balls (LipschitzWith.const _) _
  · exact admitted_lipschitz_on_balls (LipschitzWith.const _) _
  · exact admitted_lipschitz_on_balls (LipschitzWith.const _) _
  · refine ⟨1,by norm_num,?_⟩
    intro u hu q hq v
    have hq' : q = 0 ∨ q = 1 := by simpa using hq
    rcases hq' with rfl | rfl <;>
      simp only [rankTwoInstance,EquationInstance.drift,one_mul,add_zero]
    · rw [abs_of_nonneg hu]; linarith [norm_nonneg v]
    · rw [abs_of_nonneg (by linarith)]; linarith [norm_nonneg v]
  · exact ⟨0,le_rfl,fun _ _ ↦ by simp [rankTwoInstance,EquationInstance.drift]⟩
  · exact ⟨1,by norm_num,fun z ↦ by simp [rankTwoInstance,EquationInstance.drift]⟩
  · exact ⟨1,by norm_num,fun _ _ ↦ by norm_num [rankTwoInstance,EquationInstance.drift]⟩

/-- 02.9, the built case's full admission: every index, rate, range, order and zero
condition, C1 regularity and growth, C2 nonzero activity and relation rows and value
matrices, and zero trace rows, checked for the explicit instance. -/
theorem rankTwo_admission : InstanceAdmission rankTwoInstance := by
  refine {
    value_dimension := by norm_num
    horizon_positive := fun _ ↦ by norm_num [rankTwoInstance]
    horizon_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    rate_positive := fun _ ↦ by norm_num [rankTwoInstance]
    rate_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    learning_positive := fun _ ↦ by norm_num [rankTwoInstance]
    binding_positive := by norm_num [rankTwoInstance]
    binding_lt_one := by norm_num [rankTwoInstance]
    awareness_nonnegative := by norm_num [rankTwoInstance]
    pause_positive := fun _ ↦ by norm_num [rankTwoInstance]
    primary_sensed := fun _ h ↦ h
    regular := rankTwo_regular
    drive_bounded_lipschitz := admitted_lipschitz_on_balls
      (LipschitzWith.prod_fst.add (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd)) _
    presence_differentiable := differentiableOn_const 0
    presence_derivative_lipschitz := ?_
    transform_bounded_lipschitz :=
      admitted_lipschitz_on_balls oneContent_primitives_lipschitz.1 _
    response_bounded_lipschitz := admitted_lipschitz_on_balls LipschitzWith.id _
    attention_bounded_lipschitz := fun _ _ ↦ ⟨0,(LipschitzWith.const _).lipschitzOnWith⟩
    output_bounded_lipschitz := fun _ _ ↦ ⟨0,(LipschitzWith.const _).lipschitzOnWith⟩
    transform_growth := admitted_primitive_growth oneContent_primitives_lipschitz.1 _
    residue_growth := admitted_primitive_growth (LipschitzWith.const _) _
    presence_growth := admitted_primitive_growth (LipschitzWith.const _) _
    delivery_lipschitz := admitted_lipschitz_on_balls (LipschitzWith.const _) _
    delivery_growth := admitted_primitive_growth (LipschitzWith.const _) _
    attention_lipschitz := LocallyLipschitz.const _
    output_lipschitz := LocallyLipschitz.const _
    attention_growth := ⟨0,le_rfl,fun _ ↦ by simp [rankTwoInstance]⟩
    output_growth := ⟨0,le_rfl,fun _ ↦ by simp [rankTwoInstance]⟩
    drive_nonnegative := ?_
    drive_input_monotone := fun _ _ _ _ _ _ _ h ↦ add_le_add h le_rfl
    drive_attended := fun _ _ _ ↦ by dsimp [rankTwoInstance]; linarith
    drive_magnitude_monotone := fun _ _ _ _ _ _ _ ↦ le_rfl
    drive_magnitude_bounded := fun u _ q _ _ _ _ ↦ ⟨|u+q|,fun _ ↦ le_rfl⟩
    drive_zero := fun _ ↦ by norm_num [rankTwoInstance]
    presence_nonnegative := fun _ _ ↦ le_rfl
    presence_monotone := fun _ _ _ _ _ ↦ le_rfl
    presence_zero := rfl
    gain_positive := fun _ _ ↦ by norm_num [rankTwoInstance]
    gain_monotone := fun _ _ _ _ _ ↦ le_rfl
    delivery_nonnegative := fun _ _ ↦ le_rfl
    delivery_zero := rfl
    response_zero := rfl
    response_monotone := ?_
    attention_activity_monotone := fun _ _ _ _ ↦ le_rfl
    attention_value_monotone := fun _ _ ↦ Or.inl (fun _ _ _ _ _ ↦ le_rfl)
    output_activity_monotone := fun _ _ _ _ ↦ le_rfl
    output_value_monotone := fun _ _ ↦ Or.inl (fun _ _ _ _ _ ↦ le_rfl)
    amplitude_lipschitz := admitted_lipschitz_on_balls (LipschitzWith.const _) _
    amplitude_growth := admitted_primitive_growth (LipschitzWith.const _) _
    activity_amplitude_bounded := ?_
    activity_noise_present := ?_
    relation_noise_present := ?_
    value_noise_present := ?_
    trace_noise_zero := fun _ _ _ _ ↦ rfl }
  · have hder : fderivWithin ℝ (fun _ : Unit → ℝ ↦ (0 : ℝ)) {r | 0 ≤ r} =
        fun _ ↦ 0 := by funext r; exact fderivWithin_const_apply 0
    change LipschitzOnBalls (fderivWithin ℝ (fun _ : Unit → ℝ ↦ (0 : ℝ))
      {r | 0 ≤ r}) {r | 0 ≤ r}
    rw [hder]
    exact
      (admitted_lipschitz_on_balls (LipschitzWith.const
        (0 : (Unit → ℝ) →L[ℝ] ℝ)) {r : Unit → ℝ | 0 ≤ r})
  · intro u hu q hq v
    have hq' : q = 0 ∨ q = 1 := by simpa using hq
    rcases hq' with rfl | rfl <;> dsimp [rankTwoInstance] <;> linarith
  · intro b j
    refine Or.inl (fun v r₁ r₂ hr ↦ ?_)
    change Function.update v j r₁ b ≤ Function.update v j r₂ b
    by_cases hb : b = j
    · subst hb; simpa using hr
    · simp [Function.update_of_ne hb]
  · refine ⟨1,fun z _ i ↦ ?_⟩
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    change ‖(if j = (.inr (.inl i) : CoordinateIndex (Fin 2) 2 Unit Unit) then (1 : ℝ) else 0)‖ ≤ 1
    split_ifs <;> simp
  · intro z hz i h
    have hh := congrFun h (.inr (.inl i))
    change (if (.inr (.inl i) : CoordinateIndex (Fin 2) 2 Unit Unit) = .inr (.inl i)
      then (1 : ℝ) else 0) = 0 at hh
    simp at hh
  · intro z hz i j h
    have hh := congrFun h (.inl (i,j))
    change (if (.inl (i,j) : CoordinateIndex (Fin 2) 2 Unit Unit) = .inl (i,j)
      then (1 : ℝ) else 0) = 0 at hh
    simp at hh
  · intro z hz i t h
    have hh := congrFun (congrFun h 0) (.inr (.inr (.inl (i,0,t))))
    change (if (.inr (.inr (.inl (i,0,t))) : CoordinateIndex (Fin 2) 2 Unit Unit) =
      .inr (.inr (.inl (i,0,t))) then (1 : ℝ) else 0) = 0 at hh
    simp at hh

/-- 02.9, the built case's value innovation has rank two: against the source increment
that is one on the value sources of (content 0, element 0) and (content 1, element 1) and
zero elsewhere, the content-by-element innovation matrix at the horizon is the identity. -/
theorem rankTwo_value_innovation :
    (Matrix.of fun (i : Fin 2) (b : Fin 2) ↦ ∑ j, rankTwoInstance.amplitude 0
      (.inr (.inr (.inl (i, b, ())))) j *
        (if j = .inr (.inr (.inl (0, 0, ()))) ∨ j = .inr (.inr (.inl (1, 1, ()))) then 1 else 0)
      ).rank = 2 := by
  have h : (Matrix.of fun (i : Fin 2) (b : Fin 2) ↦ ∑ j, rankTwoInstance.amplitude 0
      (.inr (.inr (.inl (i, b, ())))) j *
        (if j = .inr (.inr (.inl (0, 0, ()))) ∨ j = .inr (.inr (.inl (1, 1, ()))) then
          (1 : ℝ) else 0)) = 1 := by
    ext i b
    simp only [Matrix.of_apply, rankTwoInstance, rankTwoMatrix, Sum.elim_inr, Sum.elim_inl]
    rw [Finset.sum_eq_single (.inr (.inr (.inl (i, b, ()))))]
    · fin_cases i <;> fin_cases b <;> simp
    · intro j _ hj; simp [hj]
    · simp
  rw [h, Matrix.rank_one]
  simp

end
end MindFormal
