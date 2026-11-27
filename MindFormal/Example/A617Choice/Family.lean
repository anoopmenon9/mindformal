import MindFormal.Example.A617Choice.Primitives
import MindFormal.Example.PageFamily

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The exact DW1.9 primitives, with either admitted DW1.8 presence and
with the separately permitted activity-only O counterexample. -/
namespace MindFormal.A617Choice.DescriptionFamily
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Parameters := PageFamily.Parameters
abbrev Coord := PageFamily.Coord

def mind {N : ℕ} (P : Parameters N) (convex activityOnly : Bool) : EquationInstance N 2 Unit
    Unit (Coord N) where
  activity := P.activity
  transform := positivePartTransform
  β := P.β
  η := fun b ↦ P.a * (if b = 0 then 1 else 2)
  τ := fun _ ↦ 1
  rate := fun _ ↦ P.rate
  sensed := Finset.univ
  primary := Finset.univ
  drive := drive P.a
  residue := fun r ↦ P.a * r ()
  presence := presence convex
  delivery := fun u ↦ P.κ (PageFamily.primaryInput u)
  response := id
  gain := PageFamily.gain P.m
  reads := {
    attention := ⟨fun z ↦ score z.val,
      (score_regular).continuous.comp continuous_subtype_val⟩
    output := ⟨fun z ↦ if activityOnly then z.val.1 else score z.val,
      by
        cases activityOnly
        · exact score_regular.continuous.comp continuous_subtype_val
        · exact continuous_fst.comp continuous_subtype_val⟩
    outputs := P.outputs
    awarenessBar := P.awareness
    attentionBar := P.attention
    actionBar := P.action }
  pause := P.pause
  amplitude := fun _ ↦ PageFamily.matrix P.s

/-- Every chosen PageFamily.matrix is constant at all physical and nonphysical arguments. -/
def constantNoise {N : ℕ} (P : Parameters N) (convex activityOnly : Bool) :
    ConstantInstanceNoise (mind P convex activityOnly) :=
  ⟨PageFamily.matrix P.s, fun _ ↦ rfl⟩

/-- The complete primitive regularity fields follow from the formulas and the
primitive parameter signs. No run, admission or behavioral fact is a premise. -/
theorem regular {N : ℕ} (P : Parameters N) (convex activityOnly : Bool) :
    PresenceIndependentRegularity (mind P convex activityOnly).drift := by
  refine {
    transform := oneContent_primitives_lipschitz.1.locallyLipschitz
    drive := fun q _ ↦ drive_branch_regular P.a q
    residue := lipschitzOnBalls_of_locallyLipschitz
      (show LocallyLipschitz (fun r : Unit → ℝ ↦ P.a * r ()) from
        localLipschitz_real_mul (LocallyLipschitz.const P.a)
          (LipschitzWith.eval ()).locallyLipschitz) _
    presence := fun _ _ ↦ ⟨2, (presence_lipschitz convex).mono inter_subset_left⟩
    reward := lipschitzOnBalls_of_locallyLipschitz
      P.κ.toContinuousLinearMap.lipschitzWith.locallyLipschitz _
    response := LipschitzWith.id.locallyLipschitz
    gain := PageFamily.gain_regular P.m
    beta_nonnegative := P.β_pos.le
    beta_le_one := P.β_lt_one.le
    drive_growth := ?_
    reward_growth := primitiveGrowth_of_lipschitz P.κ.toContinuousLinearMap.lipschitzWith _
    response_growth := ⟨1, by norm_num, fun z ↦ by change ‖z‖ ≤ 1 * (1 + ‖z‖); simp⟩
    gain_bound := ⟨2 * P.m, mul_nonneg (by norm_num) P.m_pos.le, ?_⟩ }
  · refine ⟨1 + 2 * P.a, by linarith [P.a_pos], fun u hu q hq v ↦ ?_⟩
    have h := drive_bounds P.a_pos.le hu hq v
    change |drive P.a u q v| ≤ _
    rw [abs_of_nonneg (hu.trans h.1)]
    nlinarith [norm_nonneg v, P.a_pos]
  · intro z hz
    have h := PageFamily.gain_bounds P.m_pos z hz
    change |PageFamily.gain P.m z| ≤ _
    rw [abs_of_pos (P.m_pos.trans_le h.1)]
    exact h.2.le

/-- All fields of InstanceAdmission are proved for every allowed page parameter.
Only coefficient signs and nonnegative linear delivery are primitive data;
regularity, growth, monotonicity, boundary and noise requirements are conclusions. -/
theorem admission {N : ℕ} (P : Parameters N) (convex activityOnly : Bool) : InstanceAdmission
    (mind P convex activityOnly) := by
  let D := P.κ.toContinuousLinearMap.comp PageFamily.primaryInput
  let R : (Unit → ℝ) →L[ℝ] ℝ := P.a • ContinuousLinearMap.proj ()
  refine {
    value_dimension := by norm_num
    horizon_positive := fun _ ↦ by norm_num [mind]
    horizon_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    rate_positive := fun _ ↦ P.rate_pos
    rate_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    learning_positive := fun b ↦ by
      dsimp [mind]
      split_ifs <;> exact mul_pos P.a_pos (by norm_num)
    binding_positive := P.β_pos
    binding_lt_one := P.β_lt_one
    awareness_nonnegative := P.awareness_nonneg
    pause_positive := P.pause_pos
    primary_sensed := fun _ h ↦ h
    regular := regular P convex activityOnly
    drive_bounded_lipschitz := drive_regular P.a
    presence_differentiable := fun r hr ↦
      (presence_deriv convex r hr).differentiableAt.differentiableWithinAt
    presence_derivative_lipschitz := presence_derivative_regular convex
    transform_bounded_lipschitz :=
      lipschitzOnBalls_of_locallyLipschitz oneContent_primitives_lipschitz.1.locallyLipschitz _
    response_bounded_lipschitz :=
      lipschitzOnBalls_of_locallyLipschitz LipschitzWith.id.locallyLipschitz _
    attention_bounded_lipschitz := score_bounded_regular
    output_bounded_lipschitz := by
      cases activityOnly
      · exact score_bounded_regular
      · intro R _
        refine ⟨1, ?_⟩
        change LipschitzOnWith 1 (fun z : NativeReadState 2 Unit ↦ z.val.1) _
        apply LipschitzOnWith.of_dist_le_mul
        intro x _ y _
        simpa only [Function.comp_apply, one_mul] using
          ((LipschitzWith.prod_fst.comp
            (LipschitzWith.subtype_val (fun z : ℝ × Values ↦ 0 ≤ z.1))).dist_le_mul x y)
    transform_growth := primitiveGrowth_of_lipschitz oneContent_primitives_lipschitz.1 _
    residue_growth := primitiveGrowth_of_lipschitz R.lipschitzWith _
    presence_growth := presence_growth convex
    delivery_lipschitz := lipschitzOnBalls_of_locallyLipschitz D.lipschitzWith.locallyLipschitz _
    delivery_growth := primitiveGrowth_of_lipschitz D.lipschitzWith _
    attention_lipschitz := (score_regular).comp (LipschitzWith.subtype_val _).locallyLipschitz
    output_lipschitz := by
      cases activityOnly
      · exact score_regular.comp (LipschitzWith.subtype_val _).locallyLipschitz
      · exact (LipschitzWith.prod_fst.comp (LipschitzWith.subtype_val _)).locallyLipschitz
    attention_growth := score_growth
    output_growth := by
      cases activityOnly
      · exact score_growth
      · refine ⟨1, by norm_num, fun z ↦ ?_⟩
        have h : |z.val.1| ≤ ‖z.val‖ := by simpa using norm_fst_le z.val
        change |z.val.1| ≤ 1 * (1 + ‖z.val‖)
        linarith
    drive_nonnegative := fun u hu q hq v ↦ hu.trans (drive_bounds P.a_pos.le hu hq v).1
    drive_input_monotone := fun q _ v ↦ drive_input_mono P.a_pos.le q v
    drive_attended := ?_
    drive_magnitude_monotone := fun u hu q _ v w h ↦ drive_magnitude_mono P.a_pos.le hu q v w h
    drive_magnitude_bounded := ?_
    drive_zero := fun v ↦ by simp [mind, drive_zero_input]
    presence_nonnegative := (presence_order convex).1
    presence_monotone := (presence_order convex).2.1
    presence_zero := (presence_order convex).2.2
    gain_positive := fun z hz ↦ P.m_pos.trans_le (PageFamily.gain_bounds P.m_pos z hz).1
    gain_monotone := PageFamily.gain_mono P.m_pos.le
    delivery_nonnegative := fun u hu ↦ P.κ_nonnegative _ (fun i ↦ hu ⟨i, Finset.mem_univ i⟩)
    delivery_zero := by change P.κ (0 : Fin N → ℝ) = 0; exact P.κ.map_zero
    response_zero := rfl
    response_monotone := ?_
    attention_activity_monotone := by
      intro v x y hxy
      change (x : ℝ) + v 0 () - v 1 () ≤ (y : ℝ) + v 0 () - v 1 ()
      have hh : (x : ℝ) ≤ (y : ℝ) := hxy
      linarith
    attention_value_monotone := score_value_monotone
    output_activity_monotone := by
      cases activityOnly
      · intro v x y hxy
        change (x : ℝ) + v 0 () - v 1 () ≤ (y : ℝ) + v 0 () - v 1 ()
        have hh : (x : ℝ) ≤ (y : ℝ) := hxy
        linarith
      · exact fun _ _ _ hxy ↦ hxy
    output_value_monotone := by
      cases activityOnly
      · exact score_value_monotone
      · intro b t
        left
        intro x v r s _
        exact le_rfl
    amplitude_lipschitz := fun _ _ ↦ ⟨0, (LipschitzWith.const _).lipschitzOnWith⟩
    amplitude_growth := primitiveGrowth_of_lipschitz (LipschitzWith.const _) _
    activity_amplitude_bounded := ?_
    activity_noise_present := ?_
    relation_noise_present := ?_
    value_noise_present := ?_
    trace_noise_zero := fun _ _ _ _ ↦ rfl }
  · intro u _ v
    have h := drive_focus P.a u v
    change drive P.a u 0 v < drive P.a u 1 v
    nlinarith [P.a_pos]
  · intro u hu q hq v b t
    have hall (w : Values) : |(mind P convex activityOnly).drive u q w| ≤ u + 2 * P.a := by
      have h := drive_bounds P.a_pos.le hu hq w
      change |drive P.a u q w| ≤ _
      exact abs_le.mpr ⟨by linarith [h.1, P.a_pos], h.2⟩
    exact ⟨u + 2 * P.a, fun _ ↦ hall _⟩
  · intro b j
    left
    intro v r s hrs
    by_cases hbj : b = j
    · subst b
      simpa only [mind, id_eq, Function.update_self] using hrs
    · simp only [mind, id_eq, Function.update_of_ne hbj]
      exact le_rfl
  · refine ⟨P.s, fun z _ i ↦ (pi_norm_le_iff_of_nonneg P.s_pos.le).mpr fun j ↦ ?_⟩
    change ‖if j = Sum.inr (Sum.inl i) then P.s else 0‖ ≤ P.s
    split_ifs <;> simp [abs_of_pos P.s_pos, P.s_pos.le]
  · intro z _ i h
    have hh := congrFun h (.inr (.inl i))
    exact P.s_pos.ne' (by simpa [mind, PageFamily.matrix] using hh)
  · intro z _ i j h
    have hh := congrFun h (.inl (i, j))
    exact P.s_pos.ne' (by simpa [mind, PageFamily.matrix] using hh)
  · intro z _ i t h
    have hh := congrFun (congrFun h 0) (.inr (.inr (.inl (i, 0, t))))
    exact P.s_pos.ne' (by simpa [mind, PageFamily.matrix] using hh)

/-- The two value learning rates are unequal, for every family member. -/
theorem rates_differ {N : ℕ} (P : Parameters N) (convex activityOnly : Bool) : (mind P convex
    activityOnly).η 0 ≠ (mind P convex activityOnly).η 1 := by
  have he := P.a_pos
  norm_num [mind]
  linarith

/-- Every scalar nontrace row has strictly positive independent loading, including
both value elements. This is stronger than the PageFamily.matrix-level admission condition. -/
theorem noise_positive {N : ℕ} (P : Parameters N) (convex activityOnly : Bool) (z :
    InstanceArguments N 2 Unit Unit) :
    (∀ i, 0 < (mind P convex activityOnly).amplitude z (.inr (.inl i)) (.inr (.inl i))) ∧
    (∀ i j, 0 < (mind P convex activityOnly).amplitude z (.inl (i, j)) (.inl (i, j))) ∧
    (∀ i b t, 0 < (mind P convex activityOnly).amplitude z (.inr (.inr (.inl (i, b, t))))
      (.inr (.inr (.inl (i, b, t))))) := by
  simp only [mind, PageFamily.matrix, ↓reduceIte]
  exact ⟨fun _ ↦ P.s_pos, fun _ _ ↦ P.s_pos, fun _ _ _ ↦ P.s_pos⟩


end
end MindFormal.A617Choice.DescriptionFamily
