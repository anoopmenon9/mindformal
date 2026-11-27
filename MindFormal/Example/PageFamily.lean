import MindFormal.Example.PageFunctions
import MindFormal.Example.PageDelivery
set_option linter.style.header false

/-! PG1.6/PG1.14a: one parametric admitted family, with independent positive row noises. -/
namespace MindFormal.PageFamily
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord (N : ℕ) := CoordinateIndex (Fin N) 2 Unit Unit

/-- The page's primitive coefficients and exactly their stated sign/domain restrictions.
The arbitrary delivery is a nonnegative linear map; its construction-specific
strict delivery properties are proved separately, never fields here. -/
structure Parameters (N : ℕ) where
  activity : ActivityParameters
  a : ℝ
  m : ℝ
  s : ℝ
  rate : ℝ
  β : ℝ
  awareness : ℝ
  attention : ℝ
  action : ℝ
  pause : Bool → ℝ
  outputs : Fin N → Bool
  saturated : Bool
  κ : (Fin N → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)
  a_pos : 0 < a
  m_pos : 0 < m
  s_pos : 0 < s
  rate_pos : 0 < rate
  β_pos : 0 < β
  β_lt_one : β < 1
  awareness_nonneg : 0 ≤ awareness
  attention_nonneg : 0 ≤ attention
  action_nonneg : 0 ≤ action
  pause_pos : ∀ c, 0 < pause c
  κ_nonnegative : ∀ u, 0 ≤ u → 0 ≤ κ u

/-- With every content primary, this is the linear identification of the declared
primary-channel restriction with the full input vector. -/
def primaryInput {N : ℕ} : ({i : Fin N // i ∈ Finset.univ} → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj ⟨i, Finset.mem_univ i⟩

/-- Each nontrace coordinate loads only its own independent ground source. -/
def matrix {N : ℕ} (s : ℝ) (c j : Coord N) : ℝ :=
  match c with
  | .inr (.inr (.inr _)) => 0
  | _ => if j = c then s else 0

/-- PG1.6 and PG1.14a differ only in primitive parameter choices, presence and
linear delivery. Both native reads, every coordinate and all noises are retained. -/
def mind {N : ℕ} (P : Parameters N) : EquationInstance N 2 Unit Unit (Coord N) where
  activity := P.activity
  transform := positivePartTransform
  β := P.β
  η := fun b ↦ if b = 0 then 1 else 2
  τ := fun _ ↦ 1
  rate := fun _ ↦ P.rate
  sensed := Finset.univ
  primary := Finset.univ
  drive := drive P.a
  residue := fun r ↦ P.a * r ()
  presence := presence P.saturated
  delivery := fun u ↦ P.κ (primaryInput u)
  response := id
  gain := gain P.m
  reads := {
    attention := ⟨fun z ↦ score P.a z.val,
      (score_regular P.a).continuous.comp continuous_subtype_val⟩
    output := ⟨fun z ↦ score P.a z.val,
      (score_regular P.a).continuous.comp continuous_subtype_val⟩
    outputs := P.outputs
    awarenessBar := P.awareness
    attentionBar := P.attention
    actionBar := P.action }
  pause := P.pause
  amplitude := fun _ ↦ matrix P.s

/-- Every chosen matrix is constant at all physical and nonphysical arguments. -/
def constantNoise {N : ℕ} (P : Parameters N) : ConstantInstanceNoise (mind P) :=
  ⟨matrix P.s, fun _ ↦ rfl⟩

/-- The complete primitive regularity fields follow from the formulas and the
primitive parameter signs. No run, admission or behavioral fact is a premise. -/
theorem regular {N : ℕ} (P : Parameters N) : PresenceIndependentRegularity (mind P).drift := by
  refine {
    transform := oneContent_primitives_lipschitz.1.locallyLipschitz
    drive := fun q _ ↦ drive_branch_regular P.a q
    residue := lipschitzOnBalls_of_locallyLipschitz
      (show LocallyLipschitz (fun r : Unit → ℝ ↦ P.a * r ()) from
        localLipschitz_real_mul (LocallyLipschitz.const P.a)
          (LipschitzWith.eval ()).locallyLipschitz) _
    presence := fun _ _ ↦ ⟨1, (presence_lipschitz P.saturated).mono inter_subset_left⟩
    reward := lipschitzOnBalls_of_locallyLipschitz
      P.κ.toContinuousLinearMap.lipschitzWith.locallyLipschitz _
    response := LipschitzWith.id.locallyLipschitz
    gain := gain_regular P.m
    beta_nonnegative := P.β_pos.le
    beta_le_one := P.β_lt_one.le
    drive_growth := ?_
    reward_growth := primitiveGrowth_of_lipschitz P.κ.toContinuousLinearMap.lipschitzWith _
    response_growth := ⟨1, by norm_num, fun z ↦ by change ‖z‖ ≤ 1 * (1 + ‖z‖); simp⟩
    gain_bound := ⟨2 * P.m, mul_nonneg (by norm_num) P.m_pos.le, ?_⟩ }
  · refine ⟨1 + 3 * P.a, by linarith [P.a_pos], fun u hu q hq v ↦ ?_⟩
    have h := drive_bounds P.a_pos.le hu hq v
    change |drive P.a u q v| ≤ _
    rw [abs_of_nonneg (hu.trans h.1)]
    nlinarith [norm_nonneg v, P.a_pos]
  · intro z hz
    have h := gain_bounds P.m_pos z hz
    change |gain P.m z| ≤ _
    rw [abs_of_pos (P.m_pos.trans_le h.1)]
    exact h.2.le

/-- All fields of InstanceAdmission are proved for every allowed page parameter.
Only coefficient signs and nonnegative linear delivery are primitive data;
regularity, growth, monotonicity, boundary and noise requirements are conclusions. -/
theorem admission {N : ℕ} (P : Parameters N) : InstanceAdmission (mind P) := by
  let D := P.κ.toContinuousLinearMap.comp primaryInput
  let R : (Unit → ℝ) →L[ℝ] ℝ := P.a • ContinuousLinearMap.proj ()
  refine {
    value_dimension := by norm_num
    horizon_positive := fun _ ↦ by norm_num [mind]
    horizon_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    rate_positive := fun _ ↦ P.rate_pos
    rate_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    learning_positive := fun b ↦ by dsimp [mind]; split_ifs <;> norm_num
    binding_positive := P.β_pos
    binding_lt_one := P.β_lt_one
    awareness_nonnegative := P.awareness_nonneg
    pause_positive := P.pause_pos
    primary_sensed := fun _ h ↦ h
    regular := regular P
    drive_bounded_lipschitz := drive_regular P.a
    presence_differentiable := fun r hr ↦
      (presence_deriv P.saturated r hr).differentiableAt.differentiableWithinAt
    presence_derivative_lipschitz := presence_derivative_regular P.saturated
    transform_bounded_lipschitz :=
      lipschitzOnBalls_of_locallyLipschitz oneContent_primitives_lipschitz.1.locallyLipschitz _
    response_bounded_lipschitz :=
      lipschitzOnBalls_of_locallyLipschitz LipschitzWith.id.locallyLipschitz _
    attention_bounded_lipschitz := score_bounded_regular P.a
    output_bounded_lipschitz := score_bounded_regular P.a
    transform_growth := primitiveGrowth_of_lipschitz oneContent_primitives_lipschitz.1 _
    residue_growth := primitiveGrowth_of_lipschitz R.lipschitzWith _
    presence_growth := presence_growth P.saturated
    delivery_lipschitz := lipschitzOnBalls_of_locallyLipschitz D.lipschitzWith.locallyLipschitz _
    delivery_growth := primitiveGrowth_of_lipschitz D.lipschitzWith _
    attention_lipschitz := (score_regular P.a).comp (LipschitzWith.subtype_val _).locallyLipschitz
    output_lipschitz := (score_regular P.a).comp (LipschitzWith.subtype_val _).locallyLipschitz
    attention_growth := score_growth P.a_pos
    output_growth := score_growth P.a_pos
    drive_nonnegative := fun u hu q hq v ↦ hu.trans (drive_bounds P.a_pos.le hu hq v).1
    drive_input_monotone := fun q _ v ↦ drive_input_mono P.a_pos.le q v
    drive_attended := ?_
    drive_magnitude_monotone := fun u hu q _ v w h ↦ drive_magnitude_mono P.a_pos.le hu q v w h
    drive_magnitude_bounded := ?_
    drive_zero := fun v ↦ by simp [mind, drive_zero_input]
    presence_nonnegative := (presence_order P.saturated).1
    presence_monotone := (presence_order P.saturated).2.1
    presence_zero := (presence_order P.saturated).2.2
    gain_positive := fun z hz ↦ P.m_pos.trans_le (gain_bounds P.m_pos z hz).1
    gain_monotone := gain_mono P.m_pos.le
    delivery_nonnegative := fun u hu ↦ P.κ_nonnegative _ (fun i ↦ hu ⟨i, Finset.mem_univ i⟩)
    delivery_zero := by change P.κ (0 : Fin N → ℝ) = 0; exact P.κ.map_zero
    response_zero := rfl
    response_monotone := ?_
    attention_activity_monotone := fun v x y hxy ↦ add_le_add hxy le_rfl
    attention_value_monotone := score_value_monotone P.a_pos
    output_activity_monotone := fun v x y hxy ↦ add_le_add hxy le_rfl
    output_value_monotone := score_value_monotone P.a_pos
    amplitude_lipschitz := fun _ _ ↦ ⟨0, (LipschitzWith.const _).lipschitzOnWith⟩
    amplitude_growth := primitiveGrowth_of_lipschitz (LipschitzWith.const _) _
    activity_amplitude_bounded := ?_
    activity_noise_present := ?_
    relation_noise_present := ?_
    value_noise_present := ?_
    trace_noise_zero := fun _ _ _ _ ↦ rfl }
  · intro u _ v
    have h := drive_focus P.a u 0 1 v
    change drive P.a u 0 v < drive P.a u 1 v
    nlinarith [P.a_pos]
  · intro u hu q hq v b t
    have hall (w : Values) : |(mind P).drive u q w| ≤ u + 3 * P.a := by
      have h := drive_bounds P.a_pos.le hu hq w
      change |drive P.a u q w| ≤ _
      exact abs_le.mpr ⟨by linarith [h.1, P.a_pos], h.2⟩
    exact ⟨u + 3 * P.a, fun _ ↦ hall _⟩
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
    exact P.s_pos.ne' (by simpa [mind, matrix] using hh)
  · intro z _ i j h
    have hh := congrFun h (.inl (i, j))
    exact P.s_pos.ne' (by simpa [mind, matrix] using hh)
  · intro z _ i t h
    have hh := congrFun (congrFun h 0) (.inr (.inr (.inl (i, 0, t))))
    exact P.s_pos.ne' (by simpa [mind, matrix] using hh)

/-- The two value learning rates are unequal, for every family member. -/
theorem rates_differ {N : ℕ} (P : Parameters N) : (mind P).η 0 ≠ (mind P).η 1 := by
  norm_num [mind]

/-- Every scalar nontrace row has strictly positive independent loading, including
both value elements. This is stronger than the matrix-level admission condition. -/
theorem noise_positive {N : ℕ} (P : Parameters N) (z : InstanceArguments N 2 Unit Unit) :
    (∀ i, 0 < (mind P).amplitude z (.inr (.inl i)) (.inr (.inl i))) ∧
    (∀ i j, 0 < (mind P).amplitude z (.inl (i,j)) (.inl (i,j))) ∧
    (∀ i b t, 0 < (mind P).amplitude z (.inr (.inr (.inl (i,b,t))))
      (.inr (.inr (.inl (i,b,t))))) := by
  simp only [mind, matrix, ↓reduceIte]
  exact ⟨fun _ ↦ P.s_pos, fun _ _ ↦ P.s_pos, fun _ _ _ ↦ P.s_pos⟩

end
end MindFormal.PageFamily
