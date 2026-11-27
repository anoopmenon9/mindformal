import MindFormal.Equations.AdmittedMind
import MindFormal.Equations.SupportRead
import MindFormal.Equations.RationalMind
set_option linter.style.header false

/-!
07.2 and 08.28 (RP1.4): the hidden-unit change on the original instance.
The maps below retain every coordinate and every source loading.
-/

namespace MindFormal
noncomputable section
open Set
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

namespace UnitTransport

section Regularity
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [NormedSpace ℝ G] in
/-- Bounded-set primitive regularity survives a linear argument change
mapping the new physical domain into the old one. -/
theorem balls_precomp {f : F → G} {S : Set E} {D : Set F}
    (hf : LipschitzOnBalls f D) (L : E →L[ℝ] F) (hL : MapsTo L S D) :
    LipschitzOnBalls (f ∘ L) S := by
  intro R hR
  obtain ⟨K, hK⟩ := hf ((‖L‖ + 1) * (R + 1)) (by positivity)
  refine ⟨K * ‖L‖₊, hK.comp L.lipschitzWith.lipschitzOnWith ?_⟩
  intro x hx
  refine ⟨hL hx.1, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx.2
  exact (L.le_opNorm x).trans (by nlinarith [norm_nonneg L, norm_nonneg x])

omit [NormedSpace ℝ E] in
/-- A linear output change preserves bounded-set primitive regularity. -/
theorem balls_postcomp {f : E → F} {S : Set E} (hf : LipschitzOnBalls f S)
    (L : F →L[ℝ] G) : LipschitzOnBalls (L ∘ f) S := by
  intro R hR
  obtain ⟨K, hK⟩ := hf R hR
  exact ⟨‖L‖₊ * K, L.lipschitzWith.comp_lipschitzOnWith hK⟩

omit [NormedSpace ℝ G] in
/-- Primitive linear growth survives a linear change of argument on the
stated domains. No growth claim about the assembled products is used. -/
theorem growth_precomp {f : F → G} {S : Set E} {D : Set F}
    (hf : PrimitiveGrowth f D) (L : E →L[ℝ] F) (hL : MapsTo L S D) :
    PrimitiveGrowth (f ∘ L) S := by
  obtain ⟨K, hK, hf⟩ := hf
  refine ⟨K * (1 + ‖L‖), by positivity, fun x hx ↦ ?_⟩
  exact (hf (L x) (hL hx)).trans (by
    have hb := L.le_opNorm x
    nlinarith [norm_nonneg L, norm_nonneg x])

omit [NormedSpace ℝ E] in
/-- Primitive linear growth survives a linear change of its output units. -/
theorem growth_postcomp {f : E → F} {S : Set E} (hf : PrimitiveGrowth f S)
    (L : F →L[ℝ] G) : PrimitiveGrowth (L ∘ f) S := by
  obtain ⟨K, hK, hf⟩ := hf
  refine ⟨‖L‖ * K, mul_nonneg (norm_nonneg L) hK, fun x hx ↦ ?_⟩
  exact (L.le_opNorm (f x)).trans (by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hf x hx) (norm_nonneg L))
end Regularity

/-- Scalar multiplication as a continuous linear map, for primitive transports. -/
def scalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) : E →L[ℝ] E :=
  a • ContinuousLinearMap.id ℝ E

@[simp] theorem scalar_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (x : E) : scalar a x = a • x := rfl

variable {N n : ℕ} {T Λ J : Type*}

/-- RP1.4's diagonal multiplier: relations gain a, values gain its inverse,
and activities and traces keep their units. -/
def factor (a : ℝ) : CoordinateIndex (Fin N) n T Λ → ℝ :=
  Sum.elim (fun _ ↦ a)
    (Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ a⁻¹) (fun _ ↦ 1)))

/-- RP1.4's state map, on all real coordinate arguments. -/
def state (a : ℝ) (s : MindState (Fin N) n T Λ) : MindState (Fin N) n T Λ :=
  fun c ↦ factor a c * s c

/-- The state map is linear and continuous for finite coordinate sets. -/
def stateLinear [Fintype T] [Fintype Λ] (a : ℝ) :
    MindState (Fin N) n T Λ →L[ℝ] MindState (Fin N) n T Λ :=
  ContinuousLinearMap.pi fun c ↦ factor a c • ContinuousLinearMap.proj c

theorem stateLinear_apply [Fintype T] [Fintype Λ] (a : ℝ)
    (s : MindState (Fin N) n T Λ) : stateLinear a s = state a s := rfl

/-- Nonzero hidden scale has the reciprocal state map as its inverse. -/
theorem state_inv {a : ℝ} (ha : a ≠ 0) (s : MindState (Fin N) n T Λ) :
    state a⁻¹ (state a s) = s := by
  funext c
  rcases c with ij | i | iba | il <;> simp [state, factor, ha]

/-- Pull the value bank back to the original units, leaving activity fixed. -/
def readArgument (a : ℝ) : C(NativeReadState n T, NativeReadState n T) :=
  ⟨fun z ↦ ⟨(z.val.1, a • z.val.2), z.property⟩, by fun_prop⟩

/-- RP1.4's exact primitive coefficient transport for every positive scale.
Admission is a separate obligation; this definition does not assume it. -/
def rescale (I : EquationInstance N n T Λ J) (a : ℝ) (ha : 0 < a) :
    EquationInstance N n T Λ J where
  activity := { I.activity with
    σ := a * I.activity.σ
    σ_pos := mul_pos ha I.activity.σ_pos }
  transform := {
    ψ := fun z ↦ a * I.transform.ψ (z / a)
    nonneg := fun z ↦ mul_nonneg ha.le (I.transform.nonneg _)
    zero_of_nonpos := fun z hz ↦ by rw [I.transform.zero_of_nonpos _
      (div_nonpos_of_nonpos_of_nonneg hz ha.le), mul_zero]
    increasing := fun x hx y hy hxy ↦ mul_lt_mul_of_pos_left
      (I.transform.increasing (div_pos hx ha) (div_pos hy ha)
        ((div_lt_div_iff_of_pos_right ha).mpr hxy)) ha }
  β := a * I.β / (1 - I.β + a * I.β)
  η := fun b ↦ I.η b / a ^ 2
  τ := I.τ
  rate := I.rate
  sensed := I.sensed
  primary := I.primary
  drive := fun u q v ↦ a * I.drive u q (a • v)
  residue := fun r ↦ a * I.residue r
  presence := fun r ↦ a * I.presence r
  delivery := I.delivery
  response := I.response
  gain := fun z ↦ (1 - I.β + a * I.β) * I.gain z / a
  reads := { I.reads with
    attention := I.reads.attention.comp (readArgument a)
    output := I.reads.output.comp (readArgument a) }
  pause := I.pause
  amplitude := fun z c j ↦ factor a c * I.amplitude (state a⁻¹ z.1, z.2) c j

variable [Fintype T] [Fintype Λ] [Fintype J]

/-- The input/value argument change used by the transported drive and reads. -/
def valueArgument (a : ℝ) :
    ℝ × (Fin n → T → ℝ) →L[ℝ] ℝ × (Fin n → T → ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (scalar a)

@[simp] theorem valueArgument_apply (a : ℝ) (z : ℝ × (Fin n → T → ℝ)) :
    valueArgument a z = (z.1, a • z.2) := rfl

/-- The joint input/focus/value argument change retains both input coordinates. -/
def driveArgument (a : ℝ) :
    ℝ × ℝ × (Fin n → T → ℝ) →L[ℝ] ℝ × ℝ × (Fin n → T → ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (valueArgument a)

@[simp] theorem driveArgument_apply (a : ℝ) (z : ℝ × ℝ × (Fin n → T → ℝ)) :
    driveArgument a z = (z.1, z.2.1, a • z.2.2) := rfl

/-- RP1.4's mixing denominator is positive under the original admission. -/
theorem denominator_pos {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    {a : ℝ} (ha : 0 < a) : 0 < 1 - I.β + a * I.β :=
  add_pos (sub_pos.mpr A.binding_lt_one) (mul_pos ha A.binding_positive)

/-- RP1.4 preserves the independent regularity fields of the assembled drift.
The only hypotheses are the original admission and positivity of the scale. -/
theorem regular {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (a : ℝ) (ha : 0 < a) : PresenceIndependentRegularity (rescale I a ha).drift := by
  have hd := denominator_pos A ha
  let d := (1 - I.β + a * I.β) / a
  have hd0 : 0 < d := div_pos hd ha
  refine {
    transform := ?_
    drive := ?_
    residue := ?_
    presence := ?_
    reward := A.regular.reward
    response := A.regular.response
    gain := ?_
    beta_nonnegative := (div_pos (mul_pos ha A.binding_positive) hd).le
    beta_le_one := ?_
    drive_growth := ?_
    reward_growth := A.regular.reward_growth
    response_growth := A.regular.response_growth
    gain_bound := ?_ }
  · simpa only [rescale, EquationInstance.drift, Function.comp_def, scalar_apply,
      smul_eq_mul, div_eq_mul_inv, mul_comm _ a⁻¹] using
      (scalar a : ℝ →L[ℝ] ℝ).lipschitzWith.locallyLipschitz.comp
        (A.regular.transform.comp (scalar a⁻¹ : ℝ →L[ℝ] ℝ).lipschitzWith.locallyLipschitz)
  · intro q hq
    simpa only [rescale, EquationInstance.drift, Function.comp_def,
      valueArgument_apply, scalar_apply, Prod.fst, Prod.snd,
      smul_eq_mul] using
      balls_postcomp (balls_precomp (S := {z : ℝ × (Fin n → T → ℝ) | 0 ≤ z.1})
        (A.regular.drive q hq) (valueArgument (n := n) (T := T) a)
        (fun _ hx ↦ hx)) (scalar a : ℝ →L[ℝ] ℝ)
  · exact balls_postcomp A.regular.residue (scalar a : ℝ →L[ℝ] ℝ)
  · exact balls_postcomp A.regular.presence (scalar a : ℝ →L[ℝ] ℝ)
  · simpa only [rescale, EquationInstance.drift, Function.comp_def, scalar_apply,
      smul_eq_mul, d, div_mul_eq_mul_div] using
      balls_postcomp A.regular.gain (scalar d : ℝ →L[ℝ] ℝ)
  · change a * I.β / (1 - I.β + a * I.β) ≤ 1
    rw [div_le_one hd]
    linarith [A.binding_lt_one]
  · obtain ⟨G, hG, hg⟩ := A.regular.drive_growth
    refine ⟨a * G * (1 + a), by positivity, fun u hu q hq v ↦ ?_⟩
    change |a * I.drive u q (a • v)| ≤ _
    rw [abs_mul, abs_of_pos ha]
    have hnorm : ‖a • v‖ = a * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    have hb := mul_le_mul_of_nonneg_left (hg u hu q hq (a • v)) ha.le
    rw [hnorm] at hb
    refine hb.trans ?_
    calc
      a * (G * (1 + u + a * ‖v‖)) ≤ a * (G * ((1 + a) * (1 + u + ‖v‖))) := by
        gcongr
        nlinarith [norm_nonneg v]
      _ = _ := by ring
  · obtain ⟨M, hM, hm⟩ := A.regular.gain_bound
    refine ⟨d * M, mul_nonneg hd0.le hM, fun z hz ↦ ?_⟩
    change |(1 - I.β + a * I.β) * I.gain z / a| ≤ _
    rw [← div_mul_eq_mul_div, abs_mul, abs_of_pos hd0]
    exact mul_le_mul_of_nonneg_left (hm z hz) hd0.le

omit [Fintype T] [Fintype Λ] in
/-- Scaling the signed coordinates leaves the physical orthant unchanged. -/
theorem state_physical (a : ℝ) (s : MindState (Fin N) n T Λ) :
    PhysicalMindState (state a s) ↔ PhysicalMindState s := by
  simp only [PhysicalMindState, mindActivity, mindTrace, state, factor,
    Sum.elim_inr, Sum.elim_inl, one_mul]

/-- The full noise argument map leaves input and focus unchanged. -/
def noiseArgument (a : ℝ) : InstanceArguments N n T Λ →L[ℝ] InstanceArguments N n T Λ :=
  (stateLinear a⁻¹).prodMap (ContinuousLinearMap.id ℝ _)

@[simp] theorem noiseArgument_apply (a : ℝ) (z : InstanceArguments N n T Λ) :
    noiseArgument a z = (state a⁻¹ z.1, z.2) := rfl

/-- The same state map multiplies every column of each noise row. -/
def noiseRows (a : ℝ) :
    (CoordinateIndex (Fin N) n T Λ → J → ℝ) →L[ℝ]
      (CoordinateIndex (Fin N) n T Λ → J → ℝ) :=
  ContinuousLinearMap.pi fun c ↦ factor a c • ContinuousLinearMap.proj c

/-- The noise argument transport respects precisely the instance's original domain. -/
theorem noiseArgument_domain (a : ℝ) :
    MapsTo (noiseArgument (N := N) (n := n) (T := T) (Λ := Λ) a)
      instanceArgumentDomain instanceArgumentDomain := fun _ hz ↦
    ⟨(state_physical _ _).mpr hz.1, hz.2⟩

/-- The read pullback is globally Lipschitz in the physical read's inherited metric. -/
theorem readArgument_lipschitz (a : ℝ) :
    LipschitzWith ‖valueArgument (n := n) (T := T) a‖₊ (readArgument (n := n) (T := T) a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact (valueArgument a).lipschitzWith.dist_le_mul x.val y.val

/-- The read pullback has the linear map's norm bound, including at zero activity. -/
theorem readArgument_norm (a : ℝ) (z : NativeReadState n T) :
    ‖(readArgument a z).val‖ ≤ ‖valueArgument (n := n) (T := T) a‖ * ‖z.val‖ :=
  (valueArgument a).le_opNorm z.val

/-- A read's bounded-set Lipschitz constants transport through any
continuous read map induced by a linear map on its ambient coordinates. -/
theorem read_balls_linear {f : NativeReadState n T → ℝ}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, LipschitzOnWith K f {z | ‖z.val‖ ≤ R})
    (F : C(NativeReadState n T, NativeReadState n T))
    (L : ℝ × (Fin n → T → ℝ) →L[ℝ] ℝ × (Fin n → T → ℝ))
    (hF : ∀ z, (F z).val = L z.val) :
    ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0,
      LipschitzOnWith K (f ∘ F) {z | ‖z.val‖ ≤ R} := by
  have hLip : LipschitzWith ‖L‖₊ F := LipschitzWith.of_dist_le_mul fun x y ↦ by
    change dist (F x).val (F y).val ≤ _
    rw [hF, hF]
    exact L.lipschitzWith.dist_le_mul x.val y.val
  intro R hR
  obtain ⟨K, hK⟩ := hf (‖L‖ * R) (by positivity)
  refine ⟨K * ‖L‖₊, hK.comp hLip.lipschitzOnWith fun z hz ↦ ?_⟩
  change ‖(F z).val‖ ≤ ‖L‖ * R
  rw [hF]
  exact (L.le_opNorm z.val).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))

/-- Linear read argument changes preserve linear growth, without bounding
the signed value bank. -/
theorem read_growth_linear {f : NativeReadState n T → ℝ}
    (hf : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |f z| ≤ K * (1 + ‖z.val‖))
    (F : C(NativeReadState n T, NativeReadState n T))
    (L : ℝ × (Fin n → T → ℝ) →L[ℝ] ℝ × (Fin n → T → ℝ))
    (hF : ∀ z, (F z).val = L z.val) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |f (F z)| ≤ K * (1 + ‖z.val‖) := by
  obtain ⟨K, hK, hf⟩ := hf
  refine ⟨K * (1 + ‖L‖), by positivity, fun z ↦ ?_⟩
  apply (hf (F z)).trans
  have hb : ‖(F z).val‖ ≤ ‖L‖ * ‖z.val‖ := by rw [hF]; exact L.le_opNorm z.val
  nlinarith [norm_nonneg L, norm_nonneg z.val]

/-- A scalar read pullback is the corresponding linear special case. -/
theorem read_balls {f : NativeReadState n T → ℝ}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, LipschitzOnWith K f {z | ‖z.val‖ ≤ R}) (a : ℝ) :
    ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0,
      LipschitzOnWith K (f ∘ readArgument a) {z | ‖z.val‖ ≤ R} :=
  read_balls_linear hf (readArgument a) (valueArgument a) (fun _ ↦ rfl)

/-- Scalar read growth is the corresponding linear special case. -/
theorem read_growth {f : NativeReadState n T → ℝ}
    (hf : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |f z| ≤ K * (1 + ‖z.val‖)) (a : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |f (readArgument a z)| ≤ K * (1 + ‖z.val‖) :=
  read_growth_linear hf (readArgument a) (valueArgument a) (fun _ ↦ rfl)

omit [Fintype T] in
/-- A scalar value change commutes with replacement of any one bank coordinate. -/
theorem values_update (a : ℝ) (v : Fin n → T → ℝ) (b : Fin n) (t : T) (r : ℝ) :
    a • Function.update v b (Function.update (v b) t r) =
      Function.update (a • v) b (Function.update ((a • v) b) t (a * r)) := by
  classical
  ext j s
  by_cases hj : j = b <;> by_cases hs : s = t <;> simp [hj, hs]

omit [Fintype T] in
/-- Each monotone direction in a read is preserved by a positive value-unit change. -/
theorem read_monotone {f : NativeReadState n T → ℝ} (hf : ReadValueMonotone f)
    {a : ℝ} (ha : 0 < a) : ReadValueMonotone (f ∘ readArgument a) := by
  intro b t
  rcases hf b t with hm | hm
  · left
    intro x v r s hrs
    change f ⟨(x, a • Function.update v b (Function.update (v b) t r)), x.coe_nonneg⟩ ≤
      f ⟨(x, a • Function.update v b (Function.update (v b) t s)), x.coe_nonneg⟩
    rw [values_update, values_update]
    exact hm x (a • v) (mul_le_mul_of_nonneg_left hrs ha.le)
  · right
    intro x v r s hrs
    change f ⟨(x, a • Function.update v b (Function.update (v b) t s)), x.coe_nonneg⟩ ≤
      f ⟨(x, a • Function.update v b (Function.update (v b) t r)), x.coe_nonneg⟩
    rw [values_update, values_update]
    exact hm x (a • v) (mul_le_mul_of_nonneg_left hrs ha.le)

/-- All primitive admission fields survive RP1.4 for every positive scale.
The original admission is the only instance premise; the transported
admission, including full joint noise, is concluded. -/
theorem admitted {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (a : ℝ) (ha : 0 < a) : InstanceAdmission (rescale I a ha) := by
  have hd := denominator_pos A ha
  have ha0 := ha.ne'
  have hd0 : 0 < (1 - I.β + a * I.β) / a := div_pos hd ha
  refine {
    value_dimension := A.value_dimension
    horizon_positive := A.horizon_positive
    horizon_distinct := A.horizon_distinct
    rate_positive := A.rate_positive
    rate_distinct := A.rate_distinct
    learning_positive := fun b ↦ div_pos (A.learning_positive b) (sq_pos_of_pos ha)
    binding_positive := div_pos (mul_pos ha A.binding_positive) hd
    binding_lt_one := ?_
    awareness_nonnegative := A.awareness_nonnegative
    pause_positive := A.pause_positive
    primary_sensed := A.primary_sensed
    regular := regular A a ha
    drive_bounded_lipschitz := ?_
    presence_differentiable := A.presence_differentiable.const_smul a
    presence_derivative_lipschitz := ?_
    transform_bounded_lipschitz := ?_
    response_bounded_lipschitz := A.response_bounded_lipschitz
    attention_bounded_lipschitz := read_balls A.attention_bounded_lipschitz a
    output_bounded_lipschitz := read_balls A.output_bounded_lipschitz a
    transform_growth := ?_
    residue_growth := growth_postcomp A.residue_growth (scalar a : ℝ →L[ℝ] ℝ)
    presence_growth := growth_postcomp A.presence_growth (scalar a : ℝ →L[ℝ] ℝ)
    delivery_lipschitz := A.delivery_lipschitz
    delivery_growth := A.delivery_growth
    attention_lipschitz := A.attention_lipschitz.comp (readArgument_lipschitz a).locallyLipschitz
    output_lipschitz := A.output_lipschitz.comp (readArgument_lipschitz a).locallyLipschitz
    attention_growth := read_growth A.attention_growth a
    output_growth := read_growth A.output_growth a
    drive_nonnegative := fun u hu q hq v ↦ mul_nonneg ha.le (A.drive_nonnegative u hu q hq _)
    drive_input_monotone := fun q hq v u hu w hw huw ↦
      mul_le_mul_of_nonneg_left (A.drive_input_monotone q hq (a • v) hu hw huw) ha.le
    drive_attended := fun u hu v ↦ mul_lt_mul_of_pos_left (A.drive_attended u hu (a • v)) ha
    drive_magnitude_monotone := ?_
    drive_magnitude_bounded := ?_
    drive_zero := fun v ↦ by change a * I.drive 0 0 (a • v) = 0; rw [A.drive_zero, mul_zero]
    presence_nonnegative := fun r hr ↦ mul_nonneg ha.le (A.presence_nonnegative r hr)
    presence_monotone := fun r hr s hs hrs ↦
      mul_le_mul_of_nonneg_left (A.presence_monotone hr hs hrs) ha.le
    presence_zero := by change a * I.presence 0 = 0; rw [A.presence_zero, mul_zero]
    gain_positive := ?_
    gain_monotone := ?_
    delivery_nonnegative := A.delivery_nonnegative
    delivery_zero := A.delivery_zero
    response_zero := A.response_zero
    response_monotone := A.response_monotone
    attention_activity_monotone := fun v ↦ A.attention_activity_monotone (a • v)
    attention_value_monotone := read_monotone A.attention_value_monotone ha
    output_activity_monotone := fun v ↦ A.output_activity_monotone (a • v)
    output_value_monotone := read_monotone A.output_value_monotone ha
    amplitude_lipschitz := balls_postcomp
      (balls_precomp A.amplitude_lipschitz (noiseArgument a) (noiseArgument_domain a)) (noiseRows a)
    amplitude_growth := growth_postcomp
      (growth_precomp A.amplitude_growth (noiseArgument a) (noiseArgument_domain a)) (noiseRows a)
    activity_amplitude_bounded := ?_
    activity_noise_present := ?_
    relation_noise_present := ?_
    value_noise_present := ?_
    trace_noise_zero := ?_ }
  · change a * I.β / (1 - I.β + a * I.β) < 1
    rw [div_lt_one hd]
    linarith [A.binding_lt_one]
  · simpa only [Function.comp_def, scalar_apply, driveArgument_apply,
      Prod.fst, Prod.snd, rescale, smul_eq_mul] using
      balls_postcomp (balls_precomp
        (S := {z : ℝ × ℝ × (Fin n → T → ℝ) | 0 ≤ z.1 ∧ z.2.1 ∈ ({0,1} : Set ℝ)})
        A.drive_bounded_lipschitz
        (driveArgument (n := n) (T := T) a) (fun _ hz ↦ hz)) (scalar a : ℝ →L[ℝ] ℝ)
  · intro R hR
    obtain ⟨K, hK⟩ := balls_postcomp A.presence_derivative_lipschitz
      (scalar a : ((Λ → ℝ) →L[ℝ] ℝ) →L[ℝ] ((Λ → ℝ) →L[ℝ] ℝ)) R hR
    have he (r : Λ → ℝ) (hr : 0 ≤ r) :
        fderivWithin ℝ (rescale I a ha).presence {r | 0 ≤ r} r =
          a • fderivWithin ℝ I.presence {r | 0 ≤ r} r :=
      fderivWithin_const_smul (orthant_uniqueDiffOn Λ r hr)
        (A.presence_differentiable r hr) a
    refine ⟨K, fun x hx y hy ↦ ?_⟩
    rw [he x hx.1, he y hy.1]
    exact hK hx hy
  · simpa only [Function.comp_def, scalar_apply, rescale, smul_eq_mul,
      div_eq_mul_inv, mul_comm _ a⁻¹] using
      balls_postcomp (balls_precomp A.transform_bounded_lipschitz
        (scalar a⁻¹ : ℝ →L[ℝ] ℝ) (mapsTo_univ _ _)) (scalar a : ℝ →L[ℝ] ℝ)
  · simpa only [Function.comp_def, scalar_apply, rescale, smul_eq_mul,
      div_eq_mul_inv, mul_comm _ a⁻¹] using
      growth_postcomp (growth_precomp A.transform_growth
        (scalar a⁻¹ : ℝ →L[ℝ] ℝ) (mapsTo_univ _ _)) (scalar a : ℝ →L[ℝ] ℝ)
  · intro u hu q hq v w hvw
    apply mul_le_mul_of_nonneg_left (A.drive_magnitude_monotone u hu q hq _ _ ?_) ha.le
    intro b t
    simpa only [Pi.smul_apply, smul_eq_mul, abs_mul] using
      mul_le_mul_of_nonneg_left (hvw b t) (abs_nonneg a)
  · intro u hu q hq v b t
    obtain ⟨K, hK⟩ := A.drive_magnitude_bounded u hu q hq (a • v) b t
    refine ⟨a * K, fun r ↦ ?_⟩
    change |a * I.drive u q (a • Function.update v b (Function.update (v b) t r))| ≤ a * K
    rw [values_update, abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (hK (a * r)) ha.le
  · intro z hz
    exact div_pos (mul_pos hd (A.gain_positive z hz)) ha
  · intro z hz w hw hzw
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (A.gain_monotone hz hw hzw) hd.le) ha.le
  · obtain ⟨K, hK⟩ := A.activity_amplitude_bounded
    refine ⟨K, fun z hz i ↦ ?_⟩
    simpa only [noiseArgument_apply, rescale, factor, Sum.elim_inr, Sum.elim_inl, one_mul] using
      hK (noiseArgument a z) ((noiseArgument_domain a) hz) i
  · intro z hz i
    simpa only [noiseArgument_apply, rescale, factor, Sum.elim_inr, Sum.elim_inl, one_mul] using
      A.activity_noise_present (noiseArgument a z) ((noiseArgument_domain a) hz) i
  · intro z hz i j
    exact smul_ne_zero ha0 (A.relation_noise_present (noiseArgument a z)
      ((noiseArgument_domain a) hz) i j)
  · intro z hz i t
    exact smul_ne_zero (inv_ne_zero ha0) (A.value_noise_present (noiseArgument a z)
      ((noiseArgument_domain a) hz) i t)
  · intro z i l j
    change 1 * I.amplitude (state a⁻¹ z.1, z.2) (.inr (.inr (.inr (i, l)))) j = 0
    rw [A.trace_noise_zero, mul_zero]

omit [Fintype T] [Fintype Λ] in
@[simp] theorem activity_state (a : ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) :
    mindActivity (state a s) i = mindActivity s i := by simp [mindActivity, state, factor]

omit [Fintype T] [Fintype Λ] in
@[simp] theorem trace_state (a : ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) :
    mindTrace (state a s) i = mindTrace s i := by ext; simp [mindTrace, state, factor]

omit [Fintype T] [Fintype Λ] in
@[simp] theorem relation_state (a : ℝ) (s : MindState (Fin N) n T Λ) (i j : Fin N) :
    mindRelation (state a s) i j = a * mindRelation s i j := rfl

omit [Fintype T] [Fintype Λ] in
@[simp] theorem value_state (a : ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) :
    mindValue (state a s) i = a⁻¹ • mindValue s i := rfl

/-- The canonical presence gradient transports on the entire physical trace domain. -/
theorem presence_gradient {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (a : ℝ) (ha : 0 < a) (r : Λ → ℝ) (hr : 0 ≤ r) (l : Λ) :
    canonicalPresenceGradient (rescale I a ha).presence r l =
      a * canonicalPresenceGradient I.presence r l := by
  unfold canonicalPresenceGradient
  have he := fderivWithin_const_smul (orthant_uniqueDiffOn Λ r hr)
    (A.presence_differentiable r hr) a
  exact congrArg (fun L : (Λ → ℝ) →L[ℝ] ℝ ↦ L (Pi.single l 1)) he

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- The extended two-branch drive transports at every real input and focus argument. -/
theorem extended_drive (I : EquationInstance N n T Λ J) (a : ℝ) (ha : 0 < a)
    (u q : ℝ) (v : Fin n → T → ℝ) :
    extendedDrive (rescale I a ha).drive u q (a⁻¹ • v) = a * extendedDrive I.drive u q v := by
  simp only [extendedDrive, rescale, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  ring

/-- The presence rate scales with presence even on the solver's real extension. -/
theorem presence_rate {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (a : ℝ) (ha : 0 < a) (s : MindState (Fin N) n T Λ) (i : Fin N) :
    assembledPresenceRate (extendMindData (rescale I a ha).drift) (state a s) i =
      a * assembledPresenceRate (extendMindData I.drift) s i := by
  simp only [assembledPresenceRate, extendMindData, EquationInstance.drift, Function.comp_apply,
    trace_state, activity_state, presence_gradient A a ha _ (positiveVector_properties.2.2.1 _)]
  simp only [rescale, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- III's full residual is invariant under the hidden scale, through the real extension. -/
theorem residual {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (a : ℝ) (ha : 0 < a) (u : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (t : T) (b : Fin n) :
    assembledResidual (extendMindData (rescale I a ha).drift) u (state a s) t b =
      assembledResidual (extendMindData I.drift) u s t b := by
  simp only [assembledResidual]
  simp only [presence_rate A a ha]
  simp only [extendMindData, EquationInstance.drift,
    Function.comp_apply, trace_state, value_state, rescale, Pi.smul_apply, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  field_simp [ha.ne']

omit [Fintype T] [Fintype J] in
/-- Raw transformed supports scale by a on all real solver arguments. -/
theorem inputs (I : EquationInstance N n T Λ J) (a : ℝ) (ha : 0 < a)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) :
    assembledInputs (extendMindData (rescale I a ha).drift) u q (state a s) i =
      a * assembledInputs (extendMindData I.drift) u q s i := by
  have hraw : rawInput
      (fun j ↦ extendedDrive (rescale I a ha).drive (u j) (q j) (mindValue (state a s) j))
      (fun j ↦ a * I.residue (positiveVector (mindTrace s j)))
      (mindRelation (state a s)) (mindActivity (state a s)) i =
        a * rawInput (fun j ↦ extendedDrive I.drive (u j) (q j) (mindValue s j))
          (fun j ↦ I.residue (positiveVector (mindTrace s j)))
          (mindRelation s) (mindActivity s) i := by
    simp only [rawInput, value_state, extended_drive, relation_state, activity_state,
      Finset.mul_sum, mul_add, mul_assoc]
  change a * I.transform.ψ (_ / a) = a * I.transform.ψ _
  congr 2
  have hr : (fun j ↦ (extendMindData (rescale I a ha).drift).residue
      (mindTrace (state a s) j)) = fun j ↦ a * I.residue (positiveVector (mindTrace s j)) := by
    funext j
    simp only [extendMindData, EquationInstance.drift, rescale, Function.comp_apply, trace_state]
  rw [hr]
  change rawInput (fun j ↦ extendedDrive (rescale I a ha).drive (u j) (q j)
      (mindValue (state a s) j)) _ _ _ i / a =
    rawInput (fun j ↦ extendedDrive I.drive (u j) (q j) (mindValue s j))
      (fun j ↦ I.residue (positiveVector (mindTrace s j))) _ _ i
  rw [hraw, mul_div_cancel_left₀ _ ha.ne']

/-- Both writer coefficients have exactly the factors required by RP1.4. -/
theorem writer_factors {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (a : ℝ) (ha : 0 < a) (z : T → Fin n → ℝ) :
    a * (rescale I a ha).gain z * (1 - (rescale I a ha).β) = I.gain z * (1 - I.β) ∧
      (rescale I a ha).gain z * (rescale I a ha).β = I.gain z * I.β := by
  have hd := (denominator_pos A ha).ne'
  have hd' : 1 - I.β + I.β * a ≠ 0 := by simpa only [mul_comm I.β a] using hd
  simp only [rescale]
  constructor
  · field_simp [hd, hd', ha.ne']
    ring
  · field_simp [hd, hd', ha.ne']

/-- RP1.4 conjugates I, both II writers, all III horizons and D4 on every
real argument of the actual extended drift. No constant-gain premise is used. -/
theorem drift {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (a : ℝ) (ha : 0 < a) (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) :
    assembledDrift (extendMindData (rescale I a ha).drift) u q (state a s) =
      state a (assembledDrift (extendMindData I.drift) u q s) := by
  have hδ : (fun t b ↦ |assembledResidual (extendMindData (rescale I a ha).drift) u
      (state a s) t b|) = fun t b ↦ |assembledResidual (extendMindData I.drift) u s t b| := by
    funext t b
    rw [residual A a ha]
  have hI : assembledInputs (extendMindData (rescale I a ha).drift) u q (state a s) =
      fun i ↦ a * assembledInputs (extendMindData I.drift) u q s i := funext (inputs I a ha u q s)
  have hD (i : Fin N) :
      (extendMindData (rescale I a ha).drift).drive (u i) (q i) (mindValue (state a s) i) =
        a * (extendMindData I.drift).drive (u i) (q i) (mindValue s i) :=
    extended_drive I a ha (u i) (q i) (mindValue s i)
  have hδv (t : T) : assembledResidual (extendMindData (rescale I a ha).drift) u (state a s) t =
      assembledResidual (extendMindData I.drift) u s t := funext (residual A a ha u s t)
  funext c
  rcases c with ⟨i,j⟩ | i | ⟨i,b,t⟩ | ⟨i,l⟩
  · simp only [assembledDrift, Sum.elim_inl, state, factor]
    rw [hδ, hD]
    simp only [extendMindData,
      EquationInstance.drift, Function.comp_apply, trace_state, activity_state,
      relation_state, rescale]
    have hd := (denominator_pos A ha).ne'
    simp only [mul_assoc, ← Finset.mul_sum]
    field_simp [hd, ha.ne']
    ring
  · simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, state, factor, one_mul]
    rw [hI]
    simp only [
      extendMindData, EquationInstance.drift, rescale, activity_state,
      SupportRead.scale_target ha.ne']
  · simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, state, factor]
    rw [hδv]
    simp only [extendMindData, EquationInstance.drift, Function.comp_apply,
      trace_state, rescale]
    field_simp [ha.ne']
  · simp only [assembledDrift, Sum.elim_inr, state, factor, one_mul,
      extendMindData, EquationInstance.drift, rescale, activity_state, trace_state]

end UnitTransport
end
end MindFormal
