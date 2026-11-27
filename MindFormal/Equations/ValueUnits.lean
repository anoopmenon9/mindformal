import MindFormal.Equations.UnitTransport
set_option linter.style.header false

/-! RP1.5: an arbitrary positive diagonal on value kinds, shared by every
content and horizon. The response and actual residual-dependent gain are
conjugated along with delivery, drives, reads and full diffusion rows. -/
namespace MindFormal
noncomputable section
open Set
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
namespace ValueUnits
open UnitTransport (balls_precomp balls_postcomp growth_precomp growth_postcomp)
variable {N n : ℕ} {T Λ J : Type*}

/-- A separate unit multiplier for every value kind. -/
def values (h : Fin n → ℝ) (v : Fin n → T → ℝ) : Fin n → T → ℝ :=
  fun b t ↦ h b * v b t

/-- The corresponding diagonal on one value vector. -/
def vector (h : Fin n → ℝ) (v : Fin n → ℝ) : Fin n → ℝ := fun b ↦ h b * v b

/-- Values change units; relations, activities and traces retain theirs. -/
def factor (h : Fin n → ℝ) : CoordinateIndex (Fin N) n T Λ → ℝ :=
  Sum.elim (fun _ ↦ 1)
    (Sum.elim (fun _ ↦ 1) (Sum.elim (fun iba ↦ h iba.2.1) (fun _ ↦ 1)))

/-- The value-unit map on the complete real state. -/
def state (h : Fin n → ℝ) (s : MindState (Fin N) n T Λ) : MindState (Fin N) n T Λ :=
  fun c ↦ factor h c * s c

/-- Every signed value coordinate is pulled back to its original units. -/
def readArgument (h : Fin n → ℝ) : C(NativeReadState n T, NativeReadState n T) :=
  ⟨fun z ↦ ⟨(z.val.1, values h z.val.2), z.property⟩, by
    have hv : Continuous (values (T := T) h) := by unfold values; fun_prop
    fun_prop⟩

/-- The full RP1.5 primitive instance, before proving its admission. -/
def rescale (I : EquationInstance N n T Λ J) (h : Fin n → ℝ) :
    EquationInstance N n T Λ J where
  activity := I.activity
  transform := I.transform
  β := I.β
  η := I.η
  τ := I.τ
  rate := I.rate
  sensed := I.sensed
  primary := I.primary
  drive := fun u q v ↦ I.drive u q (values (fun b ↦ (h b)⁻¹) v)
  residue := I.residue
  presence := I.presence
  delivery := fun u ↦ vector h (I.delivery u)
  response := fun z ↦ vector h (I.response (vector (fun b ↦ (h b)⁻¹) z))
  gain := fun z ↦ I.gain (fun t b ↦ (h b)⁻¹ * z t b)
  reads := { I.reads with
    attention := I.reads.attention.comp (readArgument (fun b ↦ (h b)⁻¹))
    output := I.reads.output.comp (readArgument (fun b ↦ (h b)⁻¹)) }
  pause := I.pause
  amplitude := fun z c j ↦ factor h c * I.amplitude (state (fun b ↦ (h b)⁻¹) z.1, z.2) c j

variable [Fintype T] [Fintype Λ] [Fintype J]

/-- The bank diagonal is continuous and linear. -/
def valuesLinear (h : Fin n → ℝ) : (Fin n → T → ℝ) →L[ℝ] (Fin n → T → ℝ) :=
  ContinuousLinearMap.pi fun b ↦ h b • ContinuousLinearMap.proj b

/-- The one-horizon vector diagonal is continuous and linear. -/
def vectorLinear (h : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun b ↦ h b • ContinuousLinearMap.proj b

/-- The drive's input coordinate is fixed while its value bank changes. -/
def valueArgument (h : Fin n → ℝ) :
    ℝ × (Fin n → T → ℝ) →L[ℝ] ℝ × (Fin n → T → ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (valuesLinear h)

/-- The drive's input and focus coordinates are both fixed. -/
def driveArgument (h : Fin n → ℝ) :
    ℝ × ℝ × (Fin n → T → ℝ) →L[ℝ] ℝ × ℝ × (Fin n → T → ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (valueArgument h)

/-- The gain's complete horizon bank changes by the same kind diagonal. -/
def gainArgument (h : Fin n → ℝ) : (T → Fin n → ℝ) →L[ℝ] (T → Fin n → ℝ) :=
  ContinuousLinearMap.pi fun t ↦ (vectorLinear h).comp (ContinuousLinearMap.proj t)

/-- The full state diagonal is continuous and linear. -/
def stateLinear (h : Fin n → ℝ) :
    MindState (Fin N) n T Λ →L[ℝ] MindState (Fin N) n T Λ :=
  ContinuousLinearMap.pi fun c ↦ factor h c • ContinuousLinearMap.proj c

/-- Input and focus stay fixed in the inverse amplitude argument. -/
def noiseArgument (h : Fin n → ℝ) :
    InstanceArguments N n T Λ →L[ℝ] InstanceArguments N n T Λ :=
  (stateLinear (fun b ↦ (h b)⁻¹)).prodMap (ContinuousLinearMap.id ℝ _)

omit [Fintype T] [Fintype Λ] in
/-- The full inverse argument map has the stated coordinate formula. -/
@[simp] theorem noiseArgument_apply (h : Fin n → ℝ) (z : InstanceArguments N n T Λ) :
    noiseArgument h z = (state (fun b ↦ (h b)⁻¹) z.1, z.2) := rfl

/-- Every column of every value row changes by its value-kind multiplier. -/
def noiseRows (h : Fin n → ℝ) :
    (CoordinateIndex (Fin N) n T Λ → J → ℝ) →L[ℝ]
      (CoordinateIndex (Fin N) n T Λ → J → ℝ) :=
  ContinuousLinearMap.pi fun c ↦ factor h c • ContinuousLinearMap.proj c

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- Reciprocal kind units undo the state map. -/
theorem state_inv {h : Fin n → ℝ} (hh : ∀ b, h b ≠ 0) (s : MindState (Fin N) n T Λ) :
    state (fun b ↦ (h b)⁻¹) (state h s) = s := by
  funext c
  rcases c with ij | (i | (iba | il)) <;> simp [state, factor, hh]

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- The physical orthant is unchanged by all value-unit maps. -/
theorem state_physical (h : Fin n → ℝ) (s : MindState (Fin N) n T Λ) :
    PhysicalMindState (state h s) ↔ PhysicalMindState s := by
  simp [PhysicalMindState, mindActivity, mindTrace, state, factor]

omit [Fintype T] [Fintype Λ] in
/-- The amplitude argument remains in exactly the original physical domain. -/
theorem noiseArgument_domain (h : Fin n → ℝ) :
    MapsTo (noiseArgument (N := N) (n := n) (T := T) (Λ := Λ) h)
      instanceArgumentDomain instanceArgumentDomain :=
  fun _ hz ↦ ⟨(state_physical _ _).mpr hz.1, hz.2⟩

/-- Positivity of the kind units preserves independent coefficient regularity,
including a nonconstant gain evaluated on the inverse residual bank. -/
theorem regular {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (h : Fin n → ℝ) (hh : ∀ b, 0 < h b) :
    PresenceIndependentRegularity (rescale I h).drift := by
  let hinv : Fin n → ℝ := fun b ↦ (h b)⁻¹
  have hinv0 : ∀ b, 0 ≤ hinv b := fun b ↦ (inv_pos.mpr (hh b)).le
  refine {
    transform := A.regular.transform
    drive := fun q hq ↦ balls_precomp (A.regular.drive q hq) (valueArgument hinv)
      (fun _ hx ↦ hx)
    residue := A.regular.residue
    presence := A.regular.presence
    reward := balls_postcomp A.regular.reward (vectorLinear h)
    response := ?_
    gain := balls_precomp A.regular.gain (gainArgument hinv)
      (fun z hz t b ↦ mul_nonneg (hinv0 b) (hz t b))
    beta_nonnegative := A.regular.beta_nonnegative
    beta_le_one := A.regular.beta_le_one
    drive_growth := ?_
    reward_growth := ?_
    response_growth := ?_
    gain_bound := ?_ }
  · exact (vectorLinear h).lipschitzWith.locallyLipschitz.comp
      (A.regular.response.comp (vectorLinear hinv).lipschitzWith.locallyLipschitz)
  · obtain ⟨G, hG, hg⟩ := A.regular.drive_growth
    refine ⟨G * (1 + ‖valuesLinear (T := T) hinv‖), by positivity, fun u hu q hq v ↦ ?_⟩
    apply (hg u hu q hq (values hinv v)).trans
    have hb := (valuesLinear hinv).le_opNorm v
    change ‖values hinv v‖ ≤ ‖valuesLinear (T := T) hinv‖ * ‖v‖ at hb
    calc
      G * (1 + u + ‖values hinv v‖) ≤
          G * ((1 + ‖valuesLinear (T := T) hinv‖) * (1 + u + ‖v‖)) := by
        gcongr
        nlinarith [norm_nonneg (valuesLinear (T := T) hinv), norm_nonneg v]
      _ = _ := by ring
  · obtain ⟨G, hG, hg⟩ := A.regular.reward_growth
    refine ⟨‖vectorLinear h‖ * G, by positivity, fun u hu ↦ ?_⟩
    change ‖vector h (I.drift.reward u)‖ ≤ (‖vectorLinear h‖ * G) * (1 + ‖u‖)
    calc
      _ ≤ ‖vectorLinear h‖ * ‖I.drift.reward u‖ := (vectorLinear h).le_opNorm _
      _ ≤ ‖vectorLinear h‖ * (G * (1 + ‖u‖)) :=
        mul_le_mul_of_nonneg_left (hg u hu) (norm_nonneg _)
      _ = _ := by ring
  · obtain ⟨G, hG, hg⟩ := A.regular.response_growth
    refine ⟨‖vectorLinear h‖ * G * (1 + ‖vectorLinear hinv‖), by positivity, fun z ↦ ?_⟩
    apply ((vectorLinear h).le_opNorm _).trans
    apply (mul_le_mul_of_nonneg_left (hg (vector hinv z)) (norm_nonneg _)).trans
    have hb := (vectorLinear hinv).le_opNorm z
    change ‖vector hinv z‖ ≤ ‖vectorLinear hinv‖ * ‖z‖ at hb
    calc
      ‖vectorLinear h‖ * (G * (1 + ‖vector hinv z‖)) ≤
          ‖vectorLinear h‖ * (G * ((1 + ‖vectorLinear hinv‖) * (1 + ‖z‖))) := by
        gcongr
        nlinarith [norm_nonneg (vectorLinear hinv), norm_nonneg z]
      _ = _ := by ring
  · obtain ⟨G, hG, hg⟩ := A.regular.gain_bound
    exact ⟨G, hG, fun z hz ↦ hg _ (fun t b ↦ mul_nonneg (hinv0 b) (hz t b))⟩

/-- The read argument is globally Lipschitz with the ambient linear bound. -/
theorem readArgument_lipschitz (h : Fin n → ℝ) :
    LipschitzWith ‖valueArgument (T := T) h‖₊ (readArgument (T := T) h) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact (valueArgument h).lipschitzWith.dist_le_mul x.val y.val

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- Diagonal vector scaling commutes with replacing one coordinate. -/
theorem vector_update (h : Fin n → ℝ) (v : Fin n → ℝ) (j : Fin n) (r : ℝ) :
    vector h (Function.update v j r) = Function.update (vector h v) j (h j * r) := by
  ext b
  by_cases hb : b = j <;> simp [vector, hb]

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- The bank diagonal commutes with replacing any content-independent
kind/horizon coordinate. -/
theorem values_update (h : Fin n → ℝ) (v : Fin n → T → ℝ) (b : Fin n) (t : T) (r : ℝ) :
    values h (Function.update v b (Function.update (v b) t r)) =
      Function.update (values h v) b (Function.update (values h v b) t (h b * r)) := by
  ext j s
  by_cases hj : j = b <;> by_cases hs : s = t <;> simp [values, hj, hs]

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- Every allowed read direction is preserved by positive kind units. -/
theorem read_monotone {f : NativeReadState n T → ℝ} (hf : ReadValueMonotone f)
    (h : Fin n → ℝ) (hh : ∀ b, 0 < h b) : ReadValueMonotone (f ∘ readArgument h) := by
  intro b t
  rcases hf b t with hm | hm
  · left
    intro x v r s hrs
    change f ⟨(x, values h (Function.update v b (Function.update (v b) t r))), x.coe_nonneg⟩ ≤
      f ⟨(x, values h (Function.update v b (Function.update (v b) t s))), x.coe_nonneg⟩
    rw [values_update, values_update]
    exact hm x (values h v) (mul_le_mul_of_nonneg_left hrs (hh b).le)
  · right
    intro x v r s hrs
    change f ⟨(x, values h (Function.update v b (Function.update (v b) t s))), x.coe_nonneg⟩ ≤
      f ⟨(x, values h (Function.update v b (Function.update (v b) t r))), x.coe_nonneg⟩
    rw [values_update, values_update]
    exact hm x (values h v) (mul_le_mul_of_nonneg_left hrs (hh b).le)

/-- Every primitive admission clause survives any positive diagonal on
value kinds. No noise entry or nonconstant gain is discarded. -/
theorem admitted {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (h : Fin n → ℝ) (hh : ∀ b, 0 < h b) : InstanceAdmission (rescale I h) := by
  let hinv : Fin n → ℝ := fun b ↦ (h b)⁻¹
  have hi : ∀ b, 0 < hinv b := fun b ↦ inv_pos.mpr (hh b)
  refine {
    value_dimension := A.value_dimension
    horizon_positive := A.horizon_positive
    horizon_distinct := A.horizon_distinct
    rate_positive := A.rate_positive
    rate_distinct := A.rate_distinct
    learning_positive := A.learning_positive
    binding_positive := A.binding_positive
    binding_lt_one := A.binding_lt_one
    awareness_nonnegative := A.awareness_nonnegative
    pause_positive := A.pause_positive
    primary_sensed := A.primary_sensed
    regular := regular A h hh
    drive_bounded_lipschitz := balls_precomp A.drive_bounded_lipschitz (driveArgument hinv)
      (fun _ hz ↦ hz)
    presence_differentiable := A.presence_differentiable
    presence_derivative_lipschitz := A.presence_derivative_lipschitz
    transform_bounded_lipschitz := A.transform_bounded_lipschitz
    response_bounded_lipschitz := balls_postcomp
      (balls_precomp A.response_bounded_lipschitz (vectorLinear hinv) (mapsTo_univ _ _))
      (vectorLinear h)
    attention_bounded_lipschitz := UnitTransport.read_balls_linear A.attention_bounded_lipschitz
      (readArgument hinv) (valueArgument hinv) (fun _ ↦ rfl)
    output_bounded_lipschitz := UnitTransport.read_balls_linear A.output_bounded_lipschitz
      (readArgument hinv) (valueArgument hinv) (fun _ ↦ rfl)
    transform_growth := A.transform_growth
    residue_growth := A.residue_growth
    presence_growth := A.presence_growth
    delivery_lipschitz := balls_postcomp A.delivery_lipschitz (vectorLinear h)
    delivery_growth := growth_postcomp A.delivery_growth (vectorLinear h)
    attention_lipschitz := A.attention_lipschitz.comp (readArgument_lipschitz hinv).locallyLipschitz
    output_lipschitz := A.output_lipschitz.comp (readArgument_lipschitz hinv).locallyLipschitz
    attention_growth := UnitTransport.read_growth_linear A.attention_growth
      (readArgument hinv) (valueArgument hinv) (fun _ ↦ rfl)
    output_growth := UnitTransport.read_growth_linear A.output_growth
      (readArgument hinv) (valueArgument hinv) (fun _ ↦ rfl)
    drive_nonnegative := fun u hu q hq v ↦ A.drive_nonnegative u hu q hq _
    drive_input_monotone := fun q hq v ↦ A.drive_input_monotone q hq _
    drive_attended := fun u hu v ↦ A.drive_attended u hu _
    drive_magnitude_monotone := ?_
    drive_magnitude_bounded := ?_
    drive_zero := fun v ↦ A.drive_zero _
    presence_nonnegative := A.presence_nonnegative
    presence_monotone := A.presence_monotone
    presence_zero := A.presence_zero
    gain_positive := fun z hz ↦ A.gain_positive _ (fun t b ↦ mul_nonneg (hi b).le (hz t b))
    gain_monotone := fun z hz w hw hzw ↦ A.gain_monotone
      (fun t b ↦ mul_nonneg (hi b).le (hz t b))
      (fun t b ↦ mul_nonneg (hi b).le (hw t b))
      (fun t b ↦ mul_le_mul_of_nonneg_left (hzw t b) (hi b).le)
    delivery_nonnegative := fun u hu b ↦ mul_nonneg (hh b).le (A.delivery_nonnegative u hu b)
    delivery_zero := by
      change vector h (I.delivery 0) = 0
      rw [A.delivery_zero]
      ext b
      simp [vector]
    response_zero := by
      have hz : vector hinv 0 = 0 := by ext b; simp [vector]
      change vector h (I.response (vector hinv 0)) = 0
      rw [hz, A.response_zero]
      ext b
      simp [vector]
    response_monotone := ?_
    attention_activity_monotone := fun v ↦ A.attention_activity_monotone (values hinv v)
    attention_value_monotone := read_monotone A.attention_value_monotone hinv hi
    output_activity_monotone := fun v ↦ A.output_activity_monotone (values hinv v)
    output_value_monotone := read_monotone A.output_value_monotone hinv hi
    amplitude_lipschitz := balls_postcomp
      (balls_precomp A.amplitude_lipschitz (noiseArgument h) (noiseArgument_domain h)) (noiseRows h)
    amplitude_growth := growth_postcomp
      (growth_precomp A.amplitude_growth (noiseArgument h) (noiseArgument_domain h)) (noiseRows h)
    activity_amplitude_bounded := ?_
    activity_noise_present := ?_
    relation_noise_present := ?_
    value_noise_present := ?_
    trace_noise_zero := ?_ }
  · intro u hu q hq v w hvw
    apply A.drive_magnitude_monotone u hu q hq
    intro b t
    change |hinv b * v b t| ≤ |hinv b * w b t|
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hvw b t) (abs_nonneg _)
  · intro u hu q hq v b t
    obtain ⟨K, hK⟩ := A.drive_magnitude_bounded u hu q hq (values hinv v) b t
    refine ⟨K, fun r ↦ ?_⟩
    change |I.drive u q (values hinv (Function.update v b (Function.update (v b) t r)))| ≤ K
    rw [values_update]
    exact hK _
  · intro b j
    rcases A.response_monotone b j with hm | hm
    · left
      intro v r s hrs
      change h b * I.response (vector hinv (Function.update v j r)) b ≤
        h b * I.response (vector hinv (Function.update v j s)) b
      rw [vector_update, vector_update]
      exact mul_le_mul_of_nonneg_left
        (hm (vector hinv v) (mul_le_mul_of_nonneg_left hrs (hi j).le)) (hh b).le
    · right
      intro v r s hrs
      change h b * I.response (vector hinv (Function.update v j s)) b ≤
        h b * I.response (vector hinv (Function.update v j r)) b
      rw [vector_update, vector_update]
      exact mul_le_mul_of_nonneg_left
        (hm (vector hinv v) (mul_le_mul_of_nonneg_left hrs (hi j).le)) (hh b).le
  · obtain ⟨K, hK⟩ := A.activity_amplitude_bounded
    exact ⟨K, fun z hz i ↦ by
      simpa only [rescale, factor, Sum.elim_inr, Sum.elim_inl, one_mul,
        noiseArgument_apply] using
        hK (noiseArgument h z) ((noiseArgument_domain h) hz) i⟩
  · intro z hz i
    simpa only [rescale, factor, Sum.elim_inr, Sum.elim_inl, one_mul,
        noiseArgument_apply] using
      A.activity_noise_present (noiseArgument h z) ((noiseArgument_domain h) hz) i
  · intro z hz i j
    simpa only [rescale, factor, Sum.elim_inr, Sum.elim_inl, one_mul,
        noiseArgument_apply] using
      A.relation_noise_present (noiseArgument h z) ((noiseArgument_domain h) hz) i j
  · intro z hz i t he
    apply A.value_noise_present (noiseArgument h z) ((noiseArgument_domain h) hz) i t
    funext b j
    have he' := congrFun (congrFun he b) j
    change h b * I.amplitude (state hinv z.1, z.2) (.inr (.inr (.inl (i,b,t)))) j = 0 at he'
    exact (mul_eq_zero.mp he').resolve_left (hh b).ne'
  · intro z i l j
    change 1 * I.amplitude (state hinv z.1, z.2) (.inr (.inr (.inr (i,l)))) j = 0
    rw [A.trace_noise_zero, mul_zero]

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- Activity is fixed by the value-kind diagonal. -/
@[simp] theorem activity_state (h : Fin n → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) :
    mindActivity (state h s) i = mindActivity s i := by simp [mindActivity, state, factor]

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- Every trace coordinate is fixed. -/
@[simp] theorem trace_state (h : Fin n → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) :
    mindTrace (state h s) i = mindTrace s i := by ext; simp [mindTrace, state, factor]

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- Every relation, including diagonal relations, is fixed. -/
@[simp] theorem relation_state (h : Fin n → ℝ) (s : MindState (Fin N) n T Λ) :
    mindRelation (state h s) = mindRelation s := by ext; simp [mindRelation, state, factor]

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- Each content's entire value bank has the declared kind units. -/
@[simp] theorem value_state (h : Fin n → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) :
    mindValue (state h s) i = values h (mindValue s i) := rfl

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- Reciprocal kind units cancel on the whole value bank. -/
theorem values_inv {h : Fin n → ℝ} (hh : ∀ b, h b ≠ 0) (v : Fin n → T → ℝ) :
    values (fun b ↦ (h b)⁻¹) (values h v) = v := by
  ext b t
  simp [values, hh]

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- Both interpolated drive branches cancel the changed value units. -/
theorem extended_drive (I : EquationInstance N n T Λ J) (h : Fin n → ℝ)
    (hh : ∀ b, h b ≠ 0) (u q : ℝ) (v : Fin n → T → ℝ) :
    extendedDrive (rescale I h).drive u q (values h v) = extendedDrive I.drive u q v := by
  simp only [extendedDrive, rescale, values_inv hh]

omit [Fintype T] [Fintype J] in
/-- The canonical presence rate is unchanged on all real solver states. -/
theorem presence_rate (I : EquationInstance N n T Λ J) (h : Fin n → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) :
    assembledPresenceRate (extendMindData (rescale I h).drift) (state h s) i =
      assembledPresenceRate (extendMindData I.drift) s i := by
  simp only [assembledPresenceRate, extendMindData, EquationInstance.drift,
    Function.comp_apply, rescale, trace_state, activity_state]

omit [Fintype T] [Fintype J] in
/-- Delivery and every content/horizon contribution give the same diagonal
on the full residual, including the horizon loss term. -/
theorem residual (I : EquationInstance N n T Λ J) (h : Fin n → ℝ)
    (u : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (t : T) (b : Fin n) :
    assembledResidual (extendMindData (rescale I h).drift) u (state h s) t b =
      h b * assembledResidual (extendMindData I.drift) u s t b := by
  simp only [assembledResidual, presence_rate]
  simp only [extendMindData, EquationInstance.drift, Function.comp_apply,
    trace_state, value_state, rescale, values, vector, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Fintype T] [Fintype J] in
/-- The target's complete transformed support vector is fixed by RP1.5. -/
theorem inputs (I : EquationInstance N n T Λ J) (h : Fin n → ℝ)
    (hh : ∀ b, h b ≠ 0) (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) :
    assembledInputs (extendMindData (rescale I h).drift) u q (state h s) =
      assembledInputs (extendMindData I.drift) u q s := by
  funext i
  simp only [assembledInputs, extendMindData, EquationInstance.drift,
    Function.comp_apply, trace_state, value_state, relation_state]
  change I.transform.ψ (rawInput (fun j ↦ extendedDrive (rescale I h).drive (u j) (q j)
      (values h (mindValue s j))) _ _ _ i) = _
  simp only [extended_drive I h hh]
  rw [show mindActivity (state h s) = mindActivity s from funext (activity_state h s)]
  rfl

omit [Fintype T] [Fintype J] in
/-- The actual gain is identical after pulling the changed residual bank
back to its original units; no constant-gain condition is imposed. -/
theorem gain_residual (I : EquationInstance N n T Λ J) (h : Fin n → ℝ)
    (hh : ∀ b, 0 < h b) (u : Fin N → ℝ) (s : MindState (Fin N) n T Λ) :
    (extendMindData (rescale I h).drift).gain
        (fun t b ↦ |assembledResidual (extendMindData (rescale I h).drift) u (state h s) t b|) =
      (extendMindData I.drift).gain
        (fun t b ↦ |assembledResidual (extendMindData I.drift) u s t b|) := by
  change I.gain _ = I.gain _
  congr 1
  ext t b
  simp only [positiveMatrix, positiveVector, residual, abs_mul, abs_of_pos (hh b)]
  rw [max_eq_left (mul_nonneg (hh b).le
    (abs_nonneg (assembledResidual (extendMindData I.drift) u s t b))),
    max_eq_left (abs_nonneg (assembledResidual (extendMindData I.drift) u s t b))]
  field_simp [(hh b).ne']

omit [Fintype T] [Fintype J] in
/-- I, both II writers, every III horizon and D4 commute with an arbitrary
positive value-kind diagonal on every real extended argument. -/
theorem drift (I : EquationInstance N n T Λ J) (h : Fin n → ℝ)
    (hh : ∀ b, 0 < h b) (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) :
    assembledDrift (extendMindData (rescale I h).drift) u q (state h s) =
      state h (assembledDrift (extendMindData I.drift) u q s) := by
  have hne : ∀ b, h b ≠ 0 := fun b ↦ (hh b).ne'
  have hδ (t : T) : vector (fun b ↦ (h b)⁻¹)
      (assembledResidual (extendMindData (rescale I h).drift) u (state h s) t) =
        assembledResidual (extendMindData I.drift) u s t := by
    ext b
    simp [vector, residual, hne]
  funext c
  rcases c with ⟨i,j⟩ | i | ⟨i,b,t⟩ | ⟨i,l⟩
  · simp only [assembledDrift, Sum.elim_inl, state, factor, one_mul]
    rw [gain_residual I h hh]
    simp only [extendMindData, EquationInstance.drift, Function.comp_apply,
      trace_state, activity_state, relation_state, value_state, extended_drive I h hne]
    rfl
  · simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, state, factor, one_mul]
    rw [inputs I h hne]
    simp only [extendMindData, EquationInstance.drift, rescale, activity_state]
  · simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, state, factor]
    change I.presence (positiveVector (mindTrace (state h s) i)) * I.η b *
      (h b * I.response (vector (fun b ↦ (h b)⁻¹)
        (assembledResidual (extendMindData (rescale I h).drift) u (state h s) t)) b) = _
    rw [hδ, trace_state]
    simp only [extendMindData, EquationInstance.drift, Function.comp_apply]
    ring
  · simp only [assembledDrift, Sum.elim_inr, state, factor, one_mul,
      extendMindData, EquationInstance.drift, rescale, activity_state, trace_state]

end ValueUnits
end
end MindFormal
