import MindFormal.Run.ConstantAdapter
import MindFormal.Equations.DriftGrowthObstruction
import MindFormal.Equations.CanonicalPresence
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- 02.12, C1 helper: a globally Lipschitz primitive is Lipschitz on
every bounded part of any stated physical domain. No growth conclusion about
assembled products is drawn from this primitive statement. -/
theorem admitted_lipschitz_on_balls {E F : Type*} [NormedAddCommGroup E]
    [PseudoMetricSpace F] {f : E → F} {K : ℝ≥0} (h : LipschitzWith K f)
    (S : Set E) : LipschitzOnBalls f S := by
  intro R hR
  exact ⟨K,h.lipschitzOnWith⟩

/-- 02.12, C1 helper: global primitive Lipschitz continuity proves its
linear growth on any physical domain, with an explicit norm-at-zero constant.
Both argument and result are arbitrary normed additive commutative groups. -/
theorem admitted_primitive_growth {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : E → F} {K : ℝ≥0} (h : LipschitzWith K f)
    (S : Set E) : PrimitiveGrowth f S := by
  exact ⟨‖f 0‖+K,add_nonneg (norm_nonneg _) K.coe_nonneg,
    fun z _ ↦ primitive_linear_growth h z⟩

/-- 02.12, base witness: one independent source each for its relation,
activity and value, all with size e; the trace has no stochastic loading. -/
def baseMatrix (e : ℝ) : CoordinateIndex (Fin 1) 1 Unit Unit → Fin 3 → ℝ :=
  Sum.elim (fun _ j ↦ if j = 0 then e else 0)
    (Sum.elim (fun _ j ↦ if j = 1 then e else 0)
      (Sum.elim (fun _ j ↦ if j = 2 then e else 0) (fun _ _ ↦ 0)))

/-- 02.12, base witness only: all four index bands are nonempty; unit
horizon, trace/value/activity rates and pool floor; g=1/4, beta=1/2;
positive-part transform, drive u+q, R=c=kappa=0, response identity, gain one.
Constant zero scores and thresholds one choose no native events. Sensed,
primary and output sets are all contents. Every required noise has size e.
Zero presence/delivery are allowed nondecreasing primitives, not omitted fields. -/
def baseInstance (e : ℝ) : EquationInstance 1 1 Unit Unit (Fin 3) where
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
  amplitude := fun _ ↦ baseMatrix e

/-- 02.12, base witness primitive regularity, proved for every real
loading e. Presence/delivery/residue/gain are constant; the drive is a projection
plus a binary constant; response and transform are globally Lipschitz. -/
theorem base_regular (e : ℝ) : PresenceIndependentRegularity (baseInstance e).drift := by
  refine ⟨oneContent_primitives_lipschitz.1.locallyLipschitz,?_,?_,?_,?_,
    LipschitzWith.id.locallyLipschitz,?_,by norm_num [baseInstance,EquationInstance.drift],
    by norm_num [baseInstance,EquationInstance.drift],?_,?_,?_,?_⟩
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
      simp only [baseInstance,EquationInstance.drift,one_mul,add_zero]
    · rw [abs_of_nonneg hu]; linarith [norm_nonneg v]
    · rw [abs_of_nonneg (by linarith)]; linarith [norm_nonneg v]
  · exact ⟨0,le_rfl,fun _ _ ↦ by simp [baseInstance,EquationInstance.drift]⟩
  · exact ⟨1,by norm_num,fun z ↦ by simp [baseInstance,EquationInstance.drift]⟩
  · exact ⟨1,by norm_num,fun _ _ ↦ by norm_num [baseInstance,EquationInstance.drift]⟩

/-- 02.12, base witness full admission: the ONLY hypothesis is e>0.
Every index/rate/range/order/zero, C1 growth/regularity, C2 row/vector presence,
and C3 typed argument condition is checked for the explicit baseInstance.
No admission certificate, reference, control or solved stochastic equation is
assumed. The numerical e used by the final witness is proved positive later. -/
theorem base_admission (e : ℝ) (he : 0 < e) : InstanceAdmission (baseInstance e) := by
  refine {
    value_dimension := by norm_num
    horizon_positive := fun _ ↦ by norm_num [baseInstance]
    horizon_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    rate_positive := fun _ ↦ by norm_num [baseInstance]
    rate_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    learning_positive := fun _ ↦ by norm_num [baseInstance]
    binding_positive := by norm_num [baseInstance]
    binding_lt_one := by norm_num [baseInstance]
    awareness_nonnegative := by norm_num [baseInstance]
    pause_positive := fun _ ↦ by norm_num [baseInstance]
    primary_sensed := fun _ h ↦ h
    regular := base_regular e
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
    attention_growth := ⟨0,le_rfl,fun _ ↦ by simp [baseInstance]⟩
    output_growth := ⟨0,le_rfl,fun _ ↦ by simp [baseInstance]⟩
    drive_nonnegative := ?_
    drive_input_monotone := fun _ _ _ _ _ _ _ h ↦ add_le_add h le_rfl
    drive_attended := fun _ _ _ ↦ by dsimp [baseInstance]; linarith
    drive_magnitude_monotone := fun _ _ _ _ _ _ _ ↦ le_rfl
    drive_magnitude_bounded := fun u _ q _ _ _ _ ↦ ⟨|u+q|,fun _ ↦ le_rfl⟩
    drive_zero := fun _ ↦ by norm_num [baseInstance]
    presence_nonnegative := fun _ _ ↦ le_rfl
    presence_monotone := fun _ _ _ _ _ ↦ le_rfl
    presence_zero := rfl
    gain_positive := fun _ _ ↦ by norm_num [baseInstance]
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
    rcases hq' with rfl | rfl <;> dsimp [baseInstance] <;> linarith
  · intro b j
    have hbj : b = j := Subsingleton.elim _ _
    subst b
    exact Or.inl (fun v a b hab ↦ by simpa [baseInstance] using hab)
  · refine ⟨e,fun z _ i ↦ ?_⟩
    apply (pi_norm_le_iff_of_nonneg he.le).mpr
    intro j
    by_cases hj : j = 1 <;> simp [baseInstance,baseMatrix,hj,abs_of_pos he,he.le]
  · intro z hz i h
    have hh := congrFun h 1
    exact he.ne' (by simpa [baseInstance,baseMatrix] using hh)
  · intro z hz i j h
    have hh := congrFun h 0
    exact he.ne' (by simpa [baseInstance,baseMatrix] using hh)
  · intro z hz i t h
    have hh := congrFun (congrFun h 0) 2
    exact he.ne' (by simpa [baseInstance,baseMatrix] using hh)

/-- 02.12, base witness: the constant-amplitude restriction is proved
from the instance's actual amplitude function, for any real size e. -/
def baseConstantNoise (e : ℝ) : ConstantInstanceNoise (baseInstance e) :=
  ⟨baseMatrix e,fun _ ↦ rfl⟩

end
end MindFormal
