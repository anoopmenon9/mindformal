import MindFormal.Example.AstraCarried.Experiment
import MindFormal.Run.AstraCarried.Pricing

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory AccessibleOutcome CoholdingCertificate
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}

def scalarLoading (N n : ℕ) {e : ℝ} (he : 0 < e) :
    (Sources N n → ℝ) ≃L[ℝ] (Sources N n → ℝ) :=
  ContinuousLinearEquiv.piCongrRight fun _ ↦
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 e he.ne')

theorem scalarLoading_apply (N n : ℕ) {e : ℝ} (he : 0 < e)
    (v : Sources N n → ℝ) (j : Sources N n) : scalarLoading N n he v j = e * v j := by
  simp only [scalarLoading, ContinuousLinearEquiv.piCongrRight_apply,
    ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0]
  exact mul_comm _ _

theorem loading_eq (hn : 1 ≤ n) (P : Parameters) {e : ℝ} (he : 0 < e)
    (v : Sources N n → ℝ) (c : CoordinateIndex (Fin N) n Unit Unit) :
    (∑ j, (constantNoise N n hn P e).matrix c j * v j) =
      fullLoading (Λ := Unit) (scalarLoading N n he) v c := by
  rcases c with ij | (i | (iba | il)) <;>
    simp [constantNoise, loading, fullLoading, noisyInclusion,
      scalarLoading_apply, apply_ite, ite_mul]

def Calendar.setting (C : Calendar N) (hn : 1 ≤ n) (P : Parameters)
    (e : ℝ) (he : 0 < e) (G : EquationGround Ω (Sources N n))
    (hG : CompletedEquationGround G) (H : ℝ≥0) : ConstantSetting H Ω N n Unit Unit where
  mind := mind N n hn P e
  admission := admission N n hn P he
  noise := constantNoise N n hn P e
  ground := G
  complete := hG
  world := C.world hn P e G
  start := plain N n
  input := C.input
  measurable_input := C.measurable
  inputBound := C.bound
  bound_nonneg := C.bound.coe_nonneg
  bounded_input := fun t _ ↦ C.bounded t
  nonnegative_input := fun t _ i ↦ C.nonnegative t i
  empty_input := Filter.Eventually.of_forall fun _ _ _ ↦ rfl
  loading := scalarLoading N n he
  loading_eq := loading_eq hn P he

/-- The pricing adapter and the carried own-noise experiment are the
same finite physical run, including both native record streams. Thus a CT1
price cannot accidentally be attached to a different driver or experiment. -/
theorem setting_same_run (C : Calendar N) (hn : 1 ≤ n) (P : Parameters)
    (e : ℝ) (he : 0 < e) (G : EquationGround Ω (Sources N n))
    (hG : CompletedEquationGround G) (H : ℝ≥0) :
    ∀ᵐ ω ∂G.μ,
      ((C.experiment hn P e he G hG H).supportHistory ω).toFinite H =
        ((C.setting hn P e he G hG H).actual ω).toFinite H := by
  let E := C.experiment hn P e he G hG H
  let K := C.setting hn P e he G hG H
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
    E.ownPath_constant (constantNoise N n hn P e),
    ae_admitted_fields K.mind K.admission K.noise K.ground K.complete K.world
      K.start K.loading K.loading_eq] with ω hgood hown hactual
  refine coupling_ext (D := (E.supportHistory ω).toFinite H)
    (E := (K.actual ω).toFinite H) rfl rfl ?_ ?_ rfl rfl rfl
  · ext t c
    change (E.supportHistory ω).driver ⟨t, t.property.1⟩ c =
      (K.actual ω).driver ⟨t, t.property.1⟩ c
    calc
      _ = E.ownPath ⟨t, t.property.1⟩ ω c := E.own_driver_eq hgood _ _
      _ = loadedSum ((constantNoise N n hn P e).matrix c) G.brownian
          ⟨t, t.property.1⟩ ω := hown _ t.property.2 c
      _ = fullLoading (Λ := Unit) K.loading
          (fun j ↦ G.brownian j ⟨t, t.property.1⟩ ω) c := K.loading_eq _ c
      _ = _ := congrFun (hactual.1 ⟨t, t.property.1⟩).symm c
  · change (E.supportHistory ω).read = (K.actual ω).read
    funext t h
    calc
      _ = C.input t := by
        simp only [StateExperiment.supportHistory, PhysicalNoiseData.globalData,
          hgood, ite_true]
        rfl
      _ = _ := (hactual.2 t h).symm

/-- A preparation prefix is identified with the same experiment whose
horizon also includes its later probes. Its own driver is not restarted. -/
theorem setting_prefix_same_run (C : Calendar N) (hn : 1 ≤ n) (P : Parameters)
    (e : ℝ) (he : 0 < e) (G : EquationGround Ω (Sources N n))
    (hG : CompletedEquationGround G) (H K₀ : ℝ≥0) (hHK : H ≤ K₀) :
    ∀ᵐ ω ∂G.μ,
      ((C.experiment hn P e he G hG K₀).supportHistory ω).toFinite H =
        ((C.setting hn P e he G hG H).actual ω).toFinite H := by
  let E := C.experiment hn P e he G hG K₀
  let K := C.setting hn P e he G hG H
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
    E.ownPath_constant (constantNoise N n hn P e),
    ae_admitted_fields K.mind K.admission K.noise K.ground K.complete K.world
      K.start K.loading K.loading_eq] with ω hgood hown hactual
  refine coupling_ext (D := (E.supportHistory ω).toFinite H)
    (E := (K.actual ω).toFinite H) rfl rfl ?_ ?_ rfl rfl rfl
  · ext t c
    change (E.supportHistory ω).driver ⟨t, t.property.1⟩ c =
      (K.actual ω).driver ⟨t, t.property.1⟩ c
    calc
      _ = E.ownPath ⟨t, t.property.1⟩ ω c := E.own_driver_eq hgood _ _
      _ = loadedSum ((constantNoise N n hn P e).matrix c) G.brownian
          ⟨t, t.property.1⟩ ω := hown _ (t.property.2.trans (by exact_mod_cast hHK)) c
      _ = fullLoading (Λ := Unit) K.loading
          (fun j ↦ G.brownian j ⟨t, t.property.1⟩ ω) c := K.loading_eq _ c
      _ = _ := congrFun (hactual.1 ⟨t, t.property.1⟩).symm c
  · change (E.supportHistory ω).read = (K.actual ω).read
    funext t h
    calc
      _ = C.input t := by
        simp only [StateExperiment.supportHistory, PhysicalNoiseData.globalData,
          hgood, ite_true]
        rfl
      _ = _ := (hactual.2 t h).symm

end
end MindFormal.AstraCarried
