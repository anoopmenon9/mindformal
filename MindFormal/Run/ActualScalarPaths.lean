import MindFormal.Run.ScalarTargetComparison
import MindFormal.Run.ScalarHitMeasurability
import MindFormal.Run.FrozenMargin
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 02.20 / SE1, B5: compact restriction of one activity of the constructed actual run. -/
def actualScalarPath (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (H : ℝ≥0)
    (i : Fin N) (z : Ω) : C(HorizonTime (H : ℝ), ℝ) :=
  ⟨fun t ↦ mindActivity ((S.globalData z).state t) i, by
    exact (continuous_apply _ |>.comp (S.globalData z).state.continuous).comp
      continuous_subtype_val⟩

/-- 02.20 / SE1, B5: the exact same activity innovation as the constructed actual run,
including its common null-set extension. No new Brownian sample is used. -/
def actualScalarDriver (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (H : ℝ≥0)
    (i : Fin N) (z : Ω) : C(HorizonTime (H : ℝ), ℝ) :=
  pathCoordinate ((S.globalData z).toFinite H).driver (.inr (.inl i))

/-- 02.20 / SE1, B5: rate of the constructed activity, with its declared positive sign. -/
def actualScalarRate (S : PhysicalNoiseData Ω N n T Λ J 𝒩) : ℝ≥0 :=
  ⟨S.data.activity.ν,S.data.activity.ν_pos.le⟩

/-- 02.20 / SE1, B5: finite-horizon constant-target comparison, using exactly the
actual starting activity and the actual continuous innovation. -/
def actualScalarOU (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (H : ℝ≥0)
    (i : Fin N) (target : ℝ) (z : Ω) : C(HorizonTime (H : ℝ), ℝ) :=
  scalarOU H.coe_nonneg (actualScalarRate S) target (mindActivity (S.start z).val i)
    (actualScalarDriver S H i z)

/-- 02.20 / SE1, B5. The compact actual activity is exactly the
activity coordinate of its finite coupled response, including both horizon
endpoints. This is derived from global/finite uniqueness, not assumed. -/
theorem actualScalarPath_finite (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    (H : ℝ≥0) (i : Fin N) (z : Ω) :
    actualScalarPath S H i z = pathCoordinate
      (((S.globalData z).toFinite H).response ((S.globalData z).toFinite H).coupledHistory)
      (.inr (.inl i)) := by
  ext t
  change mindActivity ((S.globalData z).state t) i = _
  exact congrArg (fun s ↦ mindActivity s i)
    ((physicalGlobal_state_eq (S.globalData z) H t t.property).trans
      (Set.IccExtend_val H.coe_nonneg _ t))

/-- 02.20 / SE1, B5. Each compact actual activity family is Borel
measurable in continuous-path space. Primitive Brownian data alone suffice;
the already derived adaptation supplies measurable coordinate evaluations. -/
theorem actualScalarPath_measurable (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    (H : ℝ≥0) (i : Fin N) : Measurable (actualScalarPath S H i) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact frozen_coordinate_measurable S (.inr (.inl i)) t

/-- 02.20 / SE1, B5. The actual compact activity innovation is a
measurable path-valued map: the noise driver's evaluations are measurable,
and its one common null-set extension is measurable by the primitive F0
completion hypothesis. No endogenous state or path measurability is input. -/
theorem actualScalarDriver_measurable (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    (H : ℝ≥0) (i : Fin N) : Measurable (actualScalarDriver S H i) := by
  classical
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have hg : MeasurableSet {z | S.Good z} :=
    (S.filtration.le 0) _ (physicalBrownian_good_measurable S)
  have hl := (S.driver.adapted (.inr (.inl i)) ⟨t,t.property.1⟩).measurable.mono
      (S.filtration.le ⟨t,t.property.1⟩) le_rfl
  have he : (fun z ↦ actualScalarDriver S H i z t) =
      (fun z ↦ if S.Good z then S.driver.path ⟨t,t.property.1⟩ z
        (.inr (.inl i)) else 0) := by
    funext z
    dsimp [actualScalarDriver,pathCoordinate,PhysicalGlobalData.toFinite,
      PhysicalNoiseData.globalData]
    split_ifs <;> rfl
  rw [he]
  exact Measurable.ite hg hl measurable_const

/-- 02.20 / SE1, B5. The constant-target OU comparison driven by
the actual activity innovation is Borel measurable as a continuous path,
including random F0 starts and the common null-set extension. Its threshold
event and native first-hit time therefore have no measurability gap. -/
theorem actualScalarOU_measurable (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    (H : ℝ≥0) (i : Fin N) (target : ℝ) : Measurable (actualScalarOU S H i target) := by
  apply scalarOU_measurable H.coe_nonneg (actualScalarRate S) target
    (fun z ↦ mindActivity (S.start z).val i) (actualScalarDriver S H i)
  · exact (measurable_pi_apply (.inr (.inl i))).comp
      (S.start_measurable.mono (S.filtration.le 0) le_rfl)
  · exact actualScalarDriver_measurable S H i

/-- 02.20 / SE1, B5: compare the actual constructed activity through any time at
which its own full target has stayed between two constants. The target is
evaluated along its actual native histories; both OU processes use exactly
its innovation and initial value. All other hypotheses are primitive
run data. No future-event conditioning is performed. -/
theorem actualScalar_comparison (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    (H : ℝ≥0) (i : Fin N) (z : Ω) {lo hi : ℝ} (t : HorizonTime (H : ℝ))
    (hb : ∀ s : HorizonTime (H : ℝ), s ≤ t →
      let D := (S.globalData z).toFinite H
      lo ≤ D.scalarTarget D.coupledHistory i s ∧ D.scalarTarget D.coupledHistory i s ≤ hi) :
    actualScalarOU S H i lo z t ≤ actualScalarPath S H i z t ∧
      actualScalarPath S H i z t ≤ actualScalarOU S H i hi z t := by
  rw [actualScalarPath_finite]
  exact physical_scalar_comparison ((S.globalData z).toFinite H) i t hb

end
end MindFormal
