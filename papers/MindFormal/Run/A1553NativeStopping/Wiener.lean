/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A914PrimitiveLaw.PrimitiveLaw
import MindFormal.Tools.A1052FamilyWitness.PreparedGround
import MindFormal.Tools.A961NativeCoding.BrownianLaw
import MindFormal.Tools.ContinuousSourceRestart

set_option linter.style.header false

/-! The canonical ground for replay has just the finite continuous original-source bank.
An empty entering coordinate lets us reuse the usual augmentation and transport lemmas. -/

namespace MindFormal.A1553NativeStopping
noncomputable section
open Set MeasureTheory ProbabilityTheory A914PrimitiveLaw A961NativeCoding
open scoped NNReal

abbrev WienerBank (m : ℕ) := Fin m → C(ℝ≥0, ℝ)

/-- Law of the independent original drivers, before completion. -/
def wienerBankLaw (m : ℕ) : Measure (WienerBank m) := Measure.pi fun _ ↦ wienerPath

instance (m : ℕ) : IsProbabilityMeasure (wienerBankLaw m) := by
  unfold wienerBankLaw
  infer_instance

abbrev DriverSample (m : ℕ) :=
  Primitives Empty (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ Unit) (fun _ ↦ Unit) Unit (Fin m)

/-- An empty entering coordinate and the complete original path values. -/
def driverSample {m : ℕ} (w : WienerBank m) : DriverSample m :=
  ((((fun a : Empty ↦ a.elim), ((fun a : Empty ↦ a.elim), (fun a : Empty ↦ a.elim))), ()), w)

theorem measurable_driverSample {m : ℕ} : Measurable (driverSample (m := m)) :=
  measurable_const.prodMk measurable_id

def driverLaw (m : ℕ) : Measure (DriverSample m) :=
  (wienerBankLaw m).map driverSample

instance (m : ℕ) : IsProbabilityMeasure (driverLaw m) :=
  ⟨by
    rw [driverLaw, Measure.map_apply measurable_driverSample MeasurableSet.univ]
    simp⟩

section Actual
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {m : ℕ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ F B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)

/-- Put the existing Brownian samples into continuous path space. -/
def originalDrivers (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Fin m → ℝ≥0 → Ω → ℝ)
    (ω : Ω) : WienerBank m :=
  fun j ↦ A961NativeCoding.processPath (sourceVersion μ B j) (sourceVersion_continuous j) ω

include hB hnull in
theorem originalDrivers_adapted (j : Fin m) (t : ℝ≥0) :
    Measurable[F t] (fun ω ↦ originalDrivers μ B ω j t) :=
  ((sourceVersion_brownian hB hnull).adapted j t).measurable

include hB hnull in
theorem originalDrivers_measurable : Measurable (originalDrivers μ B) :=
  Measurable.of_eval fun j ↦ A961NativeCoding.measurable_processPath
    (sourceVersion_continuous j) ((sourceVersion_brownian hB hnull).measurable j)

include hB hnull in
theorem originalDrivers_law :
    μ.map (originalDrivers μ B) = wienerBankLaw m :=
  law_of_brownian_family (fun j ↦ sourceVersion_continuous j)
    (sourceVersion_brownian hB hnull).measurable (sourceVersion_brownian hB hnull).brownian
    (sourceVersion_brownian hB hnull).joint_independent

include hB in
omit hnull in
theorem originalDrivers_eq :
    (fun ω j t ↦ originalDrivers μ B ω j t) =ᵐ[μ]
      fun ω j t ↦ BrownianFiltration.continuousSources B ω j t := by
  filter_upwards [sourceVersion_ae hB, hB.continuousSources_eq] with ω hs hc
  funext j t
  exact (hs j t).trans (hc j t).symm

variable [F.IsRightContinuous]

/-- The replay embedding of the actual sources, including completion of the target law. -/
def toDriver (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Fin m → ℝ≥0 → Ω → ℝ) :
    Ω → Canon (driverLaw m) :=
  toCanon _ (driverSample ∘ originalDrivers μ B)

include hB hnull

omit [F.IsRightContinuous] in
private theorem driverMap :
    μ.map (driverSample ∘ originalDrivers μ B) = driverLaw m := by
  rw [← Measure.map_map measurable_driverSample (originalDrivers_measurable hB hnull),
    originalDrivers_law hB hnull, driverLaw]

omit [F.IsRightContinuous] in
theorem measurePreserving_toDriver : MeasurePreserving (toDriver μ B) μ (driverLaw m).completion :=
  measurePreserving_toCanon _ hnull
    (measurable_driverSample.comp (originalDrivers_measurable hB hnull)) (driverMap hB hnull)

theorem comap_driver_le (t : ℝ≥0) :
    MeasurableSpace.comap (toDriver μ B) (canonFiltration (driverLaw m) t) ≤ F t :=
  comap_canon_le _ hnull (measurable_driverSample.comp (originalDrivers_measurable hB hnull))
    (driverMap hB hnull) measurable_const (originalDrivers_adapted hB hnull) t

theorem driver_brownian_of_actual :
    BrownianFiltration (driverLaw m).completion (canonFiltration (driverLaw m))
      (canonSource (driverLaw m)) :=
  canon_brownian _ hnull (measurable_driverSample.comp (originalDrivers_measurable hB hnull))
    (driverMap hB hnull) measurable_const (originalDrivers_adapted hB hnull)
    (sourceVersion_ae hB) hB

end Actual

open A1052FamilyWitness.Prepared

/-- The one reusable usual ground for the finite bank. -/
theorem driver_brownian (m : ℕ) :
    BrownianFiltration (driverLaw m).completion (canonFiltration (driverLaw m))
      (canonSource (driverLaw m)) := by
  let prep : Measure Unit := Measure.dirac ()
  have : IsProbabilityMeasure prep := Measure.dirac.isProbabilityMeasure
  let hB := groundBrownian (I := Fin m) prep
  exact driver_brownian_of_actual (aug_brownian hB) aug_null

end
end MindFormal.A1553NativeStopping
