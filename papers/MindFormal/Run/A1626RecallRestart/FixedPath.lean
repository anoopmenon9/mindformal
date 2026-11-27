/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1626RecallRestart.FixedReplay
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

set_option linter.style.header false

namespace MindFormal.A1626RecallRestart.Fixed
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory GroupsWorld A1553NativeStopping
  A1067NativeFlowKernel
open scoped NNReal Topology

variable {N n p q m : ℕ} {I : EquationInstance N n (Fin p) (Fin q) (Fin m)}
  (hI : HSInstanceAdmission I) (anchor : Fin N) (u : Receipt N) (H : ℝ≥0)

private def phaseAt (k : ℕ) : FixedPhase I hI u H (k : ℝ≥0) := Classical.choice exists_fixedPhase

/-- Replay the prescribed vector at the original, unbounded physical coordinates. -/
def fixedPath (r : ℝ≥0) (enter : Option (Fin N)) (x : St N n p q) (w : WienerBank m) :
    PhasePath H N n p q :=
  limUnder atTop fun k : ℕ ↦ radiusPath anchor (phaseAt hI u H k) hI.pause_positive r enter x w

theorem measurable_fixedPath {X : Type*} [MeasurableSpace X]
    {r : X → ℝ≥0} {enter : X → Option (Fin N)} {x : X → St N n p q} {w : X → WienerBank m}
    (hr : Measurable r) (he : Measurable enter) (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun ξ ↦ fixedPath hI anchor u H (r ξ) (enter ξ) (x ξ) (w ξ)) :=
  (StronglyMeasurable.limUnder (l := atTop) fun k : ℕ ↦
    (measurable_radiusPath anchor (phaseAt hI u H k) hI.pause_positive hr he hx hw
    ).stronglyMeasurable).measurable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous]
  {B : Fin m → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ F B}
  (E : NExp hB N n p q) (hmem : E.observed.member () = I)
  (floor : A674GeneralNoise.FloorOnly E)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
  (hin : ∀ t ω, E.observed.input t ω () = u.val)

include hmem floor hnull hin in
theorem fixedPath_original (enter : Ω → Option (Fin N)) (he : Measurable[F 0] enter)
    (hpulse : ∀ ω i, E.observed.pulseRemaining () ω i =
      if enter ω = some i then E.observed.release () ω true else 0) :
    (fun ω ↦ fixedPath hI anchor u H (E.observed.release () ω true) (enter ω)
      (E.observed.path () 0 ω) (originalDrivers μ B ω)) =ᵐ[μ]
      pathOn H (E.observed.path ()) (E.observed.continuous ()) := by
  have ha (j : ℕ) := radiusPath_original anchor (phaseAt hI u H j) hI.pause_positive
    E hmem floor hnull hin enter he hpulse
  filter_upwards [ae_all_iff.mpr ha] with ω hω
  let P := pathOn H (E.observed.path ()) (E.observed.continuous ()) ω
  obtain ⟨k, hk⟩ := exists_nat_gt ‖P‖
  apply Filter.Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with j hj
  symm
  apply hω j
  intro t ht
  have he : P (phaseTime H t) = E.observed.path () t ω := by
    change E.observed.path () ((phaseTime H t : HorizonTime (H : ℝ)) : ℝ).toNNReal ω = _
    rw [phaseTime_toNNReal ht]
  rw [← he]
  exact ((P.norm_coe_le_norm _).trans_lt hk).trans_le (by exact_mod_cast hj)

end
end MindFormal.A1626RecallRestart.Fixed
