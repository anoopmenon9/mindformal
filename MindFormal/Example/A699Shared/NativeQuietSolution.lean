import MindFormal.Example.A699Shared.QuietSolution
import MindFormal.Tools.A699Shared.HeldRaceGeometry
import MindFormal.Run.AstraCarried.Reads
import MindFormal.Run.AccessibleOutcome.PrimitiveData
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory AstraCarried AccessibleOutcome
open DeterministicBrownianShift.Joint
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- The original full native innovation on the finite window, with all
relation and value rows retained and no replacement noise. -/
theorem native_quiet_driver (C : Calendar N) (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G) (H : ℝ≥0) :
    ∀ᵐ ω ∂G.μ,
      (((C.experiment (by omega) P e he G hG H).supportHistory ω).toFinite H).driver =
        quietDriver e H (sourcePaths (groundFiltration G) H ω) := by
  let E := C.experiment (by omega) P e he G hG H
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
    own_innovations (by omega) P e he G hG (C.world (by omega) P e G) H,
    ae_all_iff.mpr (fun j ↦ (G.isBrownian j).mk_ae_forall_eq),
    ae_all_iff.mpr (fun j ↦ (G.isBrownian j).eval_zero_ae_eq_zero)]
      with ω hg hn hmk hz
  let R := E.supportHistory ω
  let D := R.toFinite H
  change D.driver = quietDriver e H (sourcePaths (groundFiltration G) H ω)
  ext t c
  change R.driver ⟨t,t.property.1⟩ c = _
  rw [E.own_driver_eq hg]
  change (AstraCarried.experiment (by omega) P e he G hG
    (C.world (by omega) P e G) H).ownPath ⟨t,t.property.1⟩ ω c = _
  rw [hn ⟨t,t.property.1⟩ t.property.2 c]
  rcases c with ij | (i | (iba | il))
  all_goals first
    | rfl
    | change e * _ = e * (_ - _)
      dsimp [quietDriver,AccessibleOutcome.noisyInclusion,loadedCompactPath,
        sourcePaths,BrownianTube.horizonPath,continuousSource]
      rw [hmk,hmk,hz,sub_zero]

/-- The complete native path from plain zero is the measurable full
positive-gain response to its own original finite Brownian family.
This identification retains native clocks and derives quiet focus from
its primitive qualification rule; no read or law is installed. -/
theorem native_quiet_solution (C : Calendar N) (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G) (H : ℝ≥0) :
    ∀ᵐ ω ∂G.μ,
      stateWindow (C.experiment (by omega) P e he G hG H) 0 H ω =
        quietSolution C P e H (sourcePaths (groundFiltration G) H ω) := by
  let E := C.experiment (by omega) P e he G hG H
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
    native_quiet_driver C P he G hG H] with ω hg hw
  let R := E.supportHistory ω
  let D := R.toFinite H
  have hd : D.data = coefficients N P 1 := by
    simp only [D,R,E,PhysicalNoiseData.globalData,hg,ite_true]
    rfl
  have hs : D.start.val = 0 := rfl
  have hx := native_fixed_solution C (by omega) P he G hG H ω hg
  change PhysicalFixedSolution H.coe_nonneg D.data C.input (fun _ ↦ 0)
    D.start.val D.driver (D.response D.coupledHistory) at hx
  rw [hd,hs,hw] at hx
  have heq := quietSolution_unique C P e H _ _ hx
  apply Eq.trans _ heq
  ext t c
  change R.state (0 + t) c = D.response D.coupledHistory t c
  rw [zero_add,physicalGlobal_state_eq R H t t.property]
  exact congrFun (Set.IccExtend_val H.coe_nonneg (D.response D.coupledHistory) t) c

end
end MindFormal.A699Shared
