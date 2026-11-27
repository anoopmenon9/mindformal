import MindFormal.Example.AstraCarried.CommonPrefix
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory AstraCarried
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}

theorem native_fixed_solution_on (C : Calendar N) (hn : 1 ≤ n) (P : Parameters)
    {e : ℝ} (he : 0 < e) (G : EquationGround Ω (Sources N n))
    (hG : CompletedEquationGround G) (K H : ℝ≥0) (ω : Ω)
    (hg : (C.experiment hn P e he G hG K).own.data.toPhysicalNoiseData.Good ω) :
    let R := (C.experiment hn P e he G hG K).supportHistory ω
    let D := R.toFinite H
    PhysicalFixedSolution H.coe_nonneg D.data C.input (fun _ ↦ 0)
      D.start.val D.driver (D.response D.coupledHistory) := by
  let R := (C.experiment hn P e he G hG K).supportHistory ω
  let D := R.toFinite H
  apply fixed_solution_congr_on (physical_response_spec D D.coupledHistory)
  · intro t ht
    exact (physicalGlobal_input_eq R H t ht).symm.trans
      (received_calendar C hn P e he G hG K ω hg t ht.1)
  · intro t ht
    exact (funext (physicalGlobal_pulse_eq R H t ht)).symm.trans
      (native_focus_zero C hn P he G hG K ω hg t)

/-- Enlarging a native experiment's observation horizon preserves its
entire earlier physical state on the same original Brownian draw. This
permits a protected early winner to be read at a longer common deadline
while the full learning dynamics continue. -/
theorem native_horizon_state (C : Calendar N) (hn : 1 ≤ n) (P : Parameters)
    {e : ℝ} (he : 0 < e) (G : EquationGround Ω (Sources N n))
    (hG : CompletedEquationGround G) (H K : ℝ≥0) (hHK : H ≤ K) :
    ∀ᵐ ω ∂G.μ, ∀ t ∈ Icc 0 (H : ℝ),
      ((C.experiment hn P e he G hG H).supportHistory ω).state t =
      ((C.experiment hn P e he G hG K).supportHistory ω).state t := by
  let E := C.experiment hn P e he G hG H
  let F := C.experiment hn P e he G hG K
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
    physicalBrownian_good_ae F.own.data.toPhysicalNoiseData,
    E.ownPath_constant (constantNoise N n hn P e),
    F.ownPath_constant (constantNoise N n hn P e)] with ω hE hF hownE hownF
  let R := E.supportHistory ω
  let S := F.supportHistory ω
  have hw : (R.toFinite H).driver = (S.toFinite H).driver := by
    ext t j
    change R.driver ⟨t,t.2.1⟩ j = S.driver ⟨t,t.2.1⟩ j
    calc
      _ = E.ownPath ⟨t,t.2.1⟩ ω j := E.own_driver_eq hE _ _
      _ = loadedSum ((constantNoise N n hn P e).matrix j) G.brownian
          ⟨t,t.2.1⟩ ω := hownE _ t.2.2 j
      _ = F.ownPath ⟨t,t.2.1⟩ ω j := (hownF _ (t.2.2.trans hHK) j).symm
      _ = _ := (F.own_driver_eq hF _ _).symm
  exact global_prefix_state R S H ⟨H,H.coe_nonneg,le_rfl⟩
    C.input C.input C.bound C.measurable C.bounded C.nonnegative (fun _ _ ↦ rfl)
    ((calendar_data C hn P he G hG K ω).trans (calendar_data C hn P he G hG H ω).symm)
    ((calendar_start C hn P he G hG K ω).trans (calendar_start C hn P he G hG H ω).symm)
    hw (native_fixed_solution C hn P he G hG H ω hE)
    (native_fixed_solution_on C hn P he G hG K H ω hF)

end
end MindFormal.A699Shared
