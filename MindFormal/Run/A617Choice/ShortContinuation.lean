import MindFormal.Run.SupportHistory
import MindFormal.Tools.A595Carried.ShortHit

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

variable {Ω J V Λ : Type*} [MeasurableSpace Ω] [Fintype J]
  [Fintype V] [Fintype Λ] {N n : ℕ}

/-- On its actual original noisy continuation, a strict entering state
margin persists through a deterministic positive window with arbitrarily
high probability. This uses path continuity, without a mean or a frozen
writer assertion. The window may depend on the requested error. -/
theorem native_short_continuation (E : StateExperiment Ω N n V Λ J)
    (X : MindState (Fin N) n V Λ)
    (h0 : ∀ ω, (E.supportHistory ω).state 0 = X)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ H : ℝ≥0, 0 < H ∧ H ≤ 1 ∧ ∃ good : Set Ω,
      MeasurableSet good ∧ 1 - ε ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ t : ℝ≥0, t ≤ H → ‖(E.supportHistory ω).state t - X‖ < r := by
  let := E.ground.probability
  let f := fun t : ℝ≥0 ↦ fun ω ↦ ‖(E.supportHistory ω).state t - X‖
  have ha : StronglyAdapted E.ground.filtration f := by
    intro t
    have hm := (physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).1 t
    have hc : Continuous (fun z : PhysicalState N n V Λ ↦ ‖z.val - X‖) := by fun_prop
    simpa only [Function.comp_def, f, PhysicalGlobalData.state,
      PhysicalGlobalData.realPath, ContinuousMap.coe_mk, Real.toNNReal_coe] using
      (hc.measurable.comp hm).stronglyMeasurable
  have hc (ω) : Continuous (fun t ↦ f t ω) := by
    exact (((E.supportHistory ω).state.continuous.comp
      NNReal.continuous_coe).sub continuous_const).norm
  have hi (ω) : f 0 ω < r := by
    simpa only [f, NNReal.coe_zero, h0 ω, sub_self, norm_zero] using hr
  have hp := A595Carried.short_hit_probability E.ground.μ f ha hc r hi
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hp).2 ε hε).exists
  let H : ℝ≥0 := 1 / (k + 1 : ℝ≥0)
  let bad := {ω | ∃ t : ℝ≥0, t ≤ H ∧ r ≤ f t ω}
  have hm : MeasurableSet bad := by
    have he : bad = {ω | levelHit f r ω ≤ (H : WithTop ℝ≥0)} := by
      ext ω
      exact (levelHit_le_iff (hc ω) r H).symm
    rw [he]
    exact measurableSet_le (isStoppingTime_levelHit ha hc r).measurable' measurable_const
  refine ⟨H, by dsimp [H]; positivity, ?_, badᶜ, hm.compl, ?_, ?_⟩
  · exact (div_le_one (by positivity)).2 (by norm_num)
  · rw [measureReal_compl hm, probReal_univ]
    change E.ground.μ.real bad < ε at hk
    linarith
  · intro ω hω t ht
    exact lt_of_not_ge (fun hn ↦ hω ⟨t, ht, hn⟩)

end
end MindFormal.A617Choice
