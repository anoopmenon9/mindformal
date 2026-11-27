import MindFormal.Run.OwnBox

set_option linter.style.header false
set_option linter.style.longLine false

/-! The pathwise form of J12's box closure: on one realization with the good
driver, an admitted stream and the allowance held through the horizon, the
actual run stays in the box. No probability is used. -/
namespace MindFormal.A705SupportPrograms
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

theorem box_pathwise {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} (B : OwnBox E H) {ω : Ω}
    (hω : E.own.data.toPhysicalNoiseData.Good ω) (hs : ω ∈ B.stream)
    (hP : ∀ s ≤ H, ∀ c, |(E.supportHistory ω).driver s c| ≤ B.allowance c) :
    ∀ s ∈ Icc (0 : ℝ) H,
      InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv ((E.supportHistory ω).state s) := by
  intro s hs'
  let G := E.supportHistory ω
  have hstart : G.state 0 = (E.start.state ω).val := physicalGlobal_state_zero G
  have hs0 := B.start_mem ω hs
  have hinput : ∀ t ∈ Icc (0 : ℝ) H, G.input t ∈ B.inputs :=
    fun t ht ↦ B.input_mem hω hs ht
  have hc := G.box_closure (H := H) (t1 := H) (Ureg := B.inputs)
    le_rfl B.trace_cap
    (by rw [hstart]; exact B.trace_start _ hs0) B.rate_cap B.KW_nonneg B.Kv_nonneg
    (fun r hr ↦ hinput r hr)
    (by rw [hstart]; exact B.relation_cap _ hs0)
    (by rw [hstart]; exact B.value_cap _ hs0)
    (fun r hr i ↦ (hP r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2) _).trans
      (B.allowance_x i))
    (fun r hr i j ↦ (hP r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2) _).trans
      (B.allowance_W i j))
    (fun r hr i b τ ↦ (hP r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2) _).trans
      (B.allowance_v i b τ))
    B.close_W B.close_v (by rw [hstart]; exact B.close_x _ hs0)
  rw [hstart] at hc
  exact (hc s hs').1

end
end MindFormal.A705SupportPrograms
