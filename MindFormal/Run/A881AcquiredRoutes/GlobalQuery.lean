import MindFormal.Run.A881AcquiredRoutes.QueryCaps
import MindFormal.Run.PhysicalGlobalEquations
set_option linter.style.header false

/-! The R5 path contract on the constructed physical global run. This
adapter reuses the existing solver, records, regulator and original driver. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set MeasureTheory CountableContinuationRepair
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem global_query_integrable (G : PhysicalGlobalData N n T Λ)
    (j : CoordinateIndex (Fin N) n T Λ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable
      (fun s => assembledDrift G.data (G.input s) (G.pulse s) (G.state s) j) volume a b := by
  let H : ℝ≥0 := ⟨b, ha.trans hab⟩
  let D := G.toFinite H
  let L : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hi := (physical_response_spec D D.coupledHistory).2.2.choose
  have hic : IntervalIntegrable (fun s => L (assembledDrift D.data
      (D.world.input (D.coupledHistory false).val s)
      (historyPulse (D.pause true) (D.coupledHistory true).val s)
      ((D.response D.coupledHistory).IccExtend H.coe_nonneg s))) volume 0 b :=
    ⟨L.integrable_comp hi.1, L.integrable_comp hi.2⟩
  have he := hic.congr_uIoo (g := fun s =>
      assembledDrift G.data (G.input s) (G.pulse s) (G.state s) j) (by
    intro s hs
    rw [uIoo_of_le (ha.trans hab)] at hs
    have hm : s ∈ Icc 0 (H : ℝ) := ⟨hs.1.le, hs.2.le⟩
    dsimp only
    rw [physicalGlobal_input_eq G H s hm, physicalGlobal_state_eq G H s hm,
      show G.pulse s = historyPulse (D.pause true) (D.coupledHistory true).val s from
        funext (physicalGlobal_pulse_eq G H s hm)]
    rfl)
  exact he.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]
    exact Icc_subset_Icc ha le_rfl)

/-- The full native query equations are an output of primitive physical
global data. No held writer, changed noise or successful query is supplied. -/
def globalQueryPath (G : PhysicalGlobalData N n T Λ) : SharpPath N n T Λ where
  data := G.data
  state := G.state
  input := G.input
  pulse := G.pulse
  driver := G.driver
  realPush := G.realPush
  physical t := (G.realPath t).property
  rate_nonneg := G.rate_nonneg
  input_nonneg t := G.nonnegative _
    ((G.toFinite t.toNNReal).coupledHistory false).property _ (le_max_right _ _)
  pulse_mem t i := by
    unfold PhysicalGlobalData.pulse nativeFocusPulse
    split_ifs <;> simp
  driver_zero := G.driver_zero
  driver_trace := G.driver_trace
  drift_integrable := global_query_integrable G
  increment j hj a b ha hab := by
    have he1 := physicalGlobal_coordinate_equation G b (ha.trans hab) j
    have he0 := physicalGlobal_coordinate_equation G a ha j
    have hs := intervalIntegral.integral_add_adjacent_intervals
      (global_query_integrable G j le_rfl ha) (global_query_integrable G j ha hab)
    rcases j with ij | (i | (iba | il))
    · dsimp only at he1 he0 hs ⊢
      linarith
    · simp [mindFloor] at hj
    · dsimp only at he1 he0 hs ⊢
      linarith
    · dsimp only at he1 he0 hs ⊢
      linarith
  activity_increment_raw i a b ha hab := by
    have he1 := physicalGlobal_coordinate_equation G b (ha.trans hab) (.inr (.inl i))
    have he0 := physicalGlobal_coordinate_equation G a ha (.inr (.inl i))
    have hs := intervalIntegral.integral_add_adjacent_intervals
      (global_query_integrable G (.inr (.inl i)) le_rfl ha)
      (global_query_integrable G (.inr (.inl i)) ha hab)
    dsimp only [mindActivity]
    simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, mindActivity] at he1 he0 hs
    linarith
  reflection_field := physicalGlobal_reflection_field G

end
end MindFormal.A881AcquiredRoutes
