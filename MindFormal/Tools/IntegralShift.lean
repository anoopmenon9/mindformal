import MindFormal.Tools.SkorokhodShift
import MindFormal.Tools.PathwiseContinuation
set_option linter.style.header false

/-! Nonzero-time restart of the actual reflected integral equation, retaining its forcing and
all signed coordinates. The driver is additive and continuous; a state-dependent stochastic
application must additionally identify its shifted stochastic integral. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory

/-- An integrable forcing can be translated to the continuation horizon. -/
theorem forcing_shift_integrable {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (s : HorizonTime H) (f : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) :
    IntervalIntegrable (fun t ↦ f (s + t)) volume 0 (H - s) := by
  have hi : IntervalIntegrable f volume s H := hf.mono_set (by
    rw [uIcc_of_le s.2.2, uIcc_of_le hH]
    exact Icc_subset_Icc s.2.1 le_rfl)
  simpa using hi.comp_add_left s

/-- The continuation driver starts at zero and retains every later increment. -/
def shiftDriver {H : ℝ} {I : Type*} (s : HorizonTime H)
    (w : C(HorizonTime H, I → ℝ)) : C(HorizonTime (H - s), I → ℝ) :=
  shiftPath s w - ContinuousMap.const _ (w s)

/-- Exact time-translation of the ordinary integral. -/
theorem horizonPrimitive_shift {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (s : HorizonTime H) (f : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) :
    horizonPrimitive (sub_nonneg.mpr s.2.2) (fun t ↦ f (s + t))
      (forcing_shift_integrable hH s f hf) =
      shiftPath s (horizonPrimitive hH f hf) -
        ContinuousMap.const _ (horizonPrimitive hH f hf s) := by
  apply ContinuousMap.ext
  intro t
  change (∫ u in (0 : ℝ)..(t : ℝ), f (s + u)) =
    (∫ u in (0 : ℝ)..((s : ℝ) + t), f u) - ∫ u in (0 : ℝ)..(s : ℝ), f u
  rw [intervalIntegral.integral_comp_add_left, add_zero]
  have h1 : IntervalIntegrable f volume 0 s := hf.mono_set (by
    rw [uIcc_of_le s.2.1, uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl s.2.2)
  have h2 : IntervalIntegrable f volume s ((s : ℝ) + t) := hf.mono_set (by
    rw [uIcc_of_le (by linarith [t.2.1] : (s : ℝ) ≤ s + t), uIcc_of_le hH]
    exact Icc_subset_Icc s.2.1 (by linarith [t.2.2]))
  exact eq_sub_iff_add_eq.mpr (by
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals h1 h2)

/-- The reflected integral path restarts from its actual state at `s`, with translated forcing
and driver increments. This includes every signed coordinate and every product-floor mask. -/
theorem reflectedForcing_shift {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (s : HorizonTime H) (reflect : I → Bool)
    (f : ℝ → I → ℝ) (hf : IntervalIntegrable f volume 0 H)
    (start : I → ℝ) (w : C(HorizonTime H, I → ℝ)) :
    reflectedForcing (sub_nonneg.mpr s.2.2) reflect (fun t ↦ f (s + t))
      (forcing_shift_integrable hH s f hf)
      (reflectedForcing hH reflect f hf start w s) (shiftDriver s w) =
        shiftPath s (reflectedForcing hH reflect f hf start w) := by
  unfold reflectedForcing
  rw [← productReflection_shift]
  apply congrArg (productReflection reflect)
  unfold forcingInput
  rw [horizonPrimitive_shift hH s f hf]
  ext t i
  simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply,
    Pi.add_apply, Pi.sub_apply, productRestartInput, shiftDriver, shiftPath,
    ContinuousMap.comp_apply]
  ring

end
end MindFormal
