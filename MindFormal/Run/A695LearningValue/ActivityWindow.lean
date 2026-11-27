import MindFormal.Run.A695LearningValue.NativeCompactPath
import MindFormal.Run.A617Settling.Activity

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A moving activity window of a compact path. Endpoint extension only
defines the read outside the compact domain; it changes no native path. -/
def activityWindow (H L : ℝ≥0) (i : Fin N) (cut : ℝ)
    (x : C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ)) :
    C(HorizonTime (L : ℝ), ℝ) :=
  ⟨fun t ↦ mindActivity ((x.IccExtend H.coe_nonneg) (cut + t)) i, by
    unfold mindActivity
    fun_prop⟩

omit [Fintype T] [Fintype Λ] in
theorem activityWindow_continuous (H L : ℝ≥0) (i : Fin N) :
    Continuous (fun a : ℝ × C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ) ↦
      activityWindow H L i a.1 a.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun a :
    (ℝ × C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ)) × HorizonTime (L : ℝ) ↦
      mindActivity ((a.1.2.IccExtend H.coe_nonneg) (a.1.1 + a.2)) i)
  simp only [ContinuousMap.IccExtend, ContinuousMap.coe_mk, Set.IccExtend]
  unfold mindActivity
  fun_prop

/-- When the window stays in the construction horizon, its extended read
is exactly the activity of the original complete native run. -/
theorem activityWindow_native (G : PhysicalGlobalData N n T Λ) (H L : ℝ≥0)
    (i : Fin N) {cut : ℝ} (hc : 0 ≤ cut) (hH : cut + L ≤ H) :
    activityWindow H L i cut (nativeCompactPath G H) =
      A617Settling.activityBlock G i cut L := by
  ext t
  let s : HorizonTime (H : ℝ) :=
    ⟨cut + t, add_nonneg hc t.property.1, by linarith [t.property.2]⟩
  change mindActivity ((nativeCompactPath G H).IccExtend H.coe_nonneg s) i = _
  rw [show (nativeCompactPath G H).IccExtend H.coe_nonneg s =
    nativeCompactPath G H s from Set.IccExtend_val H.coe_nonneg _ s,
    nativeCompactPath_eval]
  change mindActivity ((G.path ⟨s, s.property.1⟩).val) i =
    mindActivity ((G.path (s : ℝ).toNNReal).val) i
  rw [show (s : ℝ).toNNReal = (⟨s, s.property.1⟩ : ℝ≥0) from
    Subtype.ext (Real.coe_toNNReal _ s.property.1)]

end
end MindFormal.A695LearningValue
