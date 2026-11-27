import MindFormal.Run.A695LearningValue.FiniteDriverChange
import MindFormal.Run.A695LearningValue.DriverInput
import MindFormal.Run.A695LearningValue.NativeCompactPath

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory AccessibleOutcome
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal BigOperators

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The localized change of a deterministic received input, evaluated
on the complete native state and its actual focus pulse. -/
def globalInputControl (G : PhysicalGlobalData N n T Λ)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U R : ℝ≥0)
    (u v : ℝ≥0 → Fin N → ℝ) (t : ℝ≥0) : Noisy N n T → ℝ :=
  clippedInputControl G.data L U R (u t) (v t) (G.pulse t) (G.path t).val

/-- Original corrected sources identify the entire alternate native
path and both histories on a compact state box. The equality is derived
from the complete I--III/D4 input difference before reflection. -/
theorem global_input_trade (G : PhysicalGlobalData N n T Λ)
    (F : FinitePathSystem N n T Λ (Noisy N n T)) (H : ℝ≥0)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U R : ℝ≥0)
    (u v : ℝ≥0 → Fin N → ℝ)
    (hd : G.data = F.data) (hs : G.start = F.start)
    (hp : G.pause = F.pause) (hr : G.reads = F.reads)
    (hu : ∀ t h, F.program.read ((t : ℝ≥0), h) = u t)
    (hv : ∀ t h, G.read (t : ℝ≥0) h = v t)
    (hU : ∀ t, ‖u t‖ ≤ U ∧ ‖v t‖ ≤ U)
    (hload : ∀ z : Noisy N n T → ℝ, ∀ c,
      (∑ j, F.matrix c j*z j)=fullLoading (Λ := Λ) L z c)
    (b : Noisy N n T → ℝ≥0 → ℝ) (hb : ∀ j, b j 0=0)
    (hdriver : ∀ t ≤ H, G.driver t=fullLoading L (fun j ↦ b j t))
    (w : CompactSources H (Noisy N n T))
    (hw : ∀ j t, w j t=b j t-
      ∫ s in Ioc 0 (t : ℝ≥0), globalInputControl G L U R u v s j ∂timeMeasure)
    (hi : IntervalIntegrable
      (fun s : ℝ ↦ globalInputControl G L U R u v s.toNNReal) volume 0 (H : ℝ))
    (hR : ‖nativeCompactPath G H‖ ≤ R) :
    (G.toFinite H).coupledHistory=(F.finite H w).coupledHistory ∧
      nativeCompactPath G H=physicalPathValue (F.path H w) := by
  let D := G.toFinite H
  let E := F.finite H w
  have hinputD (t : ℝ) (ht : 0 ≤ t) :
      D.world.input (D.coupledHistory false).val t=v t.toNNReal := by
    change G.read (max t 0) (actionPast (max t 0) (D.coupledHistory false).val)=_
    rw [max_eq_left ht]
    simpa only [Real.coe_toNNReal t ht] using
      hv t.toNNReal (actionPast t (D.coupledHistory false).val)
  have hinputE (t : ℝ) (ht : 0 ≤ t) :
      E.world.input (D.coupledHistory false).val t=u t.toNNReal := by
    change F.program.read (max t 0,actionPast (max t 0) (D.coupledHistory false).val)=_
    rw [max_eq_left ht]
    simpa only [Real.coe_toNNReal t ht] using
      hu t.toNNReal (actionPast t (D.coupledHistory false).val)
  have hc (s : ℝ) (hsH : s ∈ Icc 0 (H : ℝ)) :
      inputControl D E L U R s=globalInputControl G L U R u v s.toNNReal := by
    have hsn : (s.toNNReal : ℝ) ∈ Icc 0 (H : ℝ) := by
      simpa only [Real.coe_toNNReal s hsH.1] using hsH
    have hpulse : G.pulse s.toNNReal=
        historyPulse (D.pause true) (D.coupledHistory true).val s := by
      ext i
      change G.pulse (s.toNNReal : ℝ) i =
        historyPulse (G.pause true) ((G.toFinite H).coupledHistory true).val s i
      simpa only [Real.coe_toNNReal s hsH.1] using
        physicalGlobal_pulse_eq G H s.toNNReal hsn i
    have hx : (physicalPathValue D.coupledPath).IccExtend D.horizon_nonneg s =
        (G.path s.toNNReal).val := by
      rw [show (physicalPathValue D.coupledPath).IccExtend D.horizon_nonneg s =
          (D.coupledPath ⟨s,hsH⟩).val from
        Set.IccExtend_val D.horizon_nonneg (physicalPathValue D.coupledPath) ⟨s,hsH⟩]
      have hn : s.toNNReal=(⟨s,hsH.1⟩ : ℝ≥0) :=
        Subtype.ext (Real.coe_toNNReal s hsH.1)
      rw [hn]
      exact nativeCompactPath_eval G H ⟨s,hsH⟩
    simp only [inputControl,globalInputControl,hinputD s hsH.1,hinputE s hsH.1,
      hpulse,hx,show D.data=G.data from rfl]
  have he := physical_clipped_trade D E L U R hd hs hp
    (congrArg (fun r : PhysicalNativeReads N n T ↦ r.guards (Λ := Λ)) hr)
    (congrArg (fun r : PhysicalNativeReads N n T ↦ fun c ↦ ⇑(r.scores (Λ := Λ) c)) hr)
    (fun s hsH ↦ by rw [hinputE s hsH.1,hinputD s hsH.1]; exact hU s.toNNReal)
    (fun t ↦ ((nativeCompactPath G H).norm_coe_le_norm t).trans hR) (fun t ↦ ?_)
  · exact ⟨he.1,congrArg physicalPathValue he.2⟩
  · have hi' := F.corrected_driver H L hload (globalInputControl G L U R u v) hi b hb w hw t
    change F.driver H w t=G.driver ⟨t,t.property.1⟩-_
    rw [hdriver _ t.property.2]
    refine hi'.trans (congrArg (fullLoading L (fun j ↦ b j ⟨t,t.property.1⟩)-·) ?_)
    apply intervalIntegral.integral_congr
    intro s hs'
    rw [uIcc_of_le t.property.1] at hs'
    exact congrArg (fullLoading L) (hc s ⟨hs'.1,hs'.2.trans t.property.2⟩).symm

end
end MindFormal.A695LearningValue
