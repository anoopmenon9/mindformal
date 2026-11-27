import MindFormal.Run.A773ChangeOfMeasure.AddTrade
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionNativeSupport
noncomputable section
open Set MeasureTheory AccessibleOutcome A695LearningValue A773ChangeOfMeasure
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The drift-removal comparison keeps the physical start, full D4,
original loading, input program and both native reads and release clocks. -/
def auxiliarySystem (F : FinitePathSystem N n T Λ (Noisy N n T)) :
    FinitePathSystem N n T Λ (Noisy N n T) :=
  { F with
    data := auxData F.data
    regular := auxData_regular F.regular }

/-- Along an original native run in a bounded box, the opposite source
control removes precisely the complete added drift. Both native histories
are consequences of coupled uniqueness, with no prescribed event. -/
theorem global_remove_trade (G : PhysicalGlobalData N n T Λ)
    (F : FinitePathSystem N n T Λ (Noisy N n T)) (a : ℝ≥0)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U R : ℝ≥0)
    (u : ℝ≥0 → Fin N → ℝ)
    (hd : G.data = F.data) (hs : G.start = F.start)
    (hp : G.pause = F.pause) (hr : G.reads = F.reads)
    (hu : ∀ t : ℝ≥0, t ≤ a → ∀ h, F.program.read ((t : ℝ≥0), h) = u t)
    (hv : ∀ t : ℝ≥0, t ≤ a → ∀ h, G.read (t : ℝ≥0) h = u t)
    (hU : ∀ t : ℝ≥0, t ≤ a → ‖u t‖ ≤ U)
    (hload : ∀ z : Noisy N n T → ℝ, ∀ c,
      (∑ j, F.matrix c j * z j) = fullLoading (Λ := Λ) L z c)
    (b : Noisy N n T → ℝ≥0 → ℝ) (hb : ∀ j, b j 0 = 0)
    (hdriver : ∀ t ≤ a, G.driver t = fullLoading L (fun j ↦ b j t))
    (w : CompactSources a (Noisy N n T))
    (hw : ∀ j t, w j t = b j t -
      ∫ s in Ioc 0 (t : ℝ≥0), -globalAddControl G F.data L U R u s j ∂timeMeasure)
    (hi : IntervalIntegrable
      (fun s : ℝ ↦ globalAddControl G F.data L U R u s.toNNReal) volume 0 (a : ℝ))
    (hR : ‖nativeCompactPath G a‖ ≤ R) :
    (G.toFinite a).coupledHistory = ((auxiliarySystem F).finite a w).coupledHistory ∧
      nativeCompactPath G a = physicalPathValue ((auxiliarySystem F).path a w) := by
  let D := G.toFinite a
  let A := auxiliarySystem F
  let E := A.finite a w
  have hta (t : ℝ) (ht : t ∈ Icc 0 (a : ℝ)) : t.toNNReal ≤ a :=
    Real.toNNReal_le_iff_le_coe.mpr ht.2
  have hinputD (t : ℝ) (ht : t ∈ Icc 0 (a : ℝ)) :
      D.world.input (D.coupledHistory false).val t = u t.toNNReal := by
    change G.read (max t 0) (actionPast (max t 0) (D.coupledHistory false).val) = _
    rw [max_eq_left ht.1]
    simpa only [Real.coe_toNNReal t ht.1] using
      hv t.toNNReal (hta t ht) (actionPast t (D.coupledHistory false).val)
  have hinputE (t : ℝ) (ht : t ∈ Icc 0 (a : ℝ)) :
      E.world.input (D.coupledHistory false).val t = u t.toNNReal := by
    change F.program.read (max t 0, actionPast (max t 0) (D.coupledHistory false).val) = _
    rw [max_eq_left ht.1]
    simpa only [Real.coe_toNNReal t ht.1] using
      hu t.toNNReal (hta t ht) (actionPast t (D.coupledHistory false).val)
  have hc (s : ℝ) (hsH : s ∈ Icc 0 (a : ℝ)) :
      switchedForcing D D s - switchedForcing D E s =
        fullLoading (Λ := Λ) L (globalAddControl G F.data L U R u s.toNNReal) := by
    have hsn : (s.toNNReal : ℝ) ∈ Icc 0 (a : ℝ) := by
      simpa only [Real.coe_toNNReal s hsH.1] using hsH
    have hpulse : G.pulse s.toNNReal =
        historyPulse (D.pause true) (D.coupledHistory true).val s := by
      ext i
      change G.pulse (s.toNNReal : ℝ) i =
        historyPulse (G.pause true) ((G.toFinite a).coupledHistory true).val s i
      simpa only [Real.coe_toNNReal s hsH.1] using
        physicalGlobal_pulse_eq G a s.toNNReal hsn i
    have hval : (G.path s.toNNReal).val = nativeCompactPath G a ⟨s, hsH⟩ := by
      have hn : s.toNNReal = (⟨s, hsH.1⟩ : ℝ≥0) :=
        Subtype.ext (Real.coe_toNNReal s hsH.1)
      rw [hn]
      exact (nativeCompactPath_eval G a ⟨s, hsH⟩).symm
    have hx : (physicalPathValue D.coupledPath).IccExtend D.horizon_nonneg s =
        (G.path s.toNNReal).val := by
      rw [hval]
      exact Set.IccExtend_val D.horizon_nonneg (physicalPathValue D.coupledPath) ⟨s, hsH⟩
    have hxb : ‖(G.path s.toNNReal).val‖ ≤ R := by
      rw [hval]
      exact ((nativeCompactPath G a).norm_coe_le_norm _).trans hR
    have hloaded := addControl_loaded F.data L U R (u s.toNNReal) (G.pulse s.toNNReal)
      (G.path s.toNNReal).val
      (by
        have h := F.program.nonnegative ((s.toNNReal : ℝ≥0), actionPast s.toNNReal
          (D.coupledHistory false).val)
        rwa [hu _ (hta s hsH)] at h)
      (hU s.toNNReal (hta s hsH))
      (by rw [hpulse]; exact binary_array_norm _ (historyPulse_binary _ _ s))
      hxb (by rw [hpulse]; exact historyPulse_binary _ _ s)
      (G.path s.toNNReal).property.2
    have hDD : switchedForcing D D s = assembledDrift F.data (u s.toNNReal)
        (G.pulse s.toNNReal) (G.path s.toNNReal).val := by
      simp only [switchedForcing, hinputD s hsH, hx, ← hpulse]
      rw [show D.data = G.data from rfl, hd]
    have hDE : switchedForcing D E s = assembledDrift (auxData F.data) (u s.toNNReal)
        (G.pulse s.toNNReal) (G.path s.toNNReal).val := by
      have hEp : E.pause = D.pause := hp.symm
      simp only [switchedForcing, hinputE s hsH, hx, hEp, ← hpulse]
      rfl
    rw [hDD,hDE,globalAddControl,hloaded,addDrift]
  have he := physical_integrated_trade D E hs hp
    (congrArg (fun r : PhysicalNativeReads N n T ↦ r.guards (Λ := Λ)) hr)
    (congrArg (fun r : PhysicalNativeReads N n T ↦ fun c ↦ ⇑(r.scores (Λ := Λ) c)) hr)
    (fun t ↦ ?_)
  · exact ⟨he.1,congrArg physicalPathValue he.2⟩
  · have hi' := A.corrected_driver a L hload
      (fun s ↦ -globalAddControl G F.data L U R u s) hi.neg b hb w hw t
    have htH : (⟨t,t.property.1⟩ : ℝ≥0) ≤ a := t.property.2
    change A.driver a w t = G.driver ⟨t,t.property.1⟩ + _
    rw [hi',hdriver ⟨t,t.property.1⟩ htH,sub_eq_add_neg,← intervalIntegral.integral_neg]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs'
    rw [uIcc_of_le t.property.1] at hs'
    have hh := hc s ⟨hs'.1,hs'.2.trans t.property.2⟩
    simpa only [map_neg,neg_neg] using hh.symm

end
end MindFormal.CompanionNativeSupport
