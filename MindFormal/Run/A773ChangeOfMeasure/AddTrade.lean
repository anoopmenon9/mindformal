import MindFormal.Run.A773ChangeOfMeasure.AuxiliaryDrift
import MindFormal.Run.A695LearningValue.NativeInputTrade

set_option linter.style.header false

/-! CC1.5's control and the pathwise identity it gives.

`addControl` reads the drift that CC1.5 adds back (`addDrift`) through the
inverse of the constant invertible joint loading of the noisy coordinates,
at arguments clamped to a box; inside the box it is exactly `Σ⁻¹ 𝔟^add`
(`addControl_loaded`). It is bounded and continuous (`addControl_bounded`),
and read along a progressive state and pulse it is progressive
(`addControl_progressive`).

`global_add_trade`: if the auxiliary run (CC1.4's coefficients) stays in the
box on `[0,a]` and the sources are corrected by the integral of its control,
the original mind's native solution driven by the corrected sources is the
auxiliary path on `[0,a]`, with the same native records. This is the
pathwise content of "under the tilted measure `dZ - V dt` is Brownian;
substituting adds precisely `𝔟^add`". -/

namespace MindFormal.A773ChangeOfMeasure
noncomputable section
open Set MeasureTheory AccessibleOutcome A695LearningValue
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal BigOperators

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- CC1.5's control `Σ⁻¹ 𝔟^add`, read at box-clamped arguments. -/
def addControl (d : MindDriftData (Fin N) n T Λ)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U R : ℝ≥0)
    (u q : Fin N → ℝ) (x : MindState (Fin N) n T Λ) : Noisy N n T → ℝ :=
  L.symm (noisyProjection (assembledDrift (extendMindData d)
    (clampBox U u) (clampBox 1 q) (clampBox R x) -
      assembledDrift (extendMindData (auxData d))
        (clampBox U u) (clampBox 1 q) (clampBox R x)))

/-- The control is continuous in its arrays and bounded. -/
theorem addControl_bounded (d : MindDriftData (Fin N) n T Λ)
    (hd : PhysicalCoefficientRegularity d)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U R : ℝ≥0) :
    Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) × MindState (Fin N) n T Λ ↦
        addControl d L U R p.1 p.2.1 p.2.2) ∧
      ∃ K : ℝ≥0, ∀ u q x, ‖addControl d L U R u q x‖ ≤ K := by
  let raw := fun p : (Fin N → ℝ) × (Fin N → ℝ) × MindState (Fin N) n T Λ ↦
    L.symm (noisyProjection (assembledDrift (extendMindData d) p.1 p.2.1 p.2.2 -
      assembledDrift (extendMindData (auxData d)) p.1 p.2.1 p.2.2))
  have hc : Continuous raw := by
    have hb := (assembledDrift_localLipschitz (extendMindData d)
      (extendMindData_regular d hd)).continuous
    have ha := (assembledDrift_localLipschitz (extendMindData (auxData d))
      (extendMindData_regular (auxData d) (auxData_regular hd))).continuous
    exact L.symm.continuous.comp (noisyProjection.continuous.comp (hb.sub ha))
  have hclip : Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) × MindState (Fin N) n T Λ ↦
      (clampBox U p.1, clampBox 1 p.2.1, clampBox R p.2.2)) :=
    ((clampBox_lipschitz U).continuous.comp continuous_fst).prodMk
      (((clampBox_lipschitz 1).continuous.comp (by fun_prop)).prodMk
        ((clampBox_lipschitz R).continuous.comp (by fun_prop)))
  have hcont : Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) × MindState (Fin N) n T Λ ↦
      addControl d L U R p.1 p.2.1 p.2.2) := by
    simpa only [raw, Function.comp_def, addControl] using hc.comp hclip
  refine ⟨hcont, ?_⟩
  obtain ⟨K, hK, hb⟩ := continuous_primitive_ball_bound hc (U + R + 1)
  refine ⟨⟨K, hK⟩, fun u q x ↦ ?_⟩
  change ‖addControl d L U R u q x‖ ≤ K
  have hcu := mem_closedBall_zero_iff.mp (clampBox_mem U u)
  have hcq := mem_closedBall_zero_iff.mp (clampBox_mem 1 q)
  simp only [NNReal.coe_one] at hcq
  have hcx := mem_closedBall_zero_iff.mp (clampBox_mem R x)
  have harg : ‖(clampBox U u, clampBox 1 q, clampBox R x)‖ ≤ (U : ℝ) + R + 1 := by
    dsimp only [Prod.norm_def]
    exact max_le (by linarith [U.coe_nonneg, R.coe_nonneg])
      (max_le (by linarith [U.coe_nonneg, R.coe_nonneg]) (by linarith [U.coe_nonneg]))
  simpa only [raw, addControl] using hb (clampBox U u, clampBox 1 q, clampBox R x) harg

/-- A chosen bound for the control. -/
def addControlBound (d : MindDriftData (Fin N) n T Λ) (hd : PhysicalCoefficientRegularity d)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U R : ℝ≥0) : ℝ≥0 :=
  Classical.choose (addControl_bounded d hd L U R).2

theorem addControlBound_spec (d : MindDriftData (Fin N) n T Λ)
    (hd : PhysicalCoefficientRegularity d)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U R : ℝ≥0)
    (u q : Fin N → ℝ) (x : MindState (Fin N) n T Λ) :
    ‖addControl d L U R u q x‖ ≤ addControlBound d hd L U R :=
  Classical.choose_spec (addControl_bounded d hd L U R).2 u q x

/-- Read along a progressive pulse and state with a measurable deterministic
input, the control is progressive. -/
theorem addControl_progressive {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 mΩ) (d : MindDriftData (Fin N) n T Λ)
    (hd : PhysicalCoefficientRegularity d)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U R : ℝ≥0)
    (u : ℝ≥0 → Fin N → ℝ) (hu : Measurable u)
    (q : ℝ≥0 → Ω → Fin N → ℝ) (x : ℝ≥0 → Ω → MindState (Fin N) n T Λ)
    (hq : Progressive ℱ q) (hx : Progressive ℱ x) :
    Progressive ℱ (fun t ω ↦ addControl d L U R (u t) (q t ω) (x t ω)) := by
  intro H
  have hc := (addControl_bounded d hd L U R).1
  have hum : StronglyMeasurable[(inferInstance : MeasurableSpace (Iic H)).prod (ℱ H)]
      (fun p : Iic H × Ω ↦ u p.1) :=
    (hu.comp (measurable_subtype_coe.comp measurable_fst)).stronglyMeasurable
  have hp : StronglyMeasurable[(inferInstance : MeasurableSpace (Iic H)).prod (ℱ H)]
      (fun p : Iic H × Ω ↦ (u p.1, q p.1 p.2, x p.1 p.2)) :=
    hum.prodMk ((hq H).prodMk (hx H))
  simpa only [Function.comp_def] using hc.comp_stronglyMeasurable hp

/-- Inside the box, the loaded control is exactly CC1.5's added drift
`𝔟^add`, the difference of the original and auxiliary assembled drifts,
including the zero trace rows. -/
theorem addControl_loaded (d : MindDriftData (Fin N) n T Λ)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U R : ℝ≥0)
    (u q : Fin N → ℝ) (x : MindState (Fin N) n T Λ)
    (hu : 0 ≤ u) (hub : ‖u‖ ≤ U) (hqb : ‖q‖ ≤ 1) (hxb : ‖x‖ ≤ R)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) (hr : ∀ i, 0 ≤ mindTrace x i) :
    fullLoading (Λ := Λ) L (addControl d L U R u q x) = addDrift d u q x := by
  have hcu := clampBox_of_mem (mem_closedBall_zero_iff.mpr hub)
  have hcq := clampBox_of_mem (R := (1 : ℝ≥0)) (mem_closedBall_zero_iff.mpr hqb)
  have hcx := clampBox_of_mem (mem_closedBall_zero_iff.mpr hxb)
  simp only [addControl, hcu, hcq, hcx,
    extendMindData_drift_eq d u q x hu hq hr,
    extendMindData_drift_eq (auxData d) u q x hu hq hr,
    fullLoading, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  ext c
  rcases c with ij | (i | (iba | il))
  · rfl
  · rfl
  · rfl
  · change 0 = addDrift d u q x (.inr (.inr (.inr il)))
    rw [addDrift_trace]

/-- The control read along a global auxiliary run. -/
def globalAddControl (G : PhysicalGlobalData N n T Λ) (d : MindDriftData (Fin N) n T Λ)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U R : ℝ≥0)
    (u : ℝ≥0 → Fin N → ℝ) (t : ℝ≥0) : Noisy N n T → ℝ :=
  addControl d L U R (u t) (G.pulse t) (G.path t).val

/-- The pathwise substitution of CC1.5. If the auxiliary run `G` (CC1.4's
coefficients, the presentation `u`, sources `b`) stays in the box on
`[0,a]`, then the original mind `F` driven by the sources corrected by the
integral of the control is the auxiliary path on `[0,a]`, with the same
native records. -/
theorem global_add_trade (G : PhysicalGlobalData N n T Λ)
    (F : FinitePathSystem N n T Λ (Noisy N n T)) (a : ℝ≥0)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U R : ℝ≥0)
    (u : ℝ≥0 → Fin N → ℝ)
    (hd : G.data = auxData F.data) (hs : G.start = F.start)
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
      ∫ s in Ioc 0 (t : ℝ≥0), globalAddControl G F.data L U R u s j ∂timeMeasure)
    (hi : IntervalIntegrable
      (fun s : ℝ ↦ globalAddControl G F.data L U R u s.toNNReal) volume 0 (a : ℝ))
    (hR : ‖nativeCompactPath G a‖ ≤ R) :
    (G.toFinite a).coupledHistory = (F.finite a w).coupledHistory ∧
      nativeCompactPath G a = physicalPathValue (F.path a w) := by
  let D := G.toFinite a
  let E := F.finite a w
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
  -- the switched forcing difference is the loaded control along the box
  have hc (s : ℝ) (hsH : s ∈ Icc 0 (a : ℝ)) :
      switchedForcing D D s - switchedForcing D E s =
        -fullLoading (Λ := Λ) L (globalAddControl G F.data L U R u s.toNNReal) := by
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
    have hload := addControl_loaded F.data L U R (u s.toNNReal) (G.pulse s.toNNReal)
      (G.path s.toNNReal).val
      (by
        have h := F.program.nonnegative ((s.toNNReal : ℝ≥0), actionPast s.toNNReal
          (D.coupledHistory false).val)
        rwa [hu _ (hta s hsH)] at h)
      (hU s.toNNReal (hta s hsH))
      (by rw [hpulse]; exact binary_array_norm _ (historyPulse_binary _ _ s))
      hxb (by rw [hpulse]; exact historyPulse_binary _ _ s)
      (G.path s.toNNReal).property.2
    have hDD : switchedForcing D D s = assembledDrift (auxData F.data) (u s.toNNReal)
        (G.pulse s.toNNReal) (G.path s.toNNReal).val := by
      simp only [switchedForcing, hinputD s hsH, hx, ← hpulse]
      rw [show D.data = G.data from rfl, hd]
    have hDE : switchedForcing D E s = assembledDrift F.data (u s.toNNReal)
        (G.pulse s.toNNReal) (G.path s.toNNReal).val := by
      have hEp : E.pause = D.pause := hp.symm
      simp only [switchedForcing, hinputE s hsH, hx, hEp, ← hpulse]
      rfl
    rw [hDD, hDE, globalAddControl, hload, addDrift]
    abel
  have he := physical_integrated_trade D E hs hp
    (congrArg (fun r : PhysicalNativeReads N n T ↦ r.guards (Λ := Λ)) hr)
    (congrArg (fun r : PhysicalNativeReads N n T ↦ fun c ↦ ⇑(r.scores (Λ := Λ) c)) hr)
    (fun t ↦ ?_)
  · exact ⟨he.1, congrArg physicalPathValue he.2⟩
  · have hi' := F.corrected_driver a L hload (globalAddControl G F.data L U R u) hi b hb w hw t
    have ht0 : 0 ≤ (t : ℝ) := (Set.mem_Icc.mp t.property).1
    have htH : (⟨t, ht0⟩ : ℝ≥0) ≤ a := (Set.mem_Icc.mp t.property).2
    change F.driver a w t = G.driver ⟨t, ht0⟩ + _
    rw [hi', hdriver ⟨t, ht0⟩ htH, sub_eq_add_neg, ← intervalIntegral.integral_neg]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs'
    rw [uIcc_of_le ht0] at hs'
    exact (hc s ⟨hs'.1, hs'.2.trans (Set.mem_Icc.mp t.property).2⟩).symm

end
end MindFormal.A773ChangeOfMeasure
