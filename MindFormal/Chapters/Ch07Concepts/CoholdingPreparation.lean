import MindFormal.Chapters.Ch07Concepts.CoholdingControl
set_option linter.style.header false

/-! C5 is assembled on the original admitted ground. This module derives
the reference innovation and the two-clock native inclusion. Its price uses
the existing fullBoxLipschitz constant; the source's displayed rectangular
L_K and the C3--C4 calibrated-bank error still have separate obligations. -/

namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators
open AccessibleOutcome CoholdingExample CoholdingCertificate

variable {N : ℕ}

def rampPath (H : ℝ≥0) (P : Parameters) (t₀ : ℝ) (a U : Fin N → ℝ) :
    C(HorizonTime H, CoholdingExample.State N) :=
  proposedPath (rampState P t₀ a U) (rampState_ac P t₀ H a U)

theorem rampPath_physical (H : ℝ≥0) (P : Parameters) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (a U : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i) (t : HorizonTime H) :
    PhysicalMindState (rampPath H P t₀ a U t) :=
  rampState_physical P ht₀ a U ha t.property.1

/-- Integrate the complete relation/value/trace equations. The only
nonzero raw control is on I; this is proved from C5, III and D4. -/
theorem rampForcing_integral_nonactivity (P : Parameters) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (a U : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i) (hU : ∀ i, 0 ≤ U i)
    (c : CoordinateIndex (Fin N) 1 Unit Unit)
    (hc : ∀ i, c ≠ .inr (.inl i)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, rampForcing P t₀ a U s c) = rampState P t₀ a U t c := by
  have hF := (continuous_apply c).comp (rampForcing_continuous P t₀ a U)
  have hs0 : ∀ s ∈ uIcc (0 : ℝ) t, 0 ≤ s := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    exact hs.1
  rcases c with ij | (i | (iba | il))
  · have hd : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun s ↦ rampState P t₀ a U s (.inl ij))
          (rampForcing P t₀ a U s (.inl ij)) s := by
      intro s hs
      apply (rampState_relation_hasDerivAt P 1 t₀ a U ij.1 ij.2 s).congr_deriv
      exact congrFun (rampForcing_eq P ht₀ a U ha hU (hs0 s hs) 1).symm (.inl ij)
    simpa only [rampState_zero, Pi.zero_apply, sub_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hF.intervalIntegrable 0 t)
  · exact False.elim (hc i rfl)
  · have hz : ∀ s ∈ uIcc (0 : ℝ) t,
        rampForcing P t₀ a U s (.inr (.inr (.inl iba))) = 0 := by
      intro s hs
      rw [rampForcing_eq P ht₀ a U ha hU (hs0 s hs) 1]
      exact rampState_value_drift P 1 t₀ a U iba.1 iba.2.1 iba.2.2 s
    change (∫ s in (0 : ℝ)..t, rampForcing P t₀ a U s (.inr (.inr (.inl iba)))) = 0
    rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
  · have hd : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun s ↦ rampState P t₀ a U s (.inr (.inr (.inr il))))
          (rampForcing P t₀ a U s (.inr (.inr (.inr il)))) s := by
      intro s hs
      apply (rampState_trace_hasDerivAt P 1 t₀ a U il.1 il.2 s).congr_deriv
      exact congrFun (rampForcing_eq P ht₀ a U ha hU (hs0 s hs) 1).symm _
    simpa only [rampState_zero, Pi.zero_apply, sub_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hF.intervalIntegrable 0 t)

variable {Ω : Type*} [MeasurableSpace Ω]

theorem rampPath_quietForcing (H : ℝ≥0) (P : Parameters) {t₀ e : ℝ}
    (ht₀ : 0 < t₀) (he : 0 < e) (G : EquationGround Ω (Sources N))
    (hG : CompletedEquationGround G) (a U : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hU : ∀ i, 0 ≤ U i) {s : ℝ} (hs : s ∈ Icc 0 (H : ℝ)) :
    quietForcing (setting H N P he G hG U hU).deterministic (rampPath H P t₀ a U) s =
      rampForcing P t₀ a U s := by
  change assembledDrift (coefficients N P e) U 0
    ((rampPath H P t₀ a U).IccExtend H.coe_nonneg s) = _
  rw [show (rampPath H P t₀ a U).IccExtend H.coe_nonneg s =
    rampPath H P t₀ a U ⟨s, hs⟩ from
      Set.IccExtend_val H.coe_nonneg (rampPath H P t₀ a U) ⟨s, hs⟩]
  exact (rampForcing_eq P ht₀ a U ha hU hs.1 e).symm

set_option maxHeartbeats 1000000 in
-- Identify the assembled admitted state and its full vector integral once.
/-- CT1 C5--C6: the raw activity control has exactly the demanded full
reference innovation. All II/III and D4 controls are proved zero by their
integrated equations, including the actual entering state and trace. -/
theorem rampPath_innovation (H : ℝ≥0) (P : Parameters) {t₀ e : ℝ}
    (ht₀ : 0 < t₀) (he : 0 < e) (G : EquationGround Ω (Sources N))
    (hG : CompletedEquationGround G) (a U : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hU : ∀ i, 0 ≤ U i) (t : HorizonTime H) :
    referenceInnovation (setting H N P he G hG U hU).deterministic
      (rampPath H P t₀ a U) (rampPath_physical H P ht₀ a U ha) t =
        noisyInclusion (fun j ↦ rawControl P t₀ a U j t) := by
  let C := setting H N P he G hG U hU
  let y := rampPath H P t₀ a U
  have hq := quietForcing_integrable C.deterministic y (rampPath_physical H P ht₀ a U ha)
  have hsub : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc 0 (H : ℝ) := by
    rw [uIcc_of_le t.property.1, uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc le_rfl t.property.2
  have hi (c : CoordinateIndex (Fin N) 1 Unit Unit) :
      (∫ s in (0 : ℝ)..(t : ℝ), quietForcing C.deterministic y s) c =
        ∫ s in (0 : ℝ)..(t : ℝ), rampForcing P t₀ a U s c := by
    let p : CoholdingExample.State N →L[ℝ] ℝ := ContinuousLinearMap.proj c
    have hp := p.intervalIntegral_comp_comm (hq.mono_set hsub)
    change (∫ s in (0 : ℝ)..(t : ℝ), quietForcing C.deterministic y s c) =
      (∫ s in (0 : ℝ)..(t : ℝ), quietForcing C.deterministic y s) c at hp
    rw [← hp]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.property.1] at hs
    exact congrFun (rampPath_quietForcing H P ht₀ he G hG a U ha hU
      ⟨hs.1, hs.2.trans t.property.2⟩) c
  ext c
  change (rampState P t₀ a U t - 0 -
    (∫ s in (0 : ℝ)..(t : ℝ), quietForcing C.deterministic y s)) c = _
  simp only [Pi.sub_apply, sub_zero]
  rw [hi]
  rcases c with ij | (i | (iba | il))
  · rw [rampForcing_integral_nonactivity P ht₀ a U ha hU (.inl ij) (by simp)
      t.property.1]
    rw [sub_self]
    rfl
  · rfl
  · rw [rampForcing_integral_nonactivity P ht₀ a U ha hU
      (.inr (.inr (.inl iba))) (by simp) t.property.1]
    rw [sub_self]
    rfl
  · rw [rampForcing_integral_nonactivity P ht₀ a U ha hU
      (.inr (.inr (.inr il))) (by simp) t.property.1]
    rw [sub_self]
    rfl

/-- Both native guards are derived from the source Y=O=x reads on an
open neighborhood of the ramp. No quiet schedule is supplied. -/
theorem rampPath_guard (H : ℝ≥0) (P : Parameters) {t₀ e A δ : ℝ}
    (ht₀ : 0 < t₀) (he : 0 < e) (G : EquationGround Ω (Sources N))
    (hG : CompletedEquationGround G) (a U : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hU : ∀ i, 0 ≤ U i) (haA : ∀ i, a i ≤ A)
    (hAδ : A + δ < 2) (t : HorizonTime H) (z : PhysicalState N 1 Unit Unit)
    (hz : ‖z.val - rampPath H P t₀ a U t‖ < δ) (c : Bool) (j : Fin N) :
    (setting H N P he G hG U hU).deterministic.guard c z j < 0 := by
  have hj := (norm_le_pi_norm (z.val - rampPath H P t₀ a U t) (.inr (.inl j))).trans_lt hz
  change |mindActivity z.val j - a j * ramp t₀ t| < δ at hj
  have hx : a j * ramp t₀ t ≤ A := by
    have hxj : a j * ramp t₀ t ≤ a j := by
      simpa using mul_le_mul_of_nonneg_left (ramp_bounds ht₀ t.property.1).2 (ha j)
    exact hxj.trans (haA j)
  have hx2 : mindActivity z.val j < 2 := by linarith [(abs_lt.mp hj).2]
  change (mind N P e).reads.guards c z j < 0
  cases c
  · rw [action_guard]
    linarith
  · rw [focus_guard]
    exact (min_le_right _ _).trans_lt (sub_neg.mpr hx2)

def activityCoordinates (N : ℕ) : Finset (Sources N) :=
  Finset.univ.image fun i ↦ .inr (.inl i)

theorem rawControl_nonactivity (P : Parameters) (t₀ : ℝ) (a U : Fin N → ℝ)
    (j : Sources N) (hj : j ∉ activityCoordinates N) :
    rawControl P t₀ a U j = fun _ ↦ 0 := by
  rcases j with ij | (i | iba)
  · rfl
  · exact False.elim (hj (by simp [activityCoordinates]))
  · rfl

end
end MindFormal.ConceptPreparation
