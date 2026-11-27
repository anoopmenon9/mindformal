import MindFormal.Example.AstraCarried.CalendarControl
import MindFormal.Example.AstraCarried.Pricing
set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
open CoholdingExample AccessibleOutcome CoholdingCertificate

variable {N : ℕ}

/-- Only activity controls carry energy; all original W/v sources remain. -/
def activityCoordinates (N : ℕ) : Finset (Sources N 1) :=
  Finset.univ.image (fun i : Fin N ↦ Sum.inr (Sum.inl i))

def calendarPath (H : ℝ≥0) (P : Parameters) (x : ℝ → Fin N → ℝ)
    (W : ℝ → RelationBank N) (hx : Continuous x) (hW : Continuous W) :
    C(HorizonTime H, CoholdingExample.State N) :=
  ⟨fun t ↦ calendarState P x W t,
    (calendarState_continuous P hx hW).comp continuous_subtype_val⟩

/-- The full nonactivity equation used below. Its bank premise is the
equation furnished by calendar_bank_exists, not a declared acquired bank. -/
theorem calendarForcing_integral_nonactivity (P : Parameters)
    {x : ℝ → Fin N → ℝ} {W : ℝ → RelationBank N}
    (U : Fin N → ℝ) (hx : Continuous x) (hW : Continuous W)
    {H X : ℝ} (hX : 0 ≤ X)
    (hxB : ∀ s ∈ Icc 0 H, ∀ i, x s i ∈ Icc 0 X) (hU : ∀ i, 0 ≤ U i)
    (hWeq : ∀ t ∈ Icc 0 H, W t = ∫ s in (0 : ℝ)..t,
      calendarRelation P x (calendarTrace P x) (fun _ ↦ U) s (W s))
    (c : CoordinateIndex (Fin N) 1 Unit Unit) (hc : ∀ i, c ≠ .inr (.inl i))
    {t : ℝ} (ht : t ∈ Icc 0 H) :
    (∫ s in (0 : ℝ)..t, calendarForcing P x W U s c) = calendarState P x W t c := by
  have hsub (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) t) : s ∈ Icc 0 H := by
    rw [uIcc_of_le ht.1] at hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  rcases c with ij | (i | (iba | il))
  · have hpoint (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) t) :
        calendarForcing P x W U s (.inl ij) =
          calendarRelation P x (calendarTrace P x) (fun _ ↦ U) s (W s) ij := by
      rw [calendarForcing_eq P 1 W U hx hX (hsub s hs) hxB hU]
      exact calendarState_relation P 1 x W U s ij
    rw [intervalIntegral.integral_congr hpoint]
    have hcI : IntervalIntegrable
        (fun s ↦ calendarRelation P x (calendarTrace P x) (fun _ ↦ U) s (W s)) volume 0 t :=
      (((calendarRelation_continuous P hx (calendarTrace_continuous P hx) continuous_const).comp
        (continuous_id.prodMk hW)).intervalIntegrable 0 t)
    have hproj := (ContinuousLinearMap.proj ij : RelationBank N →L[ℝ] ℝ).intervalIntegral_comp_comm
      hcI
    change (∫ s in (0 : ℝ)..t,
      calendarRelation P x (calendarTrace P x) (fun _ ↦ U) s (W s) ij) =
        (∫ s in (0 : ℝ)..t,
          calendarRelation P x (calendarTrace P x) (fun _ ↦ U) s (W s)) ij at hproj
    rw [hproj, ← hWeq t ht]
    rfl
  · exact False.elim (hc i rfl)
  · change (∫ s in (0 : ℝ)..t, calendarForcing P x W U s (.inr (.inr (.inl iba)))) = 0
    have hz (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) t) :
        calendarForcing P x W U s (.inr (.inr (.inl iba))) = 0 := by
      rw [calendarForcing_eq P 1 W U hx hX (hsub s hs) hxB hU]
      exact calendarState_value_drift P 1 x W U s iba.1 iba.2.1 iba.2.2
    rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
  · have hz (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) t) :
        calendarForcing P x W U s (.inr (.inr (.inr il))) =
          (P.rate : ℝ) * (x s il.1 - calendarTrace P x s il.1) := by
      rw [calendarForcing_eq P 1 W U hx hX (hsub s hs) hxB hU]
      simp only [assembledDrift, Sum.elim_inr, coefficients_rate,
        mindActivity, mindTrace, calendarState]
    rw [intervalIntegral.integral_congr hz, ← calendarTrace_integral P hx il.1 t]
    rfl

variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 1000000 in
-- Compare the complete original-source vector integral coordinate by coordinate.
/-- The complete reference innovation is activity-only for a bank
constructed by full II and a trace constructed by D4. The original source
dimensions for relation and value remain in the stochastic tube. -/
theorem calendarPath_innovation (H : ℝ≥0) (P : Parameters) {e X : ℝ}
    (he : 0 < e) (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G)
    {x : ℝ → Fin N → ℝ} {W : ℝ → RelationBank N}
    (U : Fin N → ℝ) (C : Calendar N)
    (hC : ∀ t ∈ Icc (0 : ℝ) H, C.input t = U)
    (hx : Continuous x) (hW : Continuous W)
    (hx₀ : x 0 = 0) (hX : 0 ≤ X)
    (hxB : ∀ s ∈ Icc (0 : ℝ) H, ∀ i, x s i ∈ Icc 0 X) (hU : ∀ i, 0 ≤ U i)
    (hWeq : ∀ t ∈ Icc (0 : ℝ) H, W t = ∫ s in (0 : ℝ)..t,
      calendarRelation P x (calendarTrace P x) (fun _ ↦ U) s (W s))
    (t : HorizonTime H) :
    referenceInnovation (C.setting (n := 1) (by omega) P e he G hG H).deterministic
      (calendarPath H P x W hx hW)
      (fun t ↦ calendarState_physical P W hx hX t.property hxB) t =
        noisyInclusion (fun j ↦ calendarRawControl P x W U j t) := by
  let K := C.setting (n := 1) (by omega) P e he G hG H
  let y := calendarPath H P x W hx hW
  have hp (t : HorizonTime H) : PhysicalMindState (y t) :=
    calendarState_physical P W hx hX t.property hxB
  have hq := quietForcing_integrable K.deterministic y hp
  have hsub : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc 0 (H : ℝ) := by
    rw [uIcc_of_le t.property.1, uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc le_rfl t.property.2
  have hi (c : CoordinateIndex (Fin N) 1 Unit Unit) :
      (∫ s in (0 : ℝ)..(t : ℝ), quietForcing K.deterministic y s) c =
        ∫ s in (0 : ℝ)..(t : ℝ), calendarForcing P x W U s c := by
    have hproj :=
      (ContinuousLinearMap.proj c : CoholdingExample.State N →L[ℝ] ℝ).intervalIntegral_comp_comm
      (hq.mono_set hsub)
    change (∫ s in (0 : ℝ)..(t : ℝ), quietForcing K.deterministic y s c) =
      (∫ s in (0 : ℝ)..(t : ℝ), quietForcing K.deterministic y s) c at hproj
    rw [← hproj]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.property.1] at hs
    have hsH : s ∈ Icc (0 : ℝ) H := ⟨hs.1, hs.2.trans t.property.2⟩
    change assembledDrift (coefficients N P e) (C.input (max s 0)) 0
      (y.IccExtend H.coe_nonneg s) c = _
    rw [max_eq_left hsH.1, hC s hsH]
    rw [show y.IccExtend H.coe_nonneg s = y ⟨s, hsH⟩ from
      Set.IccExtend_val H.coe_nonneg y ⟨s, hsH⟩]
    exact congrFun (calendarForcing_eq P e W U hx hX hsH hxB hU).symm c
  ext c
  change (calendarState P x W t - 0 -
    (∫ s in (0 : ℝ)..(t : ℝ), quietForcing K.deterministic y s)) c = _
  simp only [Pi.sub_apply, sub_zero]
  rw [hi]
  rcases c with ij | (i | (iba | il))
  · rw [calendarForcing_integral_nonactivity P U hx hW hX hxB hU hWeq
      (.inl ij) (by simp) t.property, sub_self]
    rfl
  · change x t i - (∫ s in (0 : ℝ)..(t : ℝ), calendarForcing P x W U s (.inr (.inl i))) =
      calendarActivityControl P x W U i t
    simp [calendarActivityControl, hx₀]
  · rw [calendarForcing_integral_nonactivity P U hx hW hX hxB hU hWeq
      (.inr (.inr (.inl iba))) (by simp) t.property, sub_self]
    rfl
  · rw [calendarForcing_integral_nonactivity P U hx hW hX hxB hU hWeq
      (.inr (.inr (.inr il))) (by simp) t.property, sub_self]
    rfl

theorem calendarRawControl_nonactivity (P : Parameters) (x : ℝ → Fin N → ℝ)
    (W : ℝ → RelationBank N) (U : Fin N → ℝ) (j : Sources N 1)
    (hj : j ∉ activityCoordinates N) : calendarRawControl P x W U j = fun _ ↦ 0 := by
  rcases j with ij | (i | iba)
  · rfl
  · exact False.elim (hj (by simp [activityCoordinates]))
  · rfl

end
end MindFormal.AstraCarried
