import MindFormal.Run.A630TwoRaces.FiniteEstimate
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

theorem rawMode_zero_of_no_first (a : A) (H : ℝ≥0) (ω : Ω)
    (hr : r.release a ω true = 0) (hrem : ∀ i, r.pulseRemaining a ω i = 0)
    (hn : (firstSearch r H ω a true hr).event = none) {t : ℝ≥0} (ht : t ≤ H) :
    r.rawMode t ω a = 0 := by
  have h0 : ((r.nativeSchedule H ω a true).search 0).event = none := by
    change (r.nativeSearch H ω a true 0).event = none
    rwa [← firstSearch_event r H ω a true hr]
  have hall (k : ℕ) : ((r.nativeSchedule H ω a true).search k).event = none := by
    induction k with
    | zero => exact h0
    | succ k ih => exact (r.nativeSchedule H ω a true).terminal k ih
  have hslots (k : ℕ) : (r.records H ω a true).val.val k = emptyActionSlot (Fin (N a)) := by
    rw [r.native_record_slot H ω a true k]
    change (match ((r.nativeSchedule H ω a true).search k).event with
      | none => emptyActionSlot (Fin (N a)) | some p => (p.1, Sum.inl p.2)) = _
    rw [hall]
  rw [r.rawMode_horizon ht ω]
  funext i
  have hhist : ¬ ∃ k, ((r.records H ω a true).val.val k).2 = Sum.inl i ∧
      ((r.records H ω a true).val.val k).1 ≤ (t : ℝ) ∧
      (t : ℝ) < ((r.records H ω a true).val.val k).1 + (r.member a).pause true := by
    rintro ⟨k, hk, _⟩
    rw [hslots k] at hk
    cases hk
  simp only [residualPulse, hrem i, NNReal.coe_zero, not_lt.mpr t.coe_nonneg,
    ite_false, historyPulse, hhist, max_self, Pi.zero_apply]

theorem rawMode_zero_before_first (a : A) (ω : Ω)
    (hr : r.release a ω true = 0) (hrem : ∀ i, r.pulseRemaining a ω i = 0)
    (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) < firstQualification r a true ω) :
    r.rawMode t ω a = 0 := by
  have hn : (firstSearch r t ω a true hr).event = none := by
    cases he : (firstSearch r t ω a true hr).event with
    | none => rfl
    | some p =>
      have hp := (firstSearch r t ω a true hr).attained p.1 p.2 he
      have hle := (firstQualification_native_le r a true t ω hr le_rfl).mpr
        (show firstTime (firstSearch r t ω a true hr) ≤ ((t : ℝ) : WithTop ℝ) by
          simpa only [firstTime, he, WithTop.coe_le_coe] using hp.2.1)
      exact False.elim (ht.not_ge hle)
  exact rawMode_zero_of_no_first r a t ω hr hrem hn le_rfl

variable [IsProbabilityMeasure μ] {B : J → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}

/-- The pulse begins at the native focus, but its accumulated convolution
is still zero at that endpoint. Equality at the first focus therefore
needs no assigned pulse or ignored endpoint in the physical trajectory. -/
theorem directPulse_zero_until_first {a : A} {ω : Ω} (R : SharpRealization E a ω)
    (hr : E.observed.release a ω true = 0)
    (hrem : ∀ i, E.observed.pulseRemaining a ω i = 0)
    (T : ℝ≥0) (hT : (T : WithTop ℝ≥0) ≤ firstQualification E.observed a true ω)
    (t : ℝ≥0) (ht : t ≤ T) (i : Fin (N a)) :
    directPulse R.path (unfocusedTarget R.path) i t = 0 := by
  have hzero : (∫ s in (0 : ℝ)..(t : ℝ),
      Real.exp (R.path.data.activity.ν * s) *
        (R.path.target i s - unfocusedTarget R.path i s)) = 0 := by
    calc _ = ∫ _s in (0 : ℝ)..(t : ℝ), (0 : ℝ) := by
          apply intervalIntegral.integral_congr_Ioo_of_le t.coe_nonneg
          intro s hs
          have hsT : s.toNNReal < T := by
            apply NNReal.coe_lt_coe.mp
            rw [Real.coe_toNNReal s hs.1.le]
            exact hs.2.trans_le (show (t : ℝ) ≤ T from ht)
          have hm : R.path.pulse s = 0 := by
            rw [R.mode]
            exact rawMode_zero_before_first E.observed a ω hr hrem _
              ((WithTop.coe_lt_coe.mpr hsT).trans_le hT)
          simp only [SharpPath.target, unfocusedTarget, hm, sub_self, mul_zero]
        _ = 0 := by simp
  simp only [directPulse, expConv, Pi.sub_apply, hzero, mul_zero, zero_add]

end
end MindFormal.A630TwoRaces
