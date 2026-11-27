import MindFormal.Run.A678NativeEncounter.NativeContrast

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678NativeEncounter
noncomputable section
open Set MeasureTheory CountableContinuationRepair
open scoped NNReal

variable {N n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ]

private theorem translated_time (S : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    (t + S).toNNReal = t.toNNReal + S := by
  ext
  simp only [NNReal.coe_add, Real.coe_toNNReal _ ht,
    Real.coe_toNNReal _ (add_nonneg ht S.coe_nonneg)]

/-- Restriction of the same physical path after a deterministic cut. This
does not restart its Brownian ground, world, clocks, or learned state. -/
def shiftPath (G : SharpPath N n V Λ) (S : ℝ≥0) : SharpPath N n V Λ where
  data := G.data
  state := ⟨fun t ↦ G.state (t + S), by fun_prop⟩
  input t := G.input (t + S)
  pulse t := G.pulse (t + S)
  driver t := G.driver (t + S) - G.driver S
  realPush := ⟨fun t i ↦ G.realPush (t + S) i - G.realPush S i, by fun_prop⟩
  physical t := G.physical (t + S)
  rate_nonneg := G.rate_nonneg
  input_nonneg t := G.input_nonneg (t + S)
  pulse_mem t j := G.pulse_mem (t + S) j
  driver_zero := by simp
  driver_trace := by
    intro t i l
    change G.driver (t + S) (.inr (.inr (.inr (i, l)))) -
      G.driver S (.inr (.inr (.inr (i, l)))) = 0
    change mindTrace (G.driver (t + S)) i l - mindTrace (G.driver S) i l = 0
    rw [G.driver_trace, G.driver_trace, sub_self]
  drift_integrable := by
    intro j a b ha hab
    have h := (G.drift_integrable j (a := a + S) (b := b + S)
      (add_nonneg ha S.coe_nonneg) (by linarith)).comp_add_right (S : ℝ)
    simpa only [add_sub_cancel_right, ContinuousMap.coe_mk] using h
  increment := by
    intro j hj a b ha hab
    have h := G.increment j hj (a := a + S) (b := b + S)
      (add_nonneg ha S.coe_nonneg) (by linarith)
    rw [translated_time S ha, translated_time S (ha.trans hab)] at h
    rw [← intervalIntegral.integral_comp_add_right _ (S : ℝ)] at h
    change _ = _ + ((G.driver (b.toNNReal + S) j - G.driver S j) -
      (G.driver (a.toNNReal + S) j - G.driver S j))
    simp only [ContinuousMap.coe_mk]
    linarith
  activity_increment_raw := by
    intro i a b ha hab
    have h := G.activity_increment_raw i (a := a + S) (b := b + S)
      (add_nonneg ha S.coe_nonneg) (by linarith)
    rw [translated_time S ha, translated_time S (ha.trans hab)] at h
    rw [← intervalIntegral.integral_comp_add_right _ (S : ℝ)] at h
    change _ = _ + ((G.driver (b.toNNReal + S) (.inr (.inl i)) -
      G.driver S (.inr (.inl i))) - (G.driver (a.toNNReal + S) (.inr (.inl i)) -
        G.driver S (.inr (.inl i)))) +
      ((G.realPush (b + S) i - G.realPush S i) -
        (G.realPush (a + S) i - G.realPush S i))
    simp only [ContinuousMap.coe_mk]
    linarith
  reflection_field := by
    intro i
    refine ⟨by simp, (by fun_prop : Continuous (fun t : ℝ ↦
      G.realPush (t + S) i - G.realPush S i)).continuousOn, ?_, ?_⟩
    · intro a ha b _ hab
      change 0 ≤ a at ha
      exact sub_le_sub_right ((G.reflection_field i).2.2.1
        (add_nonneg ha S.coe_nonneg) (by change 0 ≤ b + S; linarith)
        (by linarith)) _
    · intro a b ha hab hp
      have he := (G.reflection_field i).2.2.2 (a + S) (b + S)
        (add_nonneg ha S.coe_nonneg) (by linarith) (by
          intro t ht
          have hk := hp (t - S) ⟨by linarith [ht.1], by linarith [ht.2]⟩
          change 0 < mindActivity (G.state ((t - S) + S)) i at hk
          simpa only [sub_add_cancel] using hk)
      exact congrArg (fun x ↦ x - G.realPush S i) he

end
end MindFormal.A678NativeEncounter
