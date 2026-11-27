import MindFormal.Run.CompanionNoisePilot.OnePair
import MindFormal.Run.CompanionNoisePilot.OneRecords
import MindFormal.Tools.CompanionNoisePilot.MarkKernel
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory
open scoped NNReal

def oneWriteLoss (G : PhysicalGlobalData 1 2 Unit Unit) (m t : ℝ) : ℝ :=
  m / 2 * mindActivity (G.state t) 0 * (mindTrace (G.state t) 0 () + 1)

def onePulseForcing (G : PhysicalGlobalData 1 2 Unit Unit) (a m : ℝ) (t : ℝ) : ℝ :=
  (Iio (1 : ℝ)).indicator (fun s ↦ m * a / 2 * mindTrace (G.state s) 0 ()) t

theorem oneWriteLoss_continuous (G : PhysicalGlobalData 1 2 Unit Unit) (m : ℝ) :
    Continuous (oneWriteLoss G m) := by
  unfold oneWriteLoss mindTrace mindActivity
  fun_prop

theorem onePulseForcing_integrable (G : PhysicalGlobalData 1 2 Unit Unit) (a m t : ℝ) :
    IntervalIntegrable (onePulseForcing G a m) volume 0 t := by
  have hc : Continuous (fun s ↦ m * a / 2 * mindTrace (G.state s) 0 ()) := by
    unfold mindTrace; fun_prop
  exact ⟨(hc.intervalIntegrable 0 t).1.indicator measurableSet_Iio,
    (hc.intervalIntegrable 0 t).2.indicator measurableSet_Iio⟩

variable {G Q : PhysicalGlobalData 1 2 Unit Unit} {a m γ : ℝ}

/-- Subtraction of the complete two-term II equations on the derived
native histories gives (17)'s exact transported pulse. The paired original
relation innovations cancel; no writer or pulse is set by hand. -/
theorem one_native_mark_identity (P : OneSetup G a m γ) (R : OneSetup Q a m γ)
    (hG : OneTube G) (hQ : OneTube Q)
    (hsharedX : ∀ t ∈ Icc (0 : ℝ) 2,
      G.driver t.toNNReal (.inr (.inl 0)) = Q.driver t.toNNReal (.inr (.inl 0)))
    (hsharedW : ∀ t ∈ Icc (0 : ℝ) 2,
      G.driver t.toNNReal (.inl (0, 0)) = Q.driver t.toNNReal (.inl (0, 0)))
    (hp : mindValue (G.state 0) 0 0 () = 0)
    (hn : mindValue (G.state 0) 0 1 () = 0)
    (hqp : mindValue (Q.state 0) 0 0 () = -1 / 5)
    (hqn : mindValue (Q.state 0) 0 1 () = 0) :
    mindRelation (G.state 2) 0 0 - mindRelation (Q.state 2) 0 0 =
      m * a / 2 * ∫ s in (0 : ℝ)..1,
        mindTrace (G.state s) 0 () * doseKernel (oneWriteLoss G m) 2 s := by
  let w : ℝ → ℝ := fun t ↦ mindRelation (G.state t) 0 0 - mindRelation (Q.state t) 0 0
  have hwc : Continuous w := by unfold w mindRelation; fun_prop
  have hpair := one_native_pair_equal P R hG hQ hsharedX
  have hfocus := P.focused_records hG hp hn
  have hquiet := R.quiet_records hQ hqp hqn
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
      assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (0, 0)) -
        assembledDrift Q.data (Q.input t) (Q.pulse t) (Q.state t) (.inl (0, 0)) =
          onePulseForcing G a m t - oneWriteLoss G m t * w t := by
    rw [P.data, P.input, pilot_one_relation, R.data, R.input, pilot_one_relation,
      ← (hpair t ht).1, ← (hpair t ht).2, hfocus.2.2 t ht, hquiet.2 t ht]
    by_cases h : t < 1 <;> simp [onePulseForcing, oneWriteLoss, w, h] <;> ring
  have he : ∀ t ∈ Icc (0 : ℝ) 2, w t = (0 : ℝ) +
      (∫ s in (0 : ℝ)..t, onePulseForcing G a m s - oneWriteLoss G m s * w s) +
        (fun _ ↦ (0 : ℝ)) t := by
    intro t ht
    have hgi := physicalGlobal_increment G (.inl (0, 0)) rfl le_rfl ht.1
    have hqi := physicalGlobal_increment Q (.inl (0, 0)) rfl le_rfl ht.1
    rw [Real.toNNReal_zero, G.driver_zero, Pi.zero_apply, sub_zero] at hgi
    rw [Real.toNNReal_zero, Q.driver_zero, Pi.zero_apply, sub_zero, ← hsharedW t ht] at hqi
    change mindRelation (G.state t) 0 0 - mindRelation (G.state 0) 0 0 = _ at hgi
    change mindRelation (Q.state t) 0 0 - mindRelation (Q.state 0) 0 0 = _ at hqi
    rw [P.relation, sub_zero] at hgi
    rw [R.relation, sub_zero] at hqi
    have hi : (∫ s in (0 : ℝ)..t,
        onePulseForcing G a m s - oneWriteLoss G m s * w s) =
        (∫ s in (0 : ℝ)..t,
          assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (0, 0))) -
        ∫ s in (0 : ℝ)..t,
          assembledDrift Q.data (Q.input s) (Q.pulse s) (Q.state s) (.inl (0, 0)) := by
      rw [← intervalIntegral.integral_sub
        (physicalGlobal_drift_coordinate_integrable G _ le_rfl ht.1)
        (physicalGlobal_drift_coordinate_integrable Q _ le_rfl ht.1)]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact (hd s ⟨hs.1, hs.2.trans ht.2⟩).symm
    simp only [zero_add, add_zero]
    rw [hi]
    dsimp only [w]
    linarith
  have hf := linear_variation_kernel (by norm_num : (0 : ℝ) ≤ 2) w (fun _ ↦ 0)
    (oneWriteLoss G m) (onePulseForcing G a m)
    ((oneWriteLoss_continuous G m).intervalIntegrable 0 2)
    (onePulseForcing_integrable G a m 2) hwc continuous_const he
  simp only [mul_zero, intervalIntegral.integral_zero, sub_zero, add_zero, zero_add] at hf
  change mindRelation (G.state 2) 0 0 - mindRelation (Q.state 2) 0 0 = _ at hf
  rw [hf]
  have hind : (fun s ↦ doseKernel (oneWriteLoss G m) 2 s * onePulseForcing G a m s) =
      (Iio (1 : ℝ)).indicator (fun s ↦ doseKernel (oneWriteLoss G m) 2 s *
        (m * a / 2 * mindTrace (G.state s) 0 ())) := by
    funext s
    by_cases h : s < 1 <;> simp [onePulseForcing, h]
  rw [hind, pulse_integral, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  ring

end
end MindFormal.CompanionNoisePilot
