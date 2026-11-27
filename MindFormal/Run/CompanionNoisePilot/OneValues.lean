import MindFormal.Run.CompanionNoisePilot.OneFilter
import MindFormal.Tools.CompanionNoisePilot.Reference
import MindFormal.Run.NativeWriterKernel
import MindFormal.Tools.DampedVector
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory
open scoped NNReal

def oneValueLoss (G : PhysicalGlobalData 1 2 Unit Unit) (t : ℝ) : ℝ :=
  -(mindTrace (G.state t) 0 () *
    (mindActivity (G.state t) 0 - 2 * mindTrace (G.state t) 0 ()))

theorem oneValueLoss_continuous (G : PhysicalGlobalData 1 2 Unit Unit) :
    Continuous (oneValueLoss G) := by
  unfold oneValueLoss mindTrace mindActivity
  fun_prop

/-- Exact III variation on the native run, for its realized coefficient.
The bounded term is derived from the original raw value innovation. -/
theorem one_native_value_filter (G : PhysicalGlobalData 1 2 Unit Unit)
    {a m γ : ℝ}
    (hd : G.data = pilotData 0 a m γ (1 / 5) (by norm_num) (by norm_num))
    (hu : ∀ t, G.input t = 0)
    (hx : ∀ t ∈ Icc (0 : ℝ) 2,
      |mindActivity (G.state t) 0 - 3 / 5 * Real.exp (-t)| ≤ 1 / 500)
    (hr : ∀ t ∈ Icc (0 : ℝ) 2,
      |mindTrace (G.state t) 0 () - 3 / 5 * (1 + t) * Real.exp (-t)| ≤ 1 / 500)
    (hξ : ∀ t ∈ Icc (0 : ℝ) 2, ∀ h : Fin 2,
      |G.driver t.toNNReal (.inr (.inr (.inl (0, h, ()))))| ≤ 1 / 1000) :
    ∀ t ∈ Icc (0 : ℝ) 2, ∀ h : Fin 2,
      |mindValue (G.state t) 0 h () -
        doseRetention (oneValueLoss G) t * mindValue (G.state 0) 0 h ()| ≤ 1 / 500 := by
  intro t ht h
  let ξ : ℝ → ℝ := fun s ↦ G.driver s.toNNReal (.inr (.inr (.inl (0, h, ()))))
  have hξc : Continuous ξ := by unfold ξ; fun_prop
  have hv : Continuous (fun s ↦ mindValue (G.state s) 0 h ()) := by
    unfold mindValue; fun_prop
  have hμc := oneValueLoss_continuous G
  have he : ∀ s ∈ Icc 0 t, mindValue (G.state s) 0 h () =
      mindValue (G.state 0) 0 h () +
        (∫ u in (0 : ℝ)..s, (0 : ℝ) - oneValueLoss G u * mindValue (G.state u) 0 h ()) + ξ s := by
    intro s hs
    have hi := physicalGlobal_increment G (.inr (.inr (.inl (0, h, ())))) rfl le_rfl hs.1
    rw [Real.toNNReal_zero, G.driver_zero, Pi.zero_apply, sub_zero] at hi
    have hh : (∫ u in (0 : ℝ)..s,
        assembledDrift G.data (G.input u) (G.pulse u) (G.state u) (.inr (.inr (.inl (0, h, ()))))) =
        ∫ u in (0 : ℝ)..s, (0 : ℝ) - oneValueLoss G u * mindValue (G.state u) 0 h () := by
      apply intervalIntegral.integral_congr
      intro u _
      change assembledDrift G.data (G.input u) (G.pulse u) (G.state u)
        (.inr (.inr (.inl (0, h, ())))) = _
      rw [hd, hu, pilot_one_value]
      unfold oneValueLoss
      ring
    rw [hh] at hi
    change mindValue (G.state s) 0 h () - mindValue (G.state 0) 0 h () = _ at hi
    dsimp only [ξ]
    linarith
  have hf := linear_variation_kernel ht.1 (fun s ↦ mindValue (G.state s) 0 h ()) ξ
    (oneValueLoss G) (fun _ ↦ 0) (hμc.intervalIntegrable 0 t) intervalIntegrable_const hv hξc he
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at hf
  have hb := damped_noise_bound ht.1 (hμc.intervalIntegrable 0 t)
    (fun s hs ↦ (one_damping_bounds ⟨hs.1, hs.2.trans ht.2⟩
      (hx s ⟨hs.1, hs.2.trans ht.2⟩) (hr s ⟨hs.1, hs.2.trans ht.2⟩)).2.2.2.2.1)
    hξc.continuousOn (fun s hs ↦ by
      simpa only [Real.norm_eq_abs] using hξ s ⟨hs.1, hs.2.trans ht.2⟩ h)
  have hret : 0 < doseRetention (oneValueLoss G) t := Real.exp_pos _
  rw [hf]
  simp only [add_sub_cancel_left]
  have hn : (∫ s in (0 : ℝ)..t, (doseKernel (oneValueLoss G) t s * oneValueLoss G s) • ξ s) =
      ∫ s in (0 : ℝ)..t, doseKernel (oneValueLoss G) t s * oneValueLoss G s * ξ s := by
    simp only [smul_eq_mul]
  rw [hn, Real.norm_eq_abs] at hb
  nlinarith

/-- The same realized factor lies between the printed exponential floor
and one. Neither bound uses independence of this factor and its driver. -/
theorem one_native_value_retention (G : PhysicalGlobalData 1 2 Unit Unit)
    (hx : ∀ t ∈ Icc (0 : ℝ) 2,
      |mindActivity (G.state t) 0 - 3 / 5 * Real.exp (-t)| ≤ 1 / 500)
    (hr : ∀ t ∈ Icc (0 : ℝ) 2,
      |mindTrace (G.state t) 0 () - 3 / 5 * (1 + t) * Real.exp (-t)| ≤ 1 / 500) :
    ∀ t ∈ Icc (0 : ℝ) 2,
      Real.exp (-(11 / 10) * t) ≤ doseRetention (oneValueLoss G) t ∧
        doseRetention (oneValueLoss G) t ≤ 1 := by
  intro t ht
  have hμ (s : ℝ) (hs : s ∈ Icc 0 t) : 0 ≤ oneValueLoss G s ∧ oneValueLoss G s ≤ 11 / 10 := by
    exact (one_damping_bounds ⟨hs.1, hs.2.trans ht.2⟩
      (hx s ⟨hs.1, hs.2.trans ht.2⟩) (hr s ⟨hs.1, hs.2.trans ht.2⟩)).2.2.2.2
  have hi : (∫ s in (0 : ℝ)..t, oneValueLoss G s) ≤ 11 / 10 * t := by
    calc
      _ ≤ ∫ _s in (0 : ℝ)..t, (11 / 10 : ℝ) := intervalIntegral.integral_mono_on ht.1
        ((oneValueLoss_continuous G).intervalIntegrable 0 t) intervalIntegrable_const
        (fun s hs ↦ (hμ s hs).2)
      _ = _ := by simp; ring
  refine ⟨Real.exp_le_exp.mpr (by linarith), ?_⟩
  exact doseRetention_le_one ht.1 (fun s hs ↦ (hμ s hs).1)

end
end MindFormal.CompanionNoisePilot
