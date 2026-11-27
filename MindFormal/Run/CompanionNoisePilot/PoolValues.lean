import MindFormal.Run.CompanionNoisePilot.PoolCore
import MindFormal.Tools.CompanionNoisePilot.ValueMatrix
import MindFormal.Tools.CompanionNoisePilot.ValueBound
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- The complete native III integral equation, including both contents
and the actual D4 derivative. A maximum-norm Gronwall estimate charges
each original additive innovation before any value-dependent action. -/
theorem native_pool_values {G : PhysicalGlobalData 2 2 Unit Unit} {a : ℝ}
    (P : PoolSetup G a) (hξ : PoolTube G) (C : PoolCore G a) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ i h, |mindValue (G.state t) i h ()| < 13 / 1000 := by
  intro t ht i h
  let V : ℝ → Fin 2 → ℝ := fun s k ↦ mindValue (G.state s) k h ()
  let F : ℝ → Fin 2 → ℝ := fun s k ↦ mindTrace (G.state s) k () *
    ∑ j, (mindActivity (G.state s) j - 2 * mindTrace (G.state s) j ()) * V s j
  have hVc : Continuous V := by unfold V mindValue; fun_prop
  have hFc (k : Fin 2) : Continuous (fun s ↦ F s k) := by
    unfold F V mindTrace mindActivity mindValue
    fun_prop
  have he (s : ℝ) (hs : 0 ≤ s) (k : Fin 2) :
      V s k = (∫ u in (0 : ℝ)..s, F u k) +
        G.driver s.toNNReal (.inr (.inr (.inl (k,h,())))) := by
    have hi := physicalGlobal_increment G (.inr (.inr (.inl (k,h,())))) rfl le_rfl hs
    have hz : mindValue (G.state 0) k h () = 0 := by rw [P.start]; rfl
    change mindValue (G.state s) k h () - mindValue (G.state 0) k h () = _ at hi
    simpa only [P.data, P.input, pilot_value, hz, Real.toNNReal_zero, G.driver_zero,
      Pi.zero_apply, sub_zero, V, F] using hi
  have hb (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (k : Fin 2) :
      |F s k| ≤ 5 / 2 * ‖V s‖ :=
    pool_value_matrix_bound _ _ _ (C.activity s hs) (C.trace s hs)
      (C.receiver s hs) (C.receiver_trace s hs) k
  have hineq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖V s‖ ≤ 1 / 1000 + 5 / 2 * ∫ u in (0 : ℝ)..s, ‖V u‖ := by
    have hn : 0 ≤ ∫ u in (0 : ℝ)..s, ‖V u‖ :=
      intervalIntegral.integral_nonneg hs.1 (fun u _ ↦ norm_nonneg _)
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro k
    rw [Real.norm_eq_abs, he s hs.1 k]
    have hi := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun u ↦ F u k) hs.1
      (Filter.Eventually.of_forall fun u hu ↦
        (by simpa only [Real.norm_eq_abs] using hb u ⟨hu.1.le, hu.2.trans hs.2⟩ k))
      ((hVc.norm.const_mul (5 / 2)).intervalIntegrable 0 s)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hi
    exact (abs_add_le _ _).trans (by linarith [hξ.2.2 s hs k h])
  have hg := pathwise_integral_gronwall (H := 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 1000) (by norm_num : (0 : ℝ) ≤ 5 / 2)
    (fun s ↦ ‖V s‖) hVc.norm (fun _ _ ↦ norm_nonneg _) hineq
  have he : Real.exp (5 / 2 * t) < 13 :=
    (Real.exp_le_exp.mpr (by linarith [ht.2])).trans_lt exp_five_halves_lt_thirteen
  have hi : |V t i| ≤ ‖V t‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (V t) i
  exact hi.trans_lt ((hg t ht).trans_lt (by linarith))

end
end MindFormal.CompanionNoisePilot
