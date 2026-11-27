import MindFormal.Tools.ReflectedExit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option linter.style.header false

/-! The decay envelope of (C8): a continuous deviation bounded by its own
relaxed convolution with a contraction factor L < 1 decays at rate ν(1-L) to the
level (c+κ)/(1-L). -/

namespace MindFormal.A804CoPresentRepair
noncomputable section
open Set MeasureTheory

/-- The exact convolution of the envelope itself. -/
theorem envelope_convolution {ν L M0 B t : ℝ} :
    ν * ∫ w in (0 : ℝ)..t, Real.exp (-ν * (t - w)) *
        (L * (Real.exp (-ν * (1 - L) * w) * M0 + B)) =
      M0 * (Real.exp (-ν * (1 - L) * t) - Real.exp (-ν * t)) +
        L * B * (1 - Real.exp (-ν * t)) := by
  let G : ℝ → ℝ := fun w ↦ M0 * (Real.exp (-ν * t) * Real.exp (ν * L * w)) +
    L * B * Real.exp (-ν * (t - w))
  have hG (w : ℝ) : HasDerivAt G (ν * (Real.exp (-ν * (t - w)) *
      (L * (Real.exp (-ν * (1 - L) * w) * M0 + B)))) w := by
    have h1 : HasDerivAt (fun w ↦ Real.exp (ν * L * w)) (Real.exp (ν * L * w) * (ν * L)) w := by
      simpa using ((hasDerivAt_id w).const_mul (ν * L)).exp
    have h2 : HasDerivAt (fun w ↦ Real.exp (-ν * (t - w))) (Real.exp (-ν * (t - w)) * ν) w := by
      have := (((hasDerivAt_id w).const_sub t).const_mul (-ν)).exp
      simpa using this
    have h := ((h1.const_mul (Real.exp (-ν * t))).const_mul M0).add (h2.const_mul (L * B))
    convert h using 1
    have he : Real.exp (-ν * (t - w)) * Real.exp (-ν * (1 - L) * w) =
        Real.exp (-ν * t) * Real.exp (ν * L * w) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    linear_combination ν * L * M0 * he
  have hint : IntervalIntegrable (fun w ↦ ν * (Real.exp (-ν * (t - w)) *
      (L * (Real.exp (-ν * (1 - L) * w) * M0 + B)))) volume 0 t :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun w _ ↦ hG w) hint]
  simp only [G, mul_zero, Real.exp_zero, sub_zero, mul_one]
  have he : Real.exp (-ν * t) * Real.exp (ν * L * t) = Real.exp (-ν * (1 - L) * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [he, show -ν * (t - t) = 0 by ring, Real.exp_zero]
  ring

/-- (C8)'s envelope by first violation. -/
theorem decay_envelope {H ν L c κ M0 : ℝ} (hH : 0 ≤ H) (hν : 0 < ν) (hL0 : 0 ≤ L)
    (hL1 : L < 1) (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (M : C(HorizonTime H, ℝ)) (hstart : M ⟨0, le_rfl, hH⟩ ≤ M0)
    (hineq : ∀ t : HorizonTime H, M t ≤ Real.exp (-ν * t) * M0 +
      ν * (∫ w in (0 : ℝ)..t, Real.exp (-ν * (t - w)) * (L * M.IccExtend hH w + c)) + κ) :
    ∀ t : HorizonTime H, M t ≤ Real.exp (-ν * (1 - L) * t) * M0 + (c + κ) / (1 - L) := by
  set K := (c + κ) / (1 - L) with hKdef
  have h1L : 0 < 1 - L := by linarith
  have hK : 0 ≤ K := div_nonneg (by linarith) h1L.le
  have hKeq : L * K + c + κ = K := by
    rw [hKdef]; field_simp; ring
  intro t
  by_contra hcon
  rw [not_le] at hcon
  set ε := M t - (Real.exp (-ν * (1 - L) * t) * M0 + K) with hεdef
  have hε : 0 < ε := by linarith
  let Φ : C(HorizonTime H, ℝ) :=
    ⟨fun s ↦ Real.exp (-ν * (1 - L) * s) * M0 + K, by fun_prop⟩
  let p : C(HorizonTime H, Fin 1 → ℝ) :=
    ⟨fun s _ ↦ max (M s - Φ s) 0, by fun_prop⟩
  have hnorm (s : HorizonTime H) : ‖p s‖ = max (M s - Φ s) 0 := by
    change ‖(fun _ : Fin 1 ↦ max (M s - Φ s) 0)‖ = _
    rw [pi_norm_const, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  have hp0 : ‖p ⟨0, le_rfl, hH⟩‖ < ε := by
    rw [hnorm]
    have : M ⟨0, le_rfl, hH⟩ - Φ ⟨0, le_rfl, hH⟩ ≤ 0 := by
      change M _ - (Real.exp (-ν * (1 - L) * 0) * M0 + K) ≤ 0
      rw [mul_zero, Real.exp_zero, one_mul]; linarith
    rw [max_eq_right this]; exact hε
  obtain ⟨T, -, hT, hpre⟩ := continuousPath_first_exit hH p hp0
    ⟨t, by rw [hnorm]; exact le_max_of_le_left (by change ε ≤ M t - (_ + K); linarith)⟩
  rw [hnorm] at hT
  have hMT : M T = Φ T + ε := by
    rcases le_total (M T - Φ T) 0 with h | h
    · rw [max_eq_right h] at hT; linarith
    · rw [max_eq_left h] at hT; linarith
  have hbelow (s : HorizonTime H) (hs : s ≤ T) : M s ≤ Φ s + ε := by
    have := hpre s hs
    rw [hnorm] at this
    linarith [le_max_left (M s - Φ s) 0]
  have hT0 : (0 : ℝ) ≤ T := T.property.1
  have hineqT := hineq T
  have hmono : (∫ w in (0 : ℝ)..T, Real.exp (-ν * (T - w)) * (L * M.IccExtend hH w + c)) ≤
      ∫ w in (0 : ℝ)..T, Real.exp (-ν * (T - w)) *
        (L * (Real.exp (-ν * (1 - L) * w) * M0 + (K + ε)) + c) := by
    apply intervalIntegral.integral_mono_on hT0
    · exact ((by fun_prop : Continuous fun w ↦ Real.exp (-ν * (T - w))).mul
        (continuous_const.mul (M.IccExtend hH).continuous |>.add
          continuous_const)).intervalIntegrable _ _
    · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    · intro w hw
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have hwH : w ∈ Icc 0 H := ⟨hw.1, hw.2.trans T.property.2⟩
      have hb := hbelow ⟨w, hwH⟩ (by exact_mod_cast hw.2)
      have hext : M.IccExtend hH w = M ⟨w, hwH⟩ := Set.IccExtend_of_mem hH M hwH
      rw [hext]
      have : M ⟨w, hwH⟩ ≤ Real.exp (-ν * (1 - L) * w) * M0 + (K + ε) := by
        change M _ ≤ Real.exp (-ν * (1 - L) * w) * M0 + K + ε at hb; linarith
      nlinarith
  have hsplit : (∫ w in (0 : ℝ)..T, Real.exp (-ν * (T - w)) *
        (L * (Real.exp (-ν * (1 - L) * w) * M0 + (K + ε)) + c)) =
      (∫ w in (0 : ℝ)..T, Real.exp (-ν * (T - w)) *
        (L * (Real.exp (-ν * (1 - L) * w) * M0 + (K + ε)))) +
        c * ∫ w in (0 : ℝ)..T, Real.exp (-ν * (T - w)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1; funext w; ring
  have hexp : ν * ∫ w in (0 : ℝ)..T, Real.exp (-ν * (T - w)) = 1 - Real.exp (-ν * T) := by
    have hd (w : ℝ) : HasDerivAt (fun w ↦ Real.exp (-ν * (T - w)))
        (ν * Real.exp (-ν * (T - w))) w := by
      have := (((hasDerivAt_id w).const_sub (T : ℝ)).const_mul (-ν)).exp
      convert this using 1
      · simp only [id]
      · simp only [id]; ring
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun w _ ↦ hd w) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  have hconv := envelope_convolution (ν := ν) (L := L) (M0 := M0) (B := K + ε) (t := T)
  have hfinal : M T ≤ Real.exp (-ν * (1 - L) * T) * M0 + (L * (K + ε) + c) *
      (1 - Real.exp (-ν * T)) + κ := by
    calc M T ≤ Real.exp (-ν * T) * M0 + ν * (∫ w in (0 : ℝ)..T, Real.exp (-ν * (T - w)) *
          (L * M.IccExtend hH w + c)) + κ := hineqT
      _ ≤ Real.exp (-ν * T) * M0 + ν * (∫ w in (0 : ℝ)..T, Real.exp (-ν * (T - w)) *
          (L * (Real.exp (-ν * (1 - L) * w) * M0 + (K + ε)) + c)) + κ := by
        gcongr
      _ = _ := by
        rw [hsplit, mul_add, hconv, mul_left_comm, hexp]; ring
  have hq : 0 < Real.exp (-ν * T) := Real.exp_pos _
  have hq1 : Real.exp (-ν * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hcoef : 0 ≤ L * (K + ε) + c := by positivity
  have : (L * (K + ε) + c) * (1 - Real.exp (-ν * T)) ≤ L * (K + ε) + c := by
    nlinarith
  have hΦT : Φ T = Real.exp (-ν * (1 - L) * T) * M0 + K := rfl
  rw [hMT, hΦT] at hfinal
  nlinarith

end
end MindFormal.A804CoPresentRepair
