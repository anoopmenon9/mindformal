/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Example.A1029AttentionTiming.ScheduleMind
import MindFormal.Run.A1029AttentionTiming.Margins
import MindFormal.Run.A1029AttentionTiming.Trace
import MindFormal.Run.WritingVariation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Paper 2, attention timing, (22)–(25) on the actual run of the construction. On the corridor
event where every activity innovation stays within `1/4` and every value innovation within `h_v`
through `H`: traces stay above the plateau, so every presence is exactly one with zero rate; the
values stay within `4h_v` of the reference (22) by the stable convolution (25); every content stays
aware; and IV selects the prescribed winner at every release, natively. -/

namespace MindFormal.A1029AttentionTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- The stable scalar convolution: `S = −c∫S + M` with `c ≥ 0` and `|M| ≤ m` gives `|S| ≤ 2m`. -/
theorem stable_bound {c m T : ℝ} (hc : 0 ≤ c) {S M : ℝ → ℝ} (hS : Continuous S)
    (hM : Continuous M) (heq : ∀ t ∈ Icc 0 T, S t = -c * (∫ u in (0 : ℝ)..t, S u) + M t)
    (hMb : ∀ t ∈ Icc 0 T, |M t| ≤ m) : ∀ t ∈ Icc 0 T, |S t| ≤ 2 * m := by
  intro t ht
  have hm : 0 ≤ m := (abs_nonneg _).trans (hMb t ht)
  have hlv := linear_variation (W0 := 0) ht.1 S M (fun _ ↦ c) (fun _ ↦ 0)
    intervalIntegrable_const intervalIntegrable_const hS hM (fun s hs ↦ by
      rw [heq s ⟨hs.1, hs.2.trans ht.2⟩, zero_add]
      congr 1
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext u; ring)
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_zero,
    intervalIntegral.integral_zero, zero_add] at hlv
  have hexp (s : ℝ) : Real.exp (s * c) * Real.exp (-(t * c)) = Real.exp (-(c * (t - s))) := by
    rw [← Real.exp_add]; ring_nf
  have hint : |∫ s in (0 : ℝ)..t, Real.exp (s * c) * c * M s| ≤
      ∫ s in (0 : ℝ)..t, Real.exp (s * c) * c * m := by
    refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
    apply intervalIntegral.integral_mono_on ht.1
    · exact ((by fun_prop : Continuous fun s ↦ Real.exp (s * c) * c).mul hM).abs
        |>.intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun s ↦ Real.exp (s * c) * c * m).intervalIntegrable _ _
    · intro s hs
      rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hc)]
      exact mul_le_mul_of_nonneg_left (hMb s ⟨hs.1, hs.2.trans ht.2⟩)
        (mul_nonneg (Real.exp_pos _).le hc)
  have hval : ∫ s in (0 : ℝ)..t, Real.exp (s * c) * c * m = m * (Real.exp (t * c) - 1) := by
    have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s ↦ m * Real.exp (s * c))
        (Real.exp (s * c) * c * m) s := by
      intro s _
      have := ((hasDerivAt_mul_const c : HasDerivAt (fun y : ℝ ↦ y * c) c s).exp).const_mul m
      convert this using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s ↦ Real.exp (s * c) * c * m).intervalIntegrable _ _)]
    simp only [zero_mul, Real.exp_zero]
    ring
  rw [hval] at hint
  rw [hlv]
  have hMt := hMb t ht
  have he1 : Real.exp (-(t * c)) * Real.exp (t * c) = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (-(t * c))
  have hle : Real.exp (-(t * c)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  rw [abs_le] at hint hMt ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hint.2 hpos.le,
    mul_le_mul_of_nonneg_left hint.1 hpos.le]

namespace Schedule

variable (S : Schedule)

theorem slope_one {x : ℝ} (hx : 1 ≤ x) : PageReductions.SmoothPresence.slope x = 0 := by
  unfold PageReductions.SmoothPresence.slope PageReductions.SmoothPresence.clip
  rw [max_eq_left (by linarith), min_eq_right hx]
  ring

theorem offset_sum : ∑ i : Fin (S.k + 2), S.offset i = 0 := by
  unfold offset count
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i ↦ (i : ℝ)) (S.k + 2)]
  have h : (∑ i ∈ Finset.range (S.k + 2), i) * 2 = (S.k + 2) * (S.k + 1) := by
    rw [Finset.sum_range_id_mul_two, show S.k + 2 - 1 = S.k + 1 by omega]
  have h' : (∑ i ∈ Finset.range (S.k + 2), (i : ℝ)) * 2 = ((S.k : ℝ) + 2) * ((S.k : ℝ) + 1) := by
    have := congrArg (Nat.cast (R := ℝ)) h
    push_cast at this
    linarith
  rw [nsmul_eq_mul]
  push_cast
  nlinarith

theorem refValue_zero (i : Fin (S.k + 2)) (d : Fin 2) (t : ℝ) :
    S.refValue i t d = S.refValue i 0 d + S.shift t := by
  have h0 : S.shift 0 = 0 := by simp [shift]
  fin_cases d <;> simp [refValue, h0]

theorem refValue_sum (d : Fin 2) (t : ℝ) :
    ∑ i, S.refValue i t d = S.count * (S.shift t - S.depth) := by
  have hc : ((S.k + 2 : ℕ) : ℝ) = S.count := by unfold count; push_cast; ring
  fin_cases d
  · simp only [refValue, Fin.zero_eta, Matrix.cons_val_zero]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, S.offset_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
    ring
  · simp only [refValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, S.offset_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
    ring

theorem shift_integral (t : ℝ) :
    S.shift t = ∫ s in (0 : ℝ)..t, S.learning * S.count * (S.depth - S.shift s) := by
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt S.shift
      (S.learning * S.count * (S.depth - S.shift s)) s := by
    intro s _
    have h1 : HasDerivAt (fun s ↦ -(S.count * S.learning) * s) (-(S.count * S.learning)) s := by
      simpa using (hasDerivAt_id s).const_mul (-(S.count * S.learning))
    have := (h1.exp.const_sub 1).const_mul S.depth
    have hs : S.shift s = S.depth * (1 - Real.exp (-(S.count * S.learning) * s)) := rfl
    convert this using 1
    · rfl
    · rw [hs]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by unfold shift; fun_prop :
    Continuous fun s ↦ S.learning * S.count * (S.depth - S.shift s)).intervalIntegrable _ _)]
  simp [shift]

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω (PageReductions.NativeBit.Coord (S.k + 2)))
  (hG : CompletedEquationGround G)

/-- The construction's run on one draw. -/
abbrev run (ω : Ω) : PhysicalGlobalData (S.k + 2) 2 Unit Unit :=
  (S.experiment G hG).data.toPhysicalNoiseData.globalData ω

theorem run_input (ω : Ω) (t : ℝ) : (S.run G hG ω).input t = 0 := by
  unfold PhysicalGlobalData.input
  simp only [PhysicalNoiseData.globalData]
  split_ifs <;> rfl

theorem run_start (ω : Ω) : (S.run G hG ω).state 0 = S.startState := by
  rw [physicalGlobal_state_zero]; rfl

theorem run_pause (ω : Ω) : (S.run G hG ω).pause true = S.ρ := by
  change (if true then S.ρ else 1) = S.ρ; rfl

/-- The traces stay above the plateau through `H`. -/
theorem trace_above (ω : Ω) (i : Fin (S.k + 2)) {t : ℝ} (ht : t ∈ Icc 0 S.horizon) :
    1 ≤ mindTrace ((S.run G hG ω).state t) i () := by
  have h := trace_window_lower (S.run G hG ω) i () (a := 0) le_rfl ht.1
  rw [zero_add] at h
  have h0 : mindTrace ((S.run G hG ω).state 0) i () = Real.exp S.horizon + 1 := by
    rw [run_start]; rfl
  have hr : (S.run G hG ω).data.rate () = 1 := rfl
  rw [h0, hr] at h
  have he : Real.exp (-1 * t) ≥ Real.exp (-S.horizon) := Real.exp_le_exp.mpr (by linarith [ht.2])
  have hmul : Real.exp S.horizon * Real.exp (-S.horizon) = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (-S.horizon)
  nlinarith

/-- On the plateau the presence is one and its rate zero. -/
theorem plateau (ω : Ω) (i : Fin (S.k + 2)) {t : ℝ} (ht : t ∈ Icc 0 S.horizon) :
    (S.run G hG ω).data.presence (mindTrace ((S.run G hG ω).state t) i) = 1 ∧
      assembledPresenceRate (S.run G hG ω).data ((S.run G hG ω).state t) i = 0 := by
  have h1 := S.trace_above G hG ω i ht
  have hnn : 0 ≤ mindTrace ((S.run G hG ω).state t) i := fun l ↦ by
    have := ((S.run G hG ω).realPath t).property.2 i l
    exact this
  constructor
  · exact PageReductions.SmoothPresence.scalar_saturated h1
  · unfold assembledPresenceRate
    apply Finset.sum_eq_zero
    intro l _
    have hd : (S.run G hG ω).data.presenceDerivative (mindTrace ((S.run G hG ω).state t) i) l =
        PageReductions.SmoothPresence.slope (mindTrace ((S.run G hG ω).state t) i ()) := by
      change canonicalPresenceGradient PageReductions.SmoothPresence.presence _ l = _
      unfold canonicalPresenceGradient
      rw [PageReductions.SmoothPresence.presence_fderiv _ hnn]
      simp
    rw [hd, slope_one h1]
    ring

end Schedule

end
end MindFormal.A1029AttentionTiming
