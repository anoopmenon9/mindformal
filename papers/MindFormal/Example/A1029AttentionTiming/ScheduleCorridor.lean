/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Example.A1029AttentionTiming.ScheduleRun
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Paper 2, attention timing, (25)–(26), pathwise: on the corridor event the actual values stay
within `4h_v` of (22), every score is within `8L_Y h_v` of its datum, every content is aware, and IV
selects the prescribed winner at every release `mρ`, `m ≤ ms`. -/

namespace MindFormal.A1029AttentionTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal

namespace Schedule

variable (S : Schedule) {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω (PageReductions.NativeBit.Coord (S.k + 2)))
  (hG : CompletedEquationGround G)

/-- The value element `v_{i,d}` on the run. -/
def vv (ω : Ω) (i : Fin (S.k + 2)) (d : Fin 2) (t : ℝ) : ℝ :=
  mindValue ((S.run G hG ω).state t) i d ()

/-- Its raw innovation. -/
def vξ (ω : Ω) (i : Fin (S.k + 2)) (d : Fin 2) (t : ℝ) : ℝ :=
  (S.run G hG ω).driver t.toNNReal (.inr (.inr (.inl (i, d, ()))))

/-- The corridor half-width for the value innovations, `h_v = 1/(64 L_Y)`. -/
def hv : ℝ := 1 / (64 * S.lip)

theorem hv_pos : 0 < S.hv := by unfold hv lip; have := readConst_pos S.point S.score; positivity

theorem vv_continuous (ω : Ω) (i : Fin (S.k + 2)) (d : Fin 2) : Continuous (S.vv G hG ω i d) := by
  unfold vv
  change Continuous fun t ↦ (S.run G hG ω).state t (.inr (.inr (.inl (i, d, ()))))
  exact (continuous_apply _).comp (S.run G hG ω).state.continuous

theorem vξ_continuous (ω : Ω) (i : Fin (S.k + 2)) (d : Fin 2) : Continuous (S.vξ G hG ω i d) :=
  (continuous_apply _).comp ((S.run G hG ω).driver.continuous.comp continuous_real_toNNReal)

/-- III on the plateau, zero world: `v̇_{i,d} = −η Σ_j v_{j,d}`. -/
theorem value_drift (ω : Ω) (i : Fin (S.k + 2)) (d : Fin 2) {s : ℝ}
    (hs : s ∈ Icc 0 S.horizon) :
    assembledDrift (S.run G hG ω).data ((S.run G hG ω).input s) ((S.run G hG ω).pulse s)
      ((S.run G hG ω).state s) (.inr (.inr (.inl (i, d, ())))) =
      -S.learning * ∑ j, S.vv G hG ω j d s := by
  have hp := fun j ↦ S.plateau G hG ω j hs
  have hreward : (S.run G hG ω).data.reward ((S.run G hG ω).input s) d = 0 := rfl
  have hresp : ∀ δ, (S.run G hG ω).data.response δ = δ := fun _ ↦ rfl
  have heta : (S.run G hG ω).data.η d = S.learning := rfl
  have htau : (S.run G hG ω).data.τ () = 1 := rfl
  simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, hresp, assembledResidual, hreward,
    zero_add, heta, htau, div_one]
  rw [Finset.sum_congr rfl fun j _ ↦ by rw [(hp j).1, (hp j).2], (hp i).1]
  simp only [vv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The value equation on `[0, H]`. -/
theorem value_eq (ω : Ω) (i : Fin (S.k + 2)) (d : Fin 2) {t : ℝ} (ht : t ∈ Icc 0 S.horizon) :
    S.vv G hG ω i d t = S.vv G hG ω i d 0 -
      S.learning * (∫ s in (0 : ℝ)..t, ∑ j, S.vv G hG ω j d s) + S.vξ G hG ω i d t := by
  have he := physicalGlobal_coordinate_equation (S.run G hG ω) t ht.1
    (.inr (.inr (.inl (i, d, ()))))
  simp only [add_zero] at he
  have hint : (∫ s in (0 : ℝ)..t, assembledDrift (S.run G hG ω).data ((S.run G hG ω).input s)
      ((S.run G hG ω).pulse s) ((S.run G hG ω).state s) (.inr (.inr (.inl (i, d, ()))))) =
      ∫ s in (0 : ℝ)..t, -S.learning * ∑ j, S.vv G hG ω j d s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact S.value_drift G hG ω i d ⟨hs.1, hs.2.trans ht.2⟩
  rw [hint, intervalIntegral.integral_const_mul] at he
  have h1 : S.vv G hG ω i d t = (S.run G hG ω).state t (.inr (.inr (.inl (i, d, ())))) := rfl
  have h0 : S.vv G hG ω i d 0 = (S.run G hG ω).state 0 (.inr (.inr (.inl (i, d, ())))) := rfl
  have hξ : S.vξ G hG ω i d t =
      (S.run G hG ω).driver t.toNNReal (.inr (.inr (.inl (i, d, ())))) := rfl
  rw [h1, h0, hξ, he]
  ring

/-- The value error from the reference (22). -/
def err (ω : Ω) (i : Fin (S.k + 2)) (d : Fin 2) (t : ℝ) : ℝ :=
  S.vv G hG ω i d t - S.refValue i t d

theorem vv_zero (ω : Ω) (i : Fin (S.k + 2)) (d : Fin 2) :
    S.vv G hG ω i d 0 = S.refValue i 0 d := by
  unfold vv
  rw [run_start]
  rfl

theorem err_continuous (ω : Ω) (i : Fin (S.k + 2)) (d : Fin 2) :
    Continuous (S.err G hG ω i d) := by
  unfold err
  refine (S.vv_continuous G hG ω i d).sub ?_
  have hc : Continuous S.shift := by unfold shift; fun_prop
  have : (fun t ↦ S.refValue i t d) = fun t ↦ S.refValue i 0 d + S.shift t :=
    funext fun t ↦ S.refValue_zero i d t
  rw [this]
  exact continuous_const.add hc

/-- (25): `E_{i,d} = −η ∫ Σ_j E_{j,d} + ξ_{i,d}`. -/
theorem err_eq (ω : Ω) (i : Fin (S.k + 2)) (d : Fin 2) {t : ℝ} (ht : t ∈ Icc 0 S.horizon) :
    S.err G hG ω i d t =
      -S.learning * (∫ s in (0 : ℝ)..t, ∑ j, S.err G hG ω j d s) + S.vξ G hG ω i d t := by
  have hv := S.value_eq G hG ω i d ht
  have hsum (s : ℝ) : ∑ j, S.vv G hG ω j d s =
      ∑ j, S.err G hG ω j d s + S.count * (S.shift s - S.depth) := by
    rw [← S.refValue_sum d s, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold err; ring
  have hc : Continuous S.shift := by unfold shift; fun_prop
  have hEc : Continuous fun s ↦ ∑ j, S.err G hG ω j d s :=
    continuous_finsetSum _ fun j _ ↦ S.err_continuous G hG ω j d
  have hI2 : IntervalIntegrable (fun s ↦ S.count * (S.shift s - S.depth)) volume 0 t :=
    ((continuous_const.mul (hc.sub continuous_const) :
      Continuous fun s ↦ S.count * (S.shift s - S.depth))).intervalIntegrable _ _
  have hint : (∫ s in (0 : ℝ)..t, ∑ j, S.vv G hG ω j d s) =
      (∫ s in (0 : ℝ)..t, ∑ j, S.err G hG ω j d s) +
        ∫ s in (0 : ℝ)..t, S.count * (S.shift s - S.depth) := by
    rw [← intervalIntegral.integral_add (hEc.intervalIntegrable _ _) hI2]
    exact intervalIntegral.integral_congr fun s _ ↦ hsum s
  have hz := S.shift_integral t
  have hz' : S.learning * ∫ s in (0 : ℝ)..t, S.count * (S.shift s - S.depth) = -S.shift t := by
    rw [hz, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    congr 1; funext s; ring
  have h0 := S.vv_zero G hG ω i d
  have hr := S.refValue_zero i d t
  rw [show S.err G hG ω i d t = S.vv G hG ω i d t - S.refValue i t d from rfl, hv, hint, h0, hr]
  have hexp : S.learning * ((∫ s in (0 : ℝ)..t, ∑ j, S.err G hG ω j d s) +
      ∫ s in (0 : ℝ)..t, S.count * (S.shift s - S.depth)) =
      S.learning * (∫ s in (0 : ℝ)..t, ∑ j, S.err G hG ω j d s) +
        S.learning * ∫ s in (0 : ℝ)..t, S.count * (S.shift s - S.depth) := by ring
  rw [hexp, hz']
  ring

/-- **(25), the error bound.** On the corridor every value element stays within `4h_v` of (22). -/
theorem err_bound (ω : Ω) {h : ℝ}
    (hξ : ∀ i d, ∀ r ∈ Icc 0 S.horizon, |S.vξ G hG ω i d r| ≤ h) (i : Fin (S.k + 2)) (d : Fin 2)
    {t : ℝ} (ht : t ∈ Icc 0 S.horizon) : |S.err G hG ω i d t| ≤ 4 * h := by
  have hh : 0 ≤ h := (abs_nonneg _).trans (hξ i d 0 ⟨le_rfl, S.horizon_pos.le⟩)
  have hN : 0 < S.count := by linarith [S.count_ge]
  set SE : ℝ → ℝ := fun s ↦ ∑ j, S.err G hG ω j d s
  set M : ℝ → ℝ := fun s ↦ ∑ j, S.vξ G hG ω j d s
  have hSEc : Continuous SE := continuous_finsetSum _ fun j _ ↦ S.err_continuous G hG ω j d
  have hMc : Continuous M := continuous_finsetSum _ fun j _ ↦ S.vξ_continuous G hG ω j d
  have hcard : ((Finset.univ : Finset (Fin (S.k + 2))).card : ℝ) = S.count := by
    rw [Finset.card_univ, Fintype.card_fin]; unfold count; push_cast; ring
  have hSE (s : ℝ) (hs : s ∈ Icc 0 S.horizon) :
      SE s = -(S.count * S.learning) * (∫ u in (0 : ℝ)..s, SE u) + M s := by
    simp only [SE, M]
    rw [Finset.sum_congr rfl fun j _ ↦ S.err_eq G hG ω j d hs, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  have hMb (s : ℝ) (hs : s ∈ Icc 0 S.horizon) : |M s| ≤ S.count * h := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |S.vξ G hG ω j d s| ≤ ∑ _j : Fin (S.k + 2), h :=
          Finset.sum_le_sum fun j _ ↦ hξ j d s hs
      _ = S.count * h := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hstab := stable_bound (by have := S.learning_pos; positivity) hSEc hMc hSE hMb t ht
  have hrel : S.learning * (∫ u in (0 : ℝ)..t, SE u) = (M t - SE t) / S.count := by
    rw [hSE t ht]; field_simp; ring
  have hE := S.err_eq G hG ω i d ht
  rw [show (∫ s in (0 : ℝ)..t, ∑ j, S.err G hG ω j d s) = ∫ u in (0 : ℝ)..t, SE u from rfl] at hE
  have hE' : S.err G hG ω i d t = S.vξ G hG ω i d t - (M t - SE t) / S.count := by
    rw [hE, ← hrel]; ring
  rw [hE']
  have h1 := hξ i d t ht
  have h2 : |(M t - SE t) / S.count| ≤ 3 * h := by
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    have := abs_sub (M t) (SE t)
    have := hMb t ht
    nlinarith
  calc |S.vξ G hG ω i d t - (M t - SE t) / S.count|
      ≤ |S.vξ G hG ω i d t| + |(M t - SE t) / S.count| := abs_sub _ _
    _ ≤ h + 3 * h := add_le_add h1 h2
    _ = 4 * h := by ring

end Schedule

end
end MindFormal.A1029AttentionTiming
