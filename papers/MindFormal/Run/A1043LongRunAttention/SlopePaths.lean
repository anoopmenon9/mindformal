/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.ScalarComparison
import MindFormal.Equations.Basic
set_option linter.style.header false

/-! Paper 2, long-run attention: two explicit comparison paths for a scalar equation reflected
at zero whose innovation follows a straight line `c·t`. Below, the unreflected reference with
target `0` (for `c ≥ 0` it never reaches zero); above, the reference with target `T⁺` cut at
zero, whose push is nondecreasing. Each comparison costs twice the distance of the actual
innovation from the line. -/

namespace MindFormal.A1043LongRunAttention
noncomputable section
open Set MeasureTheory

/-- The reference solves its integral equation from zero. -/
theorem reference_integral (ν K x₀ t : ℝ) :
    referenceActivity ν K x₀ t =
      x₀ + ∫ s in (0 : ℝ)..t, ν * (K - referenceActivity ν K x₀ s) := by
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (referenceActivity ν K x₀)
      (ν * (K - referenceActivity ν K x₀ s)) s := fun s _ ↦ referenceActivity_solves ν K x₀ s
  have hc : Continuous (referenceActivity ν K x₀) := by
    unfold referenceActivity; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul (continuous_const.sub hc)).intervalIntegrable _ _),
    referenceActivity_zero]
  ring

theorem reference_continuous (ν K x₀ : ℝ) : Continuous (referenceActivity ν K x₀) := by
  unfold referenceActivity; fun_prop

/-- The line `c·t` as a path on the horizon. -/
def linePath {H : ℝ} (c : ℝ) : C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ c * t, by fun_prop⟩

/-- The reference as a path on the horizon. -/
def refPath {H : ℝ} (ν K x₀ : ℝ) : C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ referenceActivity ν K x₀ t, (reference_continuous ν K x₀).comp continuous_subtype_val⟩

/-- With `K ≥ 0` and `x₀ ≥ 0` the reference stays nonnegative at nonnegative times. -/
theorem reference_nonneg {ν K x₀ t : ℝ} (hν : 0 ≤ ν) (hK : 0 ≤ K) (hx : 0 ≤ x₀) (ht : 0 ≤ t) :
    0 ≤ referenceActivity ν K x₀ t := by
  unfold referenceActivity
  have he : Real.exp (-ν * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have he0 := Real.exp_pos (-ν * t)
  nlinarith

/-- **The lower path.** For `c ≥ 0` and `x₀ ≥ 0`, the reference with target `c/ν` is the reflected
solution with drift `−ν·y` and innovation `c·t`; it never touches zero, so its push is zero. -/
theorem lower_dynamics {H ν c x₀ : ℝ} (hH : 0 ≤ H) (hν : 0 < ν) (hc : 0 ≤ c) (hx : 0 ≤ x₀) :
    ScalarDynamics hH (refPath ν (c / ν) x₀) (linePath c)
      (fun s ↦ -ν * referenceActivity ν (c / ν) x₀ s) := by
  refine ⟨((continuous_const.mul (reference_continuous ν _ x₀)).intervalIntegrable _ _),
    ⟨0, rfl, fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ rfl, fun t ↦ ?_⟩,
    fun t ↦ reference_nonneg hν.le (div_nonneg hc hν.le) hx t.2.1⟩
  have hr := reference_integral ν (c / ν) x₀ t
  have hsplit : ∫ s in (0 : ℝ)..(t : ℝ), ν * (c / ν - referenceActivity ν (c / ν) x₀ s) =
      (∫ s in (0 : ℝ)..(t : ℝ), -ν * referenceActivity ν (c / ν) x₀ s) + c * t := by
    have h1 : (fun s ↦ ν * (c / ν - referenceActivity ν (c / ν) x₀ s)) =
        fun s ↦ c + -ν * referenceActivity ν (c / ν) x₀ s := by
      funext s; field_simp; ring
    have hA : (∫ s in (0 : ℝ)..(t : ℝ), c + -ν * referenceActivity ν (c / ν) x₀ s) =
        (∫ _ in (0 : ℝ)..(t : ℝ), c) +
          ∫ s in (0 : ℝ)..(t : ℝ), -ν * referenceActivity ν (c / ν) x₀ s :=
      intervalIntegral.integral_add intervalIntegrable_const
        ((continuous_const.mul (reference_continuous ν _ x₀)).intervalIntegrable _ _)
    rw [h1, hA, intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp only [refPath, linePath, ContinuousMap.coe_mk, ContinuousMap.zero_apply,
    referenceActivity_zero]
  rw [hr, hsplit]
  ring

/-- The upper path: the reference with target `K` cut at zero. -/
def capPath {H : ℝ} (ν K x₀ : ℝ) : C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ max (referenceActivity ν K x₀ t) 0,
    ((reference_continuous ν K x₀).comp continuous_subtype_val).max continuous_const⟩

/-- The cut's size `[−y]₊` is nondecreasing on nonnegative times when `x₀ ≥ 0`. -/
theorem cut_monotone {ν K x₀ s t : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x₀) (hs : 0 ≤ s) (hst : s ≤ t) :
    max (-referenceActivity ν K x₀ s) 0 ≤ max (-referenceActivity ν K x₀ t) 0 := by
  unfold referenceActivity
  have ht : 0 ≤ t := hs.trans hst
  have hes : Real.exp (-ν * t) ≤ Real.exp (-ν * s) := Real.exp_le_exp.mpr (by nlinarith)
  have he1 : Real.exp (-ν * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have he0 := Real.exp_pos (-ν * t)
  rcases le_total x₀ K with h | h
  · have h1 : 0 ≤ K + (x₀ - K) * Real.exp (-ν * s) := by nlinarith
    have h2 : 0 ≤ K + (x₀ - K) * Real.exp (-ν * t) := by
      have : Real.exp (-ν * t) ≤ 1 := hes.trans he1
      nlinarith
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  · apply max_le_max _ le_rfl
    nlinarith

/-- **The upper path.** For `x₀ ≥ 0`, the reference with target `Tp + c/ν` cut at zero satisfies
`y(t) = y(0) + ∫₀ᵗ ν(Tp − y) + c·t + k(t)` with a nondecreasing `k`: it is an upper path for
the scalar comparison. -/
theorem cap_upper {H ν c Tp x₀ : ℝ} (hH : 0 ≤ H) (hν : 0 < ν) (hx : 0 ≤ x₀) :
    ∃ k : C(HorizonTime H, ℝ), Monotone k ∧ ∀ t : HorizonTime H,
      capPath (H := H) ν (Tp + c / ν) x₀ t = capPath (H := H) ν (Tp + c / ν) x₀ ⟨0, le_rfl, hH⟩ +
        (∫ s in (0 : ℝ)..(t : ℝ), ν * (Tp - max (referenceActivity ν (Tp + c / ν) x₀ s) 0)) +
        (linePath (H := H) c t - linePath (H := H) c ⟨0, le_rfl, hH⟩) + k t := by
  set K := Tp + c / ν
  set y := referenceActivity ν K x₀
  have hyc : Continuous y := reference_continuous ν K x₀
  set p : ℝ → ℝ := fun s ↦ max (-y s) 0
  have hpc : Continuous p := hyc.neg.max continuous_const
  let k : C(HorizonTime H, ℝ) :=
    ⟨fun t ↦ p t + ν * ∫ s in (0 : ℝ)..(t : ℝ), p s, by
      have : Continuous fun t : ℝ ↦ p t + ν * ∫ s in (0 : ℝ)..t, p s :=
        hpc.add (continuous_const.mul (intervalIntegral.continuous_primitive
          (fun a b ↦ hpc.intervalIntegrable a b) 0))
      exact this.comp continuous_subtype_val⟩
  refine ⟨k, fun s t hst ↦ ?_, fun t ↦ ?_⟩
  · have hst' : (s : ℝ) ≤ t := hst
    change p s + ν * (∫ u in (0 : ℝ)..(s : ℝ), p u) ≤ p t + ν * ∫ u in (0 : ℝ)..(t : ℝ), p u
    have h1 : p s ≤ p t := cut_monotone hν.le hx s.2.1 hst'
    have h2 : (∫ u in (0 : ℝ)..(s : ℝ), p u) ≤ ∫ u in (0 : ℝ)..(t : ℝ), p u := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hpc.intervalIntegrable 0 s)
        (hpc.intervalIntegrable s t)]
      have : 0 ≤ ∫ u in (s : ℝ)..(t : ℝ), p u :=
        intervalIntegral.integral_nonneg hst' fun u _ ↦ le_max_right _ _
      linarith
    nlinarith
  · have hr := reference_integral ν K x₀ t
    have hy0 : max (y 0) 0 = x₀ := by
      simp only [y, referenceActivity_zero]; exact max_eq_left hx
    have hcap : ∀ u, max (y u) 0 = y u + p u := by
      intro u; simp only [p]
      rcases le_total 0 (y u) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have hint : ∫ s in (0 : ℝ)..(t : ℝ), ν * (Tp - max (y s) 0) =
        (∫ s in (0 : ℝ)..(t : ℝ), ν * (K - y s)) - c * t - ν * ∫ s in (0 : ℝ)..(t : ℝ), p s := by
      have h1 : (fun s ↦ ν * (Tp - max (y s) 0)) =
          fun s ↦ ν * (K - y s) + (-c) + (-ν) * p s := by
        funext s; rw [hcap]; simp only [K]; field_simp; ring
      have hA : (∫ s in (0 : ℝ)..(t : ℝ), ν * (K - y s) + -c + -ν * p s) =
          (∫ s in (0 : ℝ)..(t : ℝ), ν * (K - y s) + -c) +
            ∫ s in (0 : ℝ)..(t : ℝ), -ν * p s :=
        intervalIntegral.integral_add (((continuous_const.mul
          (continuous_const.sub hyc)).add continuous_const).intervalIntegrable _ _)
          ((continuous_const.mul hpc).intervalIntegrable _ _)
      have hB : (∫ s in (0 : ℝ)..(t : ℝ), ν * (K - y s) + -c) =
          (∫ s in (0 : ℝ)..(t : ℝ), ν * (K - y s)) + ∫ _ in (0 : ℝ)..(t : ℝ), -c :=
        intervalIntegral.integral_add ((continuous_const.mul
          (continuous_const.sub hyc)).intervalIntegrable _ _) intervalIntegrable_const
      have hC : (∫ s in (0 : ℝ)..(t : ℝ), -ν * p s) = -ν * ∫ s in (0 : ℝ)..(t : ℝ), p s :=
        intervalIntegral.integral_const_mul _ _
      rw [h1, hA, hB, hC, intervalIntegral.integral_const, smul_eq_mul]
      ring
    simp only [capPath, linePath, ContinuousMap.coe_mk, k]
    rw [hy0, hint, hcap]
    have hr' : y t = x₀ + ∫ s in (0 : ℝ)..(t : ℝ), ν * (K - y s) := hr
    rw [hr']
    ring

end
end MindFormal.A1043LongRunAttention
