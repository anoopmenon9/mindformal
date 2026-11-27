/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.A1553NativeStopping.Occupation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option linter.style.header false

namespace MindFormal.A1553NativeStopping
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal

variable {S W L : Type*} [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace L]

namespace BoundedBorel

/-- Scalar multiplication with its inherited uniform bound. -/
def scale (a : ℝ) (f : BoundedBorel S) : BoundedBorel S := by
  refine ⟨fun x ↦ a * f.val x, f.property.1.const_mul _, ?_⟩
  obtain ⟨C, hC⟩ := f.property.2
  refine ⟨‖a‖₊ * C, fun x ↦ ?_⟩
  simpa only [NNReal.coe_mul, coe_nnnorm, norm_mul] using
    mul_le_mul_of_nonneg_left (hC x) (norm_nonneg a)

end BoundedBorel
namespace StoppedFamily

variable {H : ℝ≥0} (P : StoppedFamily S W L H) (ν : Measure W) [IsProbabilityMeasure ν]

/-- Expected marked moment of the actual remaining duration. -/
def durationReward (g : BoundedBorel L) (n : ℕ) : BoundedBorel S := by
  have hm : Measurable (fun u : S × W ↦ P.duration u ^ n * g.val (P.record u)) :=
    (P.duration_measurable.pow_const _).mul (g.property.1.comp P.record_measurable)
  refine ⟨fun x ↦ ∫ w, P.duration (x, w) ^ n * g.val (P.record (x, w)) ∂ν,
    hm.stronglyMeasurable.integral_prod_right'.measurable, ?_⟩
  obtain ⟨C, hC⟩ := g.property.2
  refine ⟨H ^ n * C, fun x ↦ ?_⟩
  have hb (w : W) : ‖P.duration (x, w) ^ n * g.val (P.record (x, w))‖ ≤ (H : ℝ) ^ n * C := by
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (P.duration_mem (x, w)).1]
    exact mul_le_mul (pow_le_pow_left₀ (P.duration_mem (x, w)).1
      (P.duration_mem (x, w)).2 _) (hC _) (norm_nonneg _) (by positivity)
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one,
    NNReal.coe_mul, NNReal.coe_pow] using
    norm_integral_le_of_norm_le_const (μ := ν) (.of_forall hb)

theorem durationReward_zero (g : BoundedBorel L) :
    P.durationReward ν g 0 = P.reward ν g := by
  apply Subtype.ext
  funext x
  simp [durationReward, reward]

/-- Contribution at a strictly positive time inside the remaining duration.
At the terminal time there is no remaining occupation. -/
def tail (g : BoundedBorel L) (n : ℕ) (u : S × W) (s : ℝ) : ℝ :=
  if s ∈ Ioo 0 (P.duration u) then (P.duration u - s) ^ n * g.val (P.record u) else 0

theorem tail_measurable (g : BoundedBorel L) (n : ℕ) :
    Measurable (fun v : (S × W) × ℝ ↦ P.tail g n v.1 v.2) :=
  Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (P.duration_measurable.comp measurable_fst)))
    (((P.duration_measurable.comp measurable_fst).sub measurable_snd).pow_const _ |>.mul
      (g.property.1.comp (P.record_measurable.comp measurable_fst))) measurable_const

theorem norm_tail_le (g : BoundedBorel L) (n : ℕ) {C : ℝ≥0} (hC : ∀ r, ‖g.val r‖ ≤ C)
    (u : S × W) (s : ℝ) : ‖P.tail g n u s‖ ≤ (H : ℝ) ^ n * C := by
  by_cases hs : s ∈ Ioo 0 (P.duration u)
  · rw [tail, ite_eq_left hs, norm_mul, norm_pow, Real.norm_of_nonneg (sub_nonneg.mpr hs.2.le)]
    exact mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hs.2.le)
      ((sub_le_self _ hs.1.le).trans (P.duration_mem u).2) _) (hC _) (norm_nonneg _) (by positivity)
  · simp only [tail, ite_eq_right hs, norm_zero]
    positivity

theorem total_tail (g : BoundedBorel L) (n : ℕ) (u : S × W) :
    (∫ s in Ioc (0 : ℝ) H, P.tail g n u s) =
      (P.duration u ^ (n + 1) * g.val (P.record u)) / (n + 1) := by
  let d := P.duration u
  have hd₀ : 0 ≤ d := (P.duration_mem u).1
  have hdH : d ≤ H := (P.duration_mem u).2
  have hi : Ioc (0 : ℝ) H ∩ Ioo 0 d = Ioo 0 d :=
    inter_eq_right.mpr fun s hs ↦ ⟨hs.1, hs.2.le.trans hdH⟩
  have hfun : P.tail g n u = (Ioo 0 d).indicator
      (fun s ↦ (d - s) ^ n * g.val (P.record u)) := by
    funext s
    by_cases hs : s ∈ Ioo 0 d <;> simp [tail, d, hs]
  rw [hfun, setIntegral_indicator measurableSet_Ioo, hi, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hd₀, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ n) d, sub_self, sub_zero,
    integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero n), sub_zero]
  exact div_mul_eq_mul_div _ _ _

theorem occupation_scale (a : ℝ) (f : BoundedBorel S) :
    P.occupation ν (f.scale a) = (P.occupation ν f).scale a := by
  apply Subtype.ext
  funext x
  have ht (u : S × W) : P.total (f.scale a) u = a * P.total f u := by
    unfold total
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun s ↦ by
      by_cases hs : s < P.duration u <;> simp [running, hs, BoundedBorel.scale]
  change (∫ w, P.total (f.scale a) (x, w) ∂ν) = a * (∫ w, P.total f (x, w) ∂ν)
  simp_rw [ht, integral_const_mul]

/-- The one-time conditional restart identity gives the occupation recursion,
by integrating over the next time of the ordered occupation simplex. -/
theorem durationReward_succ (g : BoundedBorel L) (n : ℕ)
    (restart : ∀ x s, s ∈ Ioc (0 : ℝ) H →
      (∫ w, P.running (P.durationReward ν g n) (x, w) s ∂ν) =
        ∫ w, P.tail g n (x, w) s ∂ν) :
    P.durationReward ν g (n + 1) = (P.occupation ν (P.durationReward ν g n)).scale (n + 1) := by
  let timeLaw := volume.restrict (Ioc (0 : ℝ) H)
  let : IsFiniteMeasure timeLaw := ⟨by simp [timeLaw, Real.volume_Ioc]⟩
  apply Subtype.ext
  funext x
  let f := P.durationReward ν g n
  obtain ⟨C, hC⟩ := f.property.2
  obtain ⟨D, hD⟩ := g.property.2
  have hrun : Integrable (fun v : W × ℝ ↦ P.running f (x, v.1) v.2) (ν.prod timeLaw) :=
    (integrable_const (C : ℝ)).mono'
      (((P.running_measurable f).comp ((measurable_const.prodMk measurable_fst).prodMk
        measurable_snd)).aestronglyMeasurable)
      (.of_forall fun v ↦ P.norm_running_le f hC (x, v.1) v.2)
  have htail : Integrable (fun v : ℝ × W ↦ P.tail g n (x, v.2) v.1) (timeLaw.prod ν) :=
    (integrable_const ((H : ℝ) ^ n * D)).mono'
      (((P.tail_measurable g n).comp ((measurable_const.prodMk measurable_snd).prodMk
        measurable_fst)).aestronglyMeasurable)
      (.of_forall fun v ↦ P.norm_tail_le g n hD (x, v.2) v.1)
  have hswap : (P.occupation ν f).val x =
      ∫ w, (P.duration (x, w) ^ (n + 1) * g.val (P.record (x, w))) / (n + 1) ∂ν := by
    calc
      _ = ∫ s, ∫ w, P.running f (x, w) s ∂ν ∂timeLaw := integral_integral_swap hrun
      _ = ∫ s, ∫ w, P.tail g n (x, w) s ∂ν ∂timeLaw :=
        setIntegral_congr_fun measurableSet_Ioc (restart x)
      _ = ∫ w, ∫ s, P.tail g n (x, w) s ∂timeLaw ∂ν := integral_integral_swap htail
      _ = _ := integral_congr_ae (.of_forall fun w ↦ P.total_tail g n (x, w))
  change (∫ w, P.duration (x, w) ^ (n + 1) * g.val (P.record (x, w)) ∂ν) =
    (↑n + 1) * (P.occupation ν f).val x
  rw [hswap, ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun w ↦ by
    exact (mul_div_cancel₀ _ (by positivity : (↑n + 1 : ℝ) ≠ 0)).symm

/-- Actual inclusive marked moments are the iterates of the bounded backward
occupation solution. Order zero counts the terminal reward even at duration zero. -/
theorem durationReward_iterate (g : BoundedBorel L)
    (restart : ∀ n x s, s ∈ Ioc (0 : ℝ) H →
      (∫ w, P.running (P.durationReward ν g n) (x, w) s ∂ν) =
        ∫ w, P.tail g n (x, w) s ∂ν) (n : ℕ) :
    P.durationReward ν g n = ((P.occupation ν)^[n] (P.reward ν g)).scale n.factorial := by
  induction n with
  | zero =>
    rw [P.durationReward_zero]
    apply Subtype.ext
    funext x
    simp [BoundedBorel.scale]
  | succ n ih =>
    rw [P.durationReward_succ ν g n (restart n), ih, P.occupation_scale,
      Function.iterate_succ_apply', Nat.factorial_succ]
    apply Subtype.ext
    funext x
    simp only [BoundedBorel.scale, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc]

end StoppedFamily
end
end MindFormal.A1553NativeStopping
