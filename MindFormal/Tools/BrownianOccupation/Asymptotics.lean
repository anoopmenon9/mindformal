import MindFormal.Tools.BrownianOccupation.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Constructions.Polish.Basic
set_option linter.style.header false

/-! Extending a sublinear nonnegative monotone error from dyadic times
to every large real horizon. These generic lemmas do not assert a
Brownian hitting estimate or occupation oscillation. -/

namespace MindFormal.BrownianOccupation
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal

/-- Monotonicity fills every real horizon between successive dyadic
times. This prevents a dyadic-only estimate from being used as a
physical-time conclusion. -/
theorem sublinear_of_dyadic {z : ℝ → ℝ} (hn : ∀ H, 0 ≤ z H) (hm : Monotone z)
    (hd : Tendsto (fun n : ℕ ↦ z (2 ^ n) / (2 ^ n)) atTop (𝓝 0)) :
    Tendsto (fun H : ℝ ↦ z H / H) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    exact ha.trans_le (div_nonneg (hn H) hH.le)
  · intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hd).2 (ε / 2) (by linarith))
    filter_upwards [eventually_ge_atTop ((2 : ℝ) ^ N)] with H hH
    have hHN : 1 ≤ H := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hH
    have hH0 : 0 < H := lt_of_lt_of_le zero_lt_one hHN
    obtain ⟨n, hnH, hHn⟩ := exists_nat_pow_near hHN (by norm_num : (1 : ℝ) < 2)
    have hNn : N ≤ n + 1 := by
      by_contra h
      have hpow : (2 : ℝ) ^ (n + 1) ≤ 2 ^ N :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hnext := hN (n + 1) hNn
    have hmono : z H ≤ z (2 ^ (n + 1)) := hm hHn.le
    have hp : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) _
    have hcompare : z H / H ≤ z (2 ^ (n + 1)) / (2 ^ n) :=
      div_le_div₀ (hn _) hmono hp hnH
    have hident : z (2 ^ (n + 1)) / (2 ^ n) = 2 * (z (2 ^ (n + 1)) / (2 ^ (n + 1))) := by
      rw [pow_succ]
      field_simp
    rw [hident] at hcompare
    linarith

/-- A summable tail bound at every rational accuracy gives an a.s.
sublinear error for all real horizons. Independence is unnecessary:
only the first Borel-Cantelli lemma is used. The tail summability is an
explicit analytic obligation, not a Brownian estimate proved here. -/
theorem ae_sublinear_of_summable_dyadic_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {z : Ω → ℝ → ℝ}
    (hn : ∀ ω H, 0 ≤ z ω H) (hm : ∀ ω, Monotone (z ω))
    (htail : ∀ k : ℕ,
      (∑' n : ℕ, μ {ω | 1 / ((k : ℝ) + 1) ≤ z ω (2 ^ n) / (2 ^ n)}) ≠ ∞) :
    ∀ᵐ ω ∂μ, Tendsto (fun H : ℝ ↦ z ω H / H) atTop (𝓝 0) := by
  have hbc := ae_all_iff.mpr fun k : ℕ ↦ ae_eventually_notMem (htail k)
  filter_upwards [hbc] with ω hω
  apply sublinear_of_dyadic (hn ω) (hm ω)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall fun n ↦ ha.trans_le (div_nonneg (hn ω _) (by positivity))
  · intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    filter_upwards [hω k] with n hn'
    exact (lt_of_not_ge hn').trans hk

/-- Summable expected normalized errors suffice for the same all-real
horizon conclusion. Tonelli gives a finite sum almost surely; hence its
nonnegative terms tend to zero. This supplies the summable-sequence
step independently of how a stochastic hitting estimate is obtained. -/
theorem ae_sublinear_of_summable_expected_dyadic {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {z : Ω → ℝ → ℝ}
    (hn : ∀ ω H, 0 ≤ z ω H) (hmono : ∀ ω, Monotone (z ω))
    (hm : ∀ n : ℕ, Measurable (fun ω ↦ z ω (2 ^ n)))
    (hsum : (∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal (z ω (2 ^ n) / (2 ^ n)) ∂μ) ≠ ∞) :
    ∀ᵐ ω ∂μ, Tendsto (fun H : ℝ ↦ z ω H / H) atTop (𝓝 0) := by
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (z ω (2 ^ n) / (2 ^ n))
  have hf : ∀ n, Measurable (f n) := fun n ↦ (hm n |>.div_const _).ennreal_ofReal
  have hint : (∫⁻ ω, ∑' n, f n ω ∂μ) ≠ ∞ := by
    rwa [lintegral_tsum (fun n ↦ (hf n).aemeasurable)]
  filter_upwards [ae_lt_top (Measurable.tsum hf) hint] with ω hω
  apply sublinear_of_dyadic (hn ω) (hmono ω)
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne)
  have heq : ENNReal.toReal ∘ (fun n ↦ f n ω) =
      (fun n : ℕ ↦ z ω (2 ^ n) / (2 ^ n)) := by
    funext n
    exact ENNReal.toReal_ofReal (div_nonneg (hn ω _) (pow_nonneg (by norm_num) n))
  rwa [heq, ENNReal.toReal_zero] at ht

end
end MindFormal.BrownianOccupation
