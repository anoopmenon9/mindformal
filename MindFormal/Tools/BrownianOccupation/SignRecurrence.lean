import MindFormal.Tools.BrownianOccupation.BlockTimes
import MindFormal.Tools.BrownianOccupation.BlockRecurrence
import MindFormal.Tools.BrownianOccupation.SignSpells
set_option linter.style.header false

/-! Infinitely many actual Brownian sign spells on the long blocks.
The entering value is included: increment recurrence alone would not
give these statements about the original process. -/

namespace MindFormal.BrownianOccupation
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Every fixed positive final fraction of the long blocks is strictly
positive infinitely often on almost every original Brownian path. -/
theorem ae_frequently_positive_blocks {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (fun t ↦ B t ω))
    {a : ℝ≥0} (ha : 0 < a) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, ∀ t ∈ Icc
      (blockTime n + (blockTime (n + 1) - blockTime n) * a) (blockTime (n + 1)),
      0 < B t ω := by
  let d : ℕ → ℝ≥0 := fun n ↦ blockTime (n + 1) - blockTime n
  have hd (n) : 0 < d n := tsub_pos_iff_lt.mpr (blockTime_strictMono (Nat.lt_succ_self n))
  let y : ℝ≥0 → ℝ := fun t ↦ 3 * min ((t : ℝ) / a) 1
  have hy : Continuous y := by fun_prop
  have hy0 : y 0 = 0 := by simp [y]
  have hrec := ae_frequently_scaledBlock_tube hB hm hc blockTime_strictMono y hy hy0
    (by norm_num : (0 : ℝ) < 1)
  have hcarry := ae_carry_tendsto_zero hB hm blockTime d blockTime_carry_summable
  filter_upwards [hrec, hcarry] with ω hω hωc
  have hsmall : ∀ᶠ n in atTop, |B (blockTime n) ω / Real.sqrt (d n : ℝ)| < 1 := by
    exact (hωc.abs.eventually (eventually_lt_nhds (by norm_num : |(0 : ℝ)| < 1)))
  apply (hω.and_eventually hsmall).mono
  intro n hn t ht
  have hst : blockTime n ≤ t := le_self_add.trans ht.1
  let u : ℝ≥0 := (t - blockTime n) / d n
  have hu : u ≤ 1 := (div_le_one₀ (hd n)).mpr (tsub_le_tsub_right ht.2 _)
  have hau : a ≤ u := by
    apply (le_div_iff₀ (hd n)).mpr
    simpa only [mul_comm] using le_tsub_of_add_le_left ht.1
  have htu : blockTime n + d n * u = t := by
    rw [mul_div_cancel₀ _ (hd n).ne', add_tsub_cancel_of_le hst]
  have hya : y u = 3 := by
    have hrat : (1 : ℝ) ≤ (u : ℝ) / a := (one_le_div (show (0 : ℝ) < a from ha)).mpr hau
    simp only [y, min_eq_right hrat, mul_one]
  have hnorm := (abs_lt.mp (hn.1 u hu)).1
  rw [hya] at hnorm
  change -1 < (Real.sqrt (d n : ℝ))⁻¹ *
    (B (blockTime n + d n * u) ω - B (blockTime n) ω) - 3 at hnorm
  rw [htu] at hnorm
  have hbase := (abs_lt.mp hn.2).1
  have hr : 0 < Real.sqrt (d n : ℝ) := Real.sqrt_pos.mpr (show (0 : ℝ) < d n from hd n)
  have htotal : 0 < B t ω / Real.sqrt (d n : ℝ) := by
    simp only [div_eq_mul_inv] at hbase ⊢
    nlinarith
  exact (div_pos_iff_of_pos_right hr).mp htotal

/-- The corresponding negative spells use the same deterministic
blocks and the Brownian negation law. -/
theorem ae_frequently_negative_blocks {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (fun t ↦ B t ω))
    {a : ℝ≥0} (ha : 0 < a) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, ∀ t ∈ Icc
      (blockTime n + (blockTime (n + 1) - blockTime n) * a) (blockTime (n + 1)),
      B t ω < 0 := by
  simpa only [Pi.neg_apply, neg_pos] using ae_frequently_positive_blocks hB.neg
    (fun t ↦ (hm t).neg) (fun ω ↦ (hc ω).neg) ha

end
end MindFormal.BrownianOccupation
