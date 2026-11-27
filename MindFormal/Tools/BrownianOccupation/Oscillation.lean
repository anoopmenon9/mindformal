import MindFormal.Tools.BrownianOccupation.SignRecurrence
import MindFormal.Tools.BrownianOccupation.Measurability
import Mathlib.Topology.Algebra.Order.LiminfLimsup
set_option linter.style.header false

/-! Almost-sure occupation oscillation at all real physical horizons,
from independent long blocks with their entering Brownian values paid.
All countably many sign accuracies are joined on one event. -/

namespace MindFormal.BrownianOccupation
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

private theorem block_start_le {a : ℝ≥0} (ha : a ≤ 1) (n : ℕ) :
    blockTime n + (blockTime (n + 1) - blockTime n) * a ≤ blockTime (n + 1) := by
  calc
    _ ≤ blockTime n + (blockTime (n + 1) - blockTime n) * 1 := by gcongr
    _ = _ := by rw [mul_one, add_tsub_cancel_of_le (blockTime_strictMono.monotone (Nat.le_succ n))]

private theorem block_start_fraction_le (a : ℝ≥0) (n : ℕ) :
    ((blockTime n + (blockTime (n + 1) - blockTime n) * a : ℝ≥0) : ℝ) /
      blockTime (n + 1) ≤ (blockTime n : ℝ) / blockTime (n + 1) + a := by
  have he : (0 : ℝ) < blockTime (n + 1) := blockTime_pos _
  have hd : ((blockTime (n + 1) - blockTime n : ℝ≥0) : ℝ) ≤ blockTime (n + 1) := by
    exact_mod_cast tsub_le_self
  push_cast
  rw [add_div]
  apply add_le_add le_rfl
  apply (div_le_iff₀ he).mpr
  nlinarith [a.coe_nonneg]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For a measurable everywhere-continuous Brownian representative,
the nonnegative occupation fraction has lower limit zero and upper
limit one on a single probability-one event at all real horizons. -/
theorem ae_occupation_limits_of_continuous {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (fun t ↦ B t ω)) :
    ∀ᵐ ω ∂μ,
      liminf (fun H : ℝ ↦ positiveTime (fun t ↦ B t.toNNReal ω) H / H) atTop = 0 ∧
      limsup (fun H : ℝ ↦ positiveTime (fun t ↦ B t.toNNReal ω) H / H) atTop = 1 := by
  let a : ℕ → ℝ≥0 := fun k ↦ ⟨1 / ((k : ℝ) + 1), by positivity⟩
  have ha (k) : 0 < a k := by change 0 < 1 / ((k : ℝ) + 1); positivity
  have ha1 (k) : a k ≤ 1 := by
    change 1 / ((k : ℝ) + 1) ≤ 1
    apply (div_le_one (by positivity)).mpr
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  have hsign := ae_all_iff.mpr fun k : ℕ ↦
    (ae_frequently_positive_blocks hB hm hc (ha k)).and
      (ae_frequently_negative_blocks hB hm hc (ha k))
  have hend : Tendsto (fun n ↦ (blockTime (n + 1) : ℝ)) atTop atTop :=
    blockTime_tendsto.comp (tendsto_add_atTop_nat 1)
  filter_upwards [hsign] with ω hω
  let u : ℝ → ℝ := fun H ↦ positiveTime (fun t ↦ B t.toNNReal ω) H / H
  have hu0 : ∀ᶠ H in atTop, 0 ≤ u H := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    exact div_nonneg (duration_nonneg _ _) hH.le
  have hu1 : ∀ᶠ H in atTop, u H ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    exact (div_le_one hH).mpr (duration_le hH.le)
  have hl := isBoundedUnder_of_eventually_ge hu0
  have hh := isBoundedUnder_of_eventually_le hu1
  have hnear (ε : ℝ) (hε : 0 < ε) :
      (∃ᶠ H in atTop, u H < ε) ∧ (∃ᶠ H in atTop, 1 - ε < u H) := by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by linarith : 0 < ε / 2)
    have hak : (a k : ℝ) < ε / 2 := hk
    have hratio : ∀ᶠ n in atTop, (blockTime n : ℝ) / blockTime (n + 1) < ε / 2 :=
      blockTime_ratio_tendsto_zero.eventually (eventually_lt_nhds (by linarith : (0 : ℝ) < ε / 2))
    constructor
    · apply hend.frequently
      apply ((hω k).2.and_eventually hratio).mono
      intro n hn
      have hocc := positiveTime_le_of_negative_on hn.1
      have he : (0 : ℝ) < blockTime (n + 1) := blockTime_pos _
      have hquot := div_le_div_of_nonneg_right hocc he.le
      have hstart := block_start_fraction_le (a k) n
      change u (blockTime (n + 1)) < ε
      change positiveTime (fun t ↦ B t.toNNReal ω) (blockTime (n + 1)) /
        blockTime (n + 1) < ε
      linarith
    · apply hend.frequently
      apply ((hω k).1.and_eventually hratio).mono
      intro n hn
      have hocc := positiveTime_ge_of_positive_on (block_start_le (ha1 k) n) hn.1
      have he : (0 : ℝ) < blockTime (n + 1) := blockTime_pos _
      have hquot := div_le_div_of_nonneg_right hocc he.le
      have hstart := block_start_fraction_le (a k) n
      rw [sub_div, div_self he.ne'] at hquot
      change u (blockTime (n + 1)) > 1 - ε
      change positiveTime (fun t ↦ B t.toNNReal ω) (blockTime (n + 1)) /
        blockTime (n + 1) > 1 - ε
      linarith
  constructor
  · apply le_antisymm
    · apply (liminf_le_iff hh.isCobounded_flip hl).mpr
      intro ε hε
      exact (hnear ε hε).1
    · exact le_liminf_of_le hh.isCobounded_flip hu0
  · apply le_antisymm
    · exact limsup_le_of_le hl.isCobounded_flip hu1
    · apply (le_limsup_iff hl.isCobounded_flip hh).mpr
      intro b hb
      simpa only [sub_sub_cancel] using (hnear (1 - b) (by linarith)).2

/-- Standard Brownian occupation oscillates between fractions zero
and one almost surely for every real horizon tending to infinity.
Only the Brownian law and its a.s. continuous-path contract are inputs;
no recurrence, zero-one law or independence is assumed separately. -/
theorem ae_occupation_limits {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) :
    ∀ᵐ ω ∂μ,
      liminf (fun H : ℝ ↦ positiveTime (fun t ↦ B t.toNNReal ω) H / H) atTop = 0 ∧
      limsup (fun H : ℝ ↦ positiveTime (fun t ↦ B t.toNNReal ω) H / H) atTop = 1 := by
  have h := ae_occupation_limits_of_continuous hB.toIsPreBrownianReal.isBrownianReal_mk
    hB.toIsPreBrownianReal.measurable_mk hB.toIsPreBrownianReal.continuous_mk
  filter_upwards [h, hB.mk_ae_forall_eq] with ω hω heq
  simpa only [← heq] using hω

end
end MindFormal.BrownianOccupation
