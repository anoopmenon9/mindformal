import MindFormal.Tools.A737AllaisWitness.Relax
set_option linter.style.header false

/-! (AC14)–(AC15) for a general activity threshold `g`: before `log K` both
response references stay at most `1/40`, at one the winner's exceeds
`(1/5 − g)(5/8)`, and on `[log K, 1]` its lead exceeds `ΔJ (1 − 1/K)/15`. -/
namespace MindFormal.A737AllaisWitness
noncomputable section
open Set Real A730ValueChoice

theorem exp_neg_one_bounds : 1 / 3 < exp (-1) ∧ exp (-1) < 3 / 8 := by
  constructor
  · rw [exp_neg, lt_inv_comm₀ (by norm_num) (exp_pos 1)]
    have := exp_one_lt_d9; norm_num at this ⊢; linarith
  · rw [exp_neg, inv_lt_comm₀ (exp_pos 1) (by norm_num)]
    have := exp_one_gt_d9; norm_num at this ⊢; linarith

/-- The response margins for retained scores in `[0, 1]` with winning lead at
least `ΔJ`, at threshold `g` and cut time `log K`. -/
theorem response_margins {g K ΔJ Jw Jr : ℝ} (hg : 0 ≤ g) (hlo : 0 < 1 / 5 - g) (hK : 1 < K)
    (hpre : (2 / 3 - g) * (1 - 1 / K) ≤ 1 / 40)
    (hw1 : Jw ≤ 1) (hr0 : 0 ≤ Jr) (hr1 : Jr ≤ 1) (hlead : ΔJ ≤ Jw - Jr) (hΔ : 0 ≤ ΔJ) :
    (∀ t ∈ Icc 0 (log K),
      respRef Jw (Jw + Jr) g t ≤ 1 / 40 ∧ respRef Jr (Jw + Jr) g t ≤ 1 / 40) ∧
    (1 / 5 - g) * (5 / 8) ≤ respRef Jw (Jw + Jr) g 1 ∧
    0 < log K ∧
    (∀ t ∈ Icc (log K) 1,
      ΔJ * (1 - 1 / K) / 15 ≤ respRef Jw (Jw + Jr) g t - respRef Jr (Jw + Jr) g t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ J J' : ℝ, 0 ≤ J → J ≤ 1 → 0 ≤ J' → J' ≤ 1 →
      respRef J (J + J') g t ≤ (2 / 3 - g) * (1 - exp (-t))) := by
  have hw0 : 0 ≤ Jw := by linarith
  have hsum : 0 ≤ Jw + Jr := by linarith
  have hlogpos : 0 < log K := log_pos hK
  have hlog : 1 - 1 / K ≤ log K := by
    have h := one_sub_inv_le_log_of_pos (show (0 : ℝ) < K by linarith)
    simpa [one_div] using h
  have hK0 : 0 < K := by linarith
  have hexpK : exp (-log K) = 1 / K := by rw [exp_neg, exp_log hK0, one_div]
  obtain ⟨he3, he38⟩ := exp_neg_one_bounds
  have upper : ∀ J J' t, 0 ≤ J → J ≤ 1 → 0 ≤ J' → J' ≤ 1 → 0 ≤ t →
      respRef J (J + J') g t ≤ (2 / 3 - g) * (1 - exp (-t)) := by
    intro J J' t h0 h1 h0' h1' ht
    exact (respRef_bounds (lo := 0) (by linarith) ht (fun s hs ↦ by
      linarith [(respTarget_range (g := g) h0 h1 h0' h1' hs).1])
      (fun s hs ↦ (respTarget_range (g := g) h0 h1 h0' h1' hs).2)).2
  have hhi : 0 ≤ 2 / 3 - g := by linarith
  refine ⟨fun t ht ↦ ⟨?_, ?_⟩, ?_, hlogpos, fun t ht ↦ ?_,
    fun t ht J J' h0 h1 h0' h1' ↦ upper J J' t h0 h1 h0' h1' ht.1⟩
  · have hmono : exp (-log K) ≤ exp (-t) := exp_le_exp.mpr (by linarith [ht.2])
    rw [hexpK] at hmono
    have := upper Jw Jr t hw0 hw1 hr0 hr1 ht.1
    nlinarith
  · have hmono : exp (-log K) ≤ exp (-t) := exp_le_exp.mpr (by linarith [ht.2])
    rw [hexpK] at hmono
    have := upper Jr Jw t hr0 hr1 hw0 hw1 ht.1
    rw [add_comm Jr Jw] at this
    nlinarith
  · have h := (respRef_bounds (J := Jw) (g := g) (lo := 1 / 5 - g) (hi := 1) (t := 1) hsum
      zero_le_one (fun s hs ↦ (respTarget_range (g := g) hw0 hw1 hr0 hr1 hs).1)
      (fun s hs ↦ by linarith [(respTarget_range (g := g) hw0 hw1 hr0 hr1 hs).2])).1
    have : (1 / 5 - g) * (5 / 8) ≤ (1 / 5 - g) * (1 - exp (-1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hlo.le
    linarith
  · have ht0 : 0 ≤ t := hlogpos.le.trans ht.1
    have hl := respRef_lead (g := g) hsum (by linarith) (by linarith : Jr ≤ Jw) ht0
    have hexpt : exp (-1) ≤ exp (-t) := exp_le_exp.mpr (by linarith [ht.2])
    have a1 : 1 - 1 / K ≤ t := hlog.trans ht.1
    have a2 : (1 : ℝ) / 3 ≤ exp (-t) := he3.le.trans hexpt
    have hk1 : 0 ≤ 1 - 1 / K := by
      have : 1 / K < 1 := by rw [div_lt_one hK0]; exact hK
      linarith
    have b1 : ΔJ * (1 - 1 / K) ≤ (Jw - Jr) * t := mul_le_mul hlead a1 hk1 (by linarith)
    have b2 : ΔJ * (1 - 1 / K) * (1 / 3) ≤ (Jw - Jr) * t * exp (-t) :=
      mul_le_mul b1 a2 (by norm_num) (by nlinarith)
    have : ΔJ * (1 - 1 / K) / 15 = ΔJ * (1 - 1 / K) * (1 / 3) / 5 := by ring
    rw [this]
    linarith [div_le_div_of_nonneg_right b2 (by norm_num : (0 : ℝ) ≤ 5)]

end
end MindFormal.A737AllaisWitness
