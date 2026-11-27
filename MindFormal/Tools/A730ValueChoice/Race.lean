import MindFormal.Tools.A730ValueChoice.Retention
set_option linter.style.header false

/-! The response envelopes, the (AC14)–(AC15) margins and the continuous
first-crossing transfer: on any continuous actual scores within the error of the
references, the intended output is the only one qualifying at the first
qualification time. Real analysis only; no mind object. -/
namespace MindFormal.A730ValueChoice
noncomputable section
open Set Real intervalIntegral MeasureTheory

theorem decay_kernel_integral (t : ℝ) : ∫ s in (0 : ℝ)..t, exp (-(t - s)) = 1 - exp (-t) := by
  have e : (fun s ↦ exp (-(t - s))) = fun s ↦ exp (s - t) := by funext s; rw [neg_sub]
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s ↦ exp (s - t)) (exp (s - t)) s := by
    intro s _
    simpa using ((hasDerivAt_id s).sub_const t).exp
  rw [e, integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s ↦ exp (s - t)).intervalIntegrable 0 t)]
  simp

/-- A target between `lo` and `hi` keeps the response from zero between
`lo(1 − e^{−t})` and `hi(1 − e^{−t})`. -/
theorem respRef_bounds {J Js g lo hi t : ℝ} (hJs : 0 ≤ Js) (ht : 0 ≤ t)
    (hlo : ∀ s, 0 ≤ s → lo ≤ respTarget J Js g s) (hhi : ∀ s, 0 ≤ s → respTarget J Js g s ≤ hi) :
    lo * (1 - exp (-t)) ≤ respRef J Js g t ∧ respRef J Js g t ≤ hi * (1 - exp (-t)) := by
  have hT := respTarget_continuous (J := J) (g := g) hJs
  have hc : Continuous fun s ↦ exp (-(t - s)) * respTarget J Js g s := by fun_prop
  have hk : Continuous fun s ↦ exp (-(t - s)) := by fun_prop
  have e1 : ∫ s in (0 : ℝ)..t, lo * exp (-(t - s)) = lo * (1 - exp (-t)) := by
    rw [intervalIntegral.integral_const_mul, decay_kernel_integral]
  have e2 : ∫ s in (0 : ℝ)..t, hi * exp (-(t - s)) = hi * (1 - exp (-t)) := by
    rw [intervalIntegral.integral_const_mul, decay_kernel_integral]
  constructor
  · rw [← e1, respRef]
    refine intervalIntegral.integral_mono_on ht ((hk.const_mul lo).intervalIntegrable 0 t)
      (hc.intervalIntegrable 0 t) fun s hs ↦ ?_
    rw [mul_comm lo]
    exact mul_le_mul_of_nonneg_left (hlo s hs.1) (exp_pos _).le
  · rw [← e2, respRef]
    refine intervalIntegral.integral_mono_on ht (hc.intervalIntegrable 0 t)
      ((hk.const_mul hi).intervalIntegrable 0 t) fun s hs ↦ ?_
    rw [mul_comm hi]
    exact mul_le_mul_of_nonneg_left (hhi s hs.1) (exp_pos _).le

/-- With retained scores in `[0, 1]` and `J_Σ = J_i + J_j`, every response target
lies in `[1/5 − g, 2/3 − g]`. -/
theorem respTarget_range {Ji Jj g s : ℝ} (hi0 : 0 ≤ Ji) (hi1 : Ji ≤ 1) (hj0 : 0 ≤ Jj)
    (hj1 : Jj ≤ 1) (hs : 0 ≤ s) :
    1 / 5 - g ≤ respTarget Ji (Ji + Jj) g s ∧ respTarget Ji (Ji + Jj) g s ≤ 2 / 3 - g := by
  have he0 := exp_pos (-s)
  have he1 : exp (-s) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hd : 0 < 3 + (Ji + Jj) * exp (-s) := by positivity
  simp only [respTarget]
  constructor
  · have : 1 / 5 ≤ (1 + Ji * exp (-s)) / (3 + (Ji + Jj) * exp (-s)) := by
      rw [div_le_div_iff₀ (by norm_num) hd]
      nlinarith [mul_le_mul_of_nonneg_left he1 hi0, mul_le_mul_of_nonneg_left he1 hj0,
        mul_nonneg hi0 he0.le]
    linarith
  · have : (1 + Ji * exp (-s)) / (3 + (Ji + Jj) * exp (-s)) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ hd (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left he1 hi0, mul_nonneg hj0 he0.le, mul_nonneg hi0 he0.le]
    linarith

/-- The continuous first-crossing transfer. On `[0, H]`, every output is below
`ω` before `t₋`, the intended output `w` reaches `ω` by `H`, and every other
output either stays strictly below `w` on `[t₋, H]` or below `ω` throughout.
Then at the first time any output qualifies, `t₋ ≤ t* ≤ H`, the intended output
qualifies and no other does: V's first act is `w`, whatever its fixed priority. -/
theorem first_crossing {ι : Type*} [Finite ι] {ω tm H : ℝ} (htm : 0 < tm) (htmH : tm ≤ H)
    (a : ι → ℝ → ℝ) (w : ι) (hc : ∀ k, ContinuousOn (a k) (Icc 0 H))
    (hearly : ∀ k, ∀ t ∈ Ico 0 tm, a k t < ω) (hdead : ω ≤ a w H)
    (hrival : ∀ k, k ≠ w → (∀ t ∈ Icc tm H, a k t < a w t) ∨ (∀ t ∈ Icc 0 H, a k t < ω)) :
    ∃ ts ∈ Icc tm H, ω ≤ a w ts ∧ (∀ s ∈ Ico 0 ts, ∀ k, a k s < ω) ∧ ∀ k, k ≠ w → a k ts < ω := by
  set S := ⋃ k, Icc 0 H ∩ a k ⁻¹' Ici ω
  have hH0 : 0 ≤ H := htm.le.trans htmH
  have hS : IsClosed S := isClosed_iUnion_of_finite fun k ↦
    (hc k).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hne : S.Nonempty := ⟨H, mem_iUnion.mpr ⟨w, ⟨hH0, le_rfl⟩, hdead⟩⟩
  have hb : BddBelow S := ⟨0, fun s hs ↦ by
    obtain ⟨k, hk⟩ := mem_iUnion.mp hs; exact hk.1.1⟩
  set ts := sInf S
  have hts : ts ∈ S := hS.csInf_mem hne hb
  obtain ⟨k0, ⟨hts0, htsH⟩, hk0⟩ := mem_iUnion.mp hts
  have hbelow : ∀ s ∈ Ico 0 ts, ∀ k, a k s < ω := by
    intro s hs k
    by_contra hcon
    push Not at hcon
    have : ts ≤ s := csInf_le hb (mem_iUnion.mpr ⟨k, ⟨hs.1, hs.2.le.trans htsH⟩, hcon⟩)
    linarith [hs.2]
  have htm_le : tm ≤ ts := by
    by_contra hlt
    push Not at hlt
    exact absurd (hearly k0 ts ⟨hts0, hlt⟩) (not_lt.mpr hk0)
  have hts_pos : 0 < ts := htm.trans_le htm_le
  have hw_le : a w ts ≤ ω := by
    have hcw : ContinuousWithinAt (a w) (Ico 0 ts) ts :=
      ((hc w) ts ⟨hts0, htsH⟩).mono (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl htsH))
    have hcl : ts ∈ closure (Ico 0 ts) := by
      rw [closure_Ico hts_pos.ne]; exact ⟨hts0, le_rfl⟩
    exact ContinuousWithinAt.closure_le hcl hcw continuousWithinAt_const
      fun s hs ↦ (hbelow s hs w).le
  have hothers : ∀ k, k ≠ w → a k ts < ω := by
    intro k hk
    by_contra hcon
    push Not at hcon
    rcases hrival k hk with h | h
    · linarith [h ts ⟨htm_le, htsH⟩]
    · linarith [h ts ⟨hts0, htsH⟩]
  have hw : ω ≤ a w ts := by
    by_cases h : k0 = w
    · exact h ▸ hk0
    · exact absurd hk0 (not_le.mpr (hothers k0 h))
  exact ⟨ts, ⟨htm_le, htsH⟩, hw, hbelow, hothers⟩

/-- (AC14)–(AC15) for the original pair at `g = 2/25`, `ω = 1/20`, `E_O = 10⁻⁶`,
`t₋ = log(184/179)`, `H = 1`, with retained scores in `[0, 1]` whose winning
lead is at least `907/13860`: before `t₋` both references are at most `1/40`, at
one the winner's is above `3/50 > ω + E_O`, and on `[t₋, 1]` its lead exceeds
`(907/13860)/552 > 2E_O`. -/
theorem original_margins {Jw Jr : ℝ} (hw0 : 0 ≤ Jw) (hw1 : Jw ≤ 1) (hr0 : 0 ≤ Jr) (hr1 : Jr ≤ 1)
    (hlead : 907 / 13860 ≤ Jw - Jr) :
    (∀ t ∈ Ico 0 (log (184 / 179)),
      respRef Jw (Jw + Jr) (2 / 25) t ≤ 1 / 40 ∧ respRef Jr (Jw + Jr) (2 / 25) t ≤ 1 / 40) ∧
    3 / 50 < respRef Jw (Jw + Jr) (2 / 25) 1 ∧ (1 / 20 : ℝ) + 1 / 10 ^ 6 < 3 / 50 ∧
    0 < log (184 / 179) ∧ log (184 / 179) ≤ 1 ∧
    ∀ t ∈ Icc (log (184 / 179)) 1, 2 * (1 / 10 ^ 6 : ℝ) <
      (907 / 13860) / 552 ∧ (907 / 13860) / 552 ≤
        respRef Jw (Jw + Jr) (2 / 25) t - respRef Jr (Jw + Jr) (2 / 25) t := by
  have hsum : 0 ≤ Jw + Jr := by linarith
  have hlog : 5 / 184 ≤ log (184 / 179) := by
    have h := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 184 / 179 by norm_num)
    norm_num at h ⊢
    linarith
  have hlog1 : log (184 / 179) ≤ 1 := by
    have h := log_le_sub_one_of_pos (show (0 : ℝ) < 184 / 179 by norm_num)
    norm_num at h ⊢
    linarith
  have hexp_tm : exp (-log (184 / 179)) = 179 / 184 := by
    rw [exp_neg, exp_log (by norm_num)]; norm_num
  have he1 : exp (-1) < 1 / 2 := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos 1) (by norm_num)]
    have := exp_one_gt_d9; norm_num at this ⊢; linarith
  have he3 : 1 / 3 < exp (-1) := by
    rw [exp_neg, lt_inv_comm₀ (by norm_num) (exp_pos 1)]
    have := exp_one_lt_d9; norm_num at this ⊢; linarith
  have upper : ∀ J J' t, 0 ≤ J → J ≤ 1 → 0 ≤ J' → J' ≤ 1 → 0 ≤ t →
      respRef J (J + J') (2 / 25) t ≤ 23 / 25 * (1 - exp (-t)) := by
    intro J J' t h0 h1 h0' h1' ht
    exact (respRef_bounds (lo := 0) (by linarith) ht (fun s hs ↦ by
      linarith [(respTarget_range (g := 2 / 25) h0 h1 h0' h1' hs).1])
      (fun s hs ↦ by linarith [(respTarget_range (g := 2 / 25) h0 h1 h0' h1' hs).2])).2
  refine ⟨fun t ht ↦ ⟨?_, ?_⟩, ?_, by norm_num, by linarith, hlog1, fun t ht ↦ ⟨by norm_num, ?_⟩⟩
  · have hmono : exp (-log (184 / 179)) ≤ exp (-t) := exp_le_exp.mpr (by linarith [ht.2])
    have := upper Jw Jr t hw0 hw1 hr0 hr1 ht.1
    rw [hexp_tm] at hmono
    nlinarith
  · have hmono : exp (-log (184 / 179)) ≤ exp (-t) := exp_le_exp.mpr (by linarith [ht.2])
    have := upper Jr Jw t hr0 hr1 hw0 hw1 ht.1
    rw [add_comm Jr Jw] at this
    rw [hexp_tm] at hmono
    nlinarith
  · have h := (respRef_bounds (J := Jw) (g := 2 / 25) (lo := 3 / 25) (hi := 1) (t := 1) hsum
      zero_le_one (fun s hs ↦ by
      linarith [(respTarget_range (g := 2 / 25) hw0 hw1 hr0 hr1 hs).1]) (fun s hs ↦ by
      linarith [(respTarget_range (g := 2 / 25) hw0 hw1 hr0 hr1 hs).2])).1
    nlinarith
  · have ht0 : 0 ≤ t := (le_trans (by linarith) ht.1)
    have hl := respRef_lead (g := 2 / 25) hsum (by linarith) (by linarith : Jr ≤ Jw) ht0
    have hexpt : exp (-1) ≤ exp (-t) := exp_le_exp.mpr (by linarith [ht.2])
    have h1 : (907 / 13860) * (5 / 184) * (1 / 3) ≤ (Jw - Jr) * t * exp (-t) := by
      have a1 : 5 / 184 ≤ t := hlog.trans ht.1
      have a2 : (1 : ℝ) / 3 ≤ exp (-t) := (he3.le.trans hexpt)
      have b1 : (907 / 13860) * (5 / 184) ≤ (Jw - Jr) * t :=
        mul_le_mul hlead a1 (by norm_num) (by linarith)
      exact mul_le_mul b1 a2 (by norm_num) (by nlinarith)
    have : (907 / 13860 : ℝ) / 552 = (907 / 13860) * (5 / 184) * (1 / 3) / 5 := by norm_num
    rw [this]
    linarith [div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 5)]

end
end MindFormal.A730ValueChoice
