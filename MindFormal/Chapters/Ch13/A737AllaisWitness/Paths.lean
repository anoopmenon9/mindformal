import MindFormal.Chapters.Ch13.A737AllaisWitness.Reference

set_option linter.style.header false

/-! The reference activities: each outcome code rises during its own reading
and then decays, the task cue stays above its decayed start (and recovers in
the blank), and each offered output follows the shared-pool response. -/
namespace MindFormal.A737AllaisWitness
noncomputable section
open Set Real MeasureTheory A730ValueChoice A730ValueChoice.Coefficients DescriptionWeightsAlgebra

variable {c : Cal}

/-- A content silent outside one reading interval `[a, a + d)`, with held
target `v` inside it, from a silent start. -/
theorem code_path (F : Facts c) (i : Fin 16) (k : Fin 7) {a v : ℝ} (ha : 0 ≤ a) (hv0 : 0 ≤ v)
    (hs : startAct c i = 0)
    (hph : ∀ s, 0 ≤ s → (phaseOf s = k ↔ a ≤ s ∧ s < a + dd))
    (hv : ∀ s, phaseOf s = k → Tbar c i s = v)
    (h0 : ∀ s, phaseOf s ≠ k → Tbar c i s = 0) :
    (∀ t, a + dd ≤ t → xbar c i t = v * (1 - ret) * exp (-(t - (a + dd)))) ∧
    (∀ t, 0 ≤ t → 0 ≤ xbar c i t ∧ xbar c i t ≤ v * (1 - ret)) ∧
    (∀ t ∈ Icc 0 a, xbar c i t = 0) := by
  have hd := dd_pos
  have hI (t : ℝ) := Tbar_integrable F i 0 t
  have hpre : ∀ t ∈ Icc 0 a, xbar c i t = 0 := by
    intro t ht
    have h := expConv_held (x₀ := startAct c i) (c := 0) le_rfl ht.1 (hI t) fun s hs' ↦
      h0 s fun hk ↦ by have := ((hph s hs'.1.le).mp hk).1; linarith [hs'.2, ht.2]
    change xbar c i t = _ at h
    rw [h, expConv_zero, hs]; simp
  have hin : ∀ t ∈ Icc a (a + dd), xbar c i t = v * (1 - exp (-(t - a))) := by
    intro t ht
    have h := expConv_held (x₀ := startAct c i) (c := v) ha ht.1 (hI t) fun s hs' ↦
      hv s ((hph s (ha.trans hs'.1.le)).mpr ⟨hs'.1.le, hs'.2.trans_le ht.2⟩)
    change xbar c i t = _ at h
    rw [h, show expConv 1 (startAct c i) (Tbar c i) a = xbar c i a from rfl,
      hpre a ⟨ha, le_rfl⟩]
    ring
  have hend : xbar c i (a + dd) = v * (1 - ret) := by
    rw [hin (a + dd) ⟨by linarith, le_rfl⟩, show a + dd - a = dd by ring, exp_neg_dd]
  have hpost : ∀ t, a + dd ≤ t → xbar c i t = v * (1 - ret) * exp (-(t - (a + dd))) := by
    intro t ht
    have h := expConv_held (x₀ := startAct c i) (c := 0) (by linarith) ht (hI t) fun s hs' ↦
      h0 s fun hk ↦ by
        have := ((hph s (by linarith [hs'.1])).mp hk).2; linarith [hs'.1]
    change xbar c i t = _ at h
    rw [h, show expConv 1 (startAct c i) (Tbar c i) (a + dd) = xbar c i (a + dd) from rfl, hend]
    ring
  refine ⟨hpost, fun t ht ↦ ?_, hpre⟩
  have hret : 0 ≤ 1 - ret := by norm_num [ret]
  rcases le_or_gt t a with h1 | h1
  · rw [hpre t ⟨ht, h1⟩]; exact ⟨le_rfl, by positivity⟩
  rcases le_or_gt t (a + dd) with h2 | h2
  · rw [hin t ⟨h1.le, h2⟩]
    have e1 : exp (-(t - a)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have e2 : exp (-dd) ≤ exp (-(t - a)) := exp_le_exp.mpr (by linarith)
    rw [exp_neg_dd] at e2
    exact ⟨mul_nonneg hv0 (by linarith), mul_le_mul_of_nonneg_left (by linarith) hv0⟩
  · rw [hpost t h2.le]
    have e1 : exp (-(t - (a + dd))) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have e0 := exp_pos (-(t - (a + dd)))
    exact ⟨by positivity, by nlinarith [mul_nonneg hv0 hret]⟩

theorem phase_iff_0 (s : ℝ) (_ : 0 ≤ s) : phaseOf s = 0 ↔ 0 ≤ s ∧ s < 0 + dd := by
  constructor
  · intro h; exact ⟨by assumption, by simpa using (phaseOf_spec s).1 h⟩
  · rintro ⟨-, h⟩; exact phaseOf_0 (by simpa using h)
theorem phase_iff_1 (s : ℝ) (_ : 0 ≤ s) : phaseOf s = 1 ↔ dd ≤ s ∧ s < dd + dd := by
  rw [show dd + dd = 2 * dd by ring]
  exact ⟨(phaseOf_spec s).2.1, fun h ↦ phaseOf_1 h.1 h.2⟩
theorem phase_iff_4 (s : ℝ) (_ : 0 ≤ s) :
    phaseOf s = 4 ↔ 2 * dd + 11 ≤ s ∧ s < 2 * dd + 11 + dd := by
  rw [show 2 * dd + 11 + dd = 3 * dd + 11 by ring]
  exact ⟨(phaseOf_spec s).2.2.2.2.1, fun h ↦ phaseOf_4 h.1 h.2⟩
theorem phase_iff_5 (s : ℝ) (_ : 0 ≤ s) :
    phaseOf s = 5 ↔ 3 * dd + 11 ≤ s ∧ s < 3 * dd + 11 + dd := by
  rw [show 3 * dd + 11 + dd = 4 * dd + 11 by ring]
  exact ⟨(phaseOf_spec s).2.2.2.2.2.1, fun h ↦ phaseOf_5 h.1 h.2⟩

theorem w_nonneg (F : Facts c) (m : ℕ) (p : ℝ) : 0 ≤ c.w m p := read_nonneg (chi_pos F)

/-- The money-weighted code activities on each output's row, after reading:
`G(m)/(χϑ) · x_c` sums to the retained score decayed from the response onset. -/
theorem retained_rows (F : Facts c) :
    (∀ t, 2 * dd ≤ t → c.coef c.Gs * xbar c 4 t = c.JA * exp (-(t - 2 * dd))) ∧
    (∀ t, 2 * dd ≤ t → c.coef c.Gh * xbar c 5 t + c.coef c.Gs * xbar c 6 t =
      c.JB * exp (-(t - 2 * dd))) ∧
    (∀ t, 4 * dd + 11 ≤ t → c.coef c.Gs * xbar c 8 t = c.JC * exp (-(t - (4 * dd + 11)))) ∧
    (∀ t, 4 * dd + 11 ≤ t → c.coef c.Gh * xbar c 10 t = c.JD * exp (-(t - (4 * dd + 11)))) := by
  have hχ := chi_pos F
  have hd := dd_pos
  have hT := Tbar_code F
  have hZ := zbar_code_zero (c := c)
  have p4 := code_path F 4 0 le_rfl (mul_nonneg hχ.le (w_nonneg F 1 1)) (by simp [startAct])
    phase_iff_0 (fun s h ↦ (hT s).1 h) (fun s h ↦ Tbar_zero F ((hZ s).1 h))
  have p5 := code_path F 5 1 hd.le (mul_nonneg hχ.le (w_nonneg F 3 _)) (by simp [startAct])
    phase_iff_1 (fun s h ↦ (hT s).2.1 h) (fun s h ↦ Tbar_zero F ((hZ s).2.1 h))
  have p6 := code_path F 6 1 hd.le (mul_nonneg hχ.le (w_nonneg F 3 _)) (by simp [startAct])
    phase_iff_1 (fun s h ↦ (hT s).2.2.1 h) (fun s h ↦ Tbar_zero F ((hZ s).2.2.1 h))
  have p8 := code_path F 8 4 (by linarith) (mul_nonneg hχ.le (w_nonneg F 2 _))
    (by simp [startAct]) phase_iff_4 (fun s h ↦ (hT s).2.2.2.1 h)
    (fun s h ↦ Tbar_zero F ((hZ s).2.2.2.1 h))
  have p10 := code_path F 10 5 (by linarith) (mul_nonneg hχ.le (w_nonneg F 2 _))
    (by simp [startAct]) phase_iff_5 (fun s h ↦ (hT s).2.2.2.2 h)
    (fun s h ↦ Tbar_zero F ((hZ s).2.2.2.2 h))
  have hc (G : ℝ) : c.coef G * (c.χ * (1 - ret)) = G := by
    simp only [Cal.coef, ret]; field_simp; ring
  have e1 (t : ℝ) : exp (-(t - (0 + dd))) = ret * exp (-(t - 2 * dd)) := by
    rw [← exp_neg_dd, ← exp_add]; ring_nf
  have e2 (t : ℝ) : exp (-(t - (2 * dd + 11 + dd))) = ret * exp (-(t - (4 * dd + 11))) := by
    rw [← exp_neg_dd, ← exp_add]; ring_nf
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [p4.1 t (by linarith), e1]
    simp only [Cal.JA, Cal.SA, F.w11]
    have := hc c.Gs
    linear_combination (ret * exp (-(t - 2 * dd))) * this
  · rw [p5.1 t (by linarith), p6.1 t (by linarith), show dd + dd = 2 * dd by ring]
    simp only [Cal.JB, Cal.SB]
    have h1 := hc c.Gh
    have h2 := hc c.Gs
    linear_combination (c.w 3 (10 / 100) * exp (-(t - 2 * dd))) * h1 +
      (c.w 3 (89 / 100) * exp (-(t - 2 * dd))) * h2
  · rw [p8.1 t (by linarith), e2]
    simp only [Cal.JC, Cal.SC]
    have := hc c.Gs
    linear_combination (c.w 2 (11 / 100) * ret * exp (-(t - (4 * dd + 11)))) * this
  · rw [p10.1 t (by linarith), show 3 * dd + 11 + dd = 4 * dd + 11 by ring]
    simp only [Cal.JD, Cal.SD]
    have := hc c.Gh
    linear_combination (c.w 2 (10 / 100) * exp (-(t - (4 * dd + 11)))) * this

end
end MindFormal.A737AllaisWitness
