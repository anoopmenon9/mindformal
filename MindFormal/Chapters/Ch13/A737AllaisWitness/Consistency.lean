import MindFormal.Chapters.Ch13.A737AllaisWitness.Paths

set_option linter.style.header false

/-! The task cue's lower bounds, the outputs' reference paths, the calendar
input and the prepared links, and the consistency of the design: at every time
the designed supports are exactly the transformed raw inputs of the reference
(the outputs' inhibition by the task cue and the response compensation). -/
namespace MindFormal.A737AllaisWitness
noncomputable section
open Set Real MeasureTheory A730ValueChoice A730ValueChoice.Coefficients DescriptionWeightsAlgebra

variable {c : Cal}

theorem exp_neg_ten : exp (-10) ≤ 1 / 1000 := by
  rw [exp_neg, inv_le_comm₀ (exp_pos 10) (by norm_num)]
  have h1 : (2.7 : ℝ) ≤ exp 1 := by have := exp_one_gt_d9; linarith
  have h2 : (2.7 : ℝ) ^ 10 ≤ exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
  rw [← exp_nat_mul] at h2
  norm_num at h2 ⊢
  linarith

/-- The task cue never falls below its decayed start, and the blank restores
it to within `e^{−10}` of `χ` before the second problem. -/
theorem task_lower (F : Facts c) :
    (∀ t, 0 ≤ t → c.χ * exp (-t) ≤ xbar c 2 t) ∧
    (∀ t, 2 * dd + 11 ≤ t → c.χ * (1 - exp (-10)) * exp (-(t - (2 * dd + 11))) ≤ xbar c 2 t) := by
  have hd := dd_pos
  have hχ := chi_pos F
  have hI (t : ℝ) := Tbar_integrable F 2 0 t
  have hs : startAct c 2 = c.χ := by simp [startAct]
  have low (t : ℝ) (ht : 0 ≤ t) : c.χ * exp (-t) ≤ xbar c 2 t := by
    have h := expConv_lower (x₀ := startAct c 2) le_rfl ht (hI t)
      fun w _ ↦ Tbar_nonneg w 2
    rw [expConv_zero, hs, sub_zero] at h
    have hx : xbar c 2 t = expConv 1 c.χ (Tbar c 2) t := by simp only [xbar, hs]
    rw [hx]
    linarith [mul_comm c.χ (exp (-t))]
  refine ⟨low, fun t ht ↦ ?_⟩
  have h3 : 0 ≤ xbar c 2 (2 * dd + 1) :=
    (mul_nonneg hχ.le (exp_pos _).le).trans (low _ (by linarith))
  have hblank := expConv_held (x₀ := startAct c 2) (c := c.χ) (a := 2 * dd + 1)
    (t := 2 * dd + 11) (by linarith) (by linarith) (hI _) fun w hw ↦
      (Tbar_task F w).2 (phaseOf_3 hw.1.le hw.2)
  change xbar c 2 (2 * dd + 11) = _ at hblank
  rw [show expConv 1 (startAct c 2) (Tbar c 2) (2 * dd + 1) = xbar c 2 (2 * dd + 1) from rfl,
    show 2 * dd + 11 - (2 * dd + 1) = 10 by ring] at hblank
  have h4 : c.χ * (1 - exp (-10)) ≤ xbar c 2 (2 * dd + 11) := by
    rw [hblank]; nlinarith [exp_pos (-10)]
  have h := expConv_lower (x₀ := startAct c 2) (a := 2 * dd + 11) (by linarith) ht (hI t)
    fun w _ ↦ Tbar_nonneg w 2
  change exp (-(t - (2 * dd + 11))) * xbar c 2 (2 * dd + 11) ≤ xbar c 2 t at h
  nlinarith [exp_pos (-(t - (2 * dd + 11)))]

theorem task_nonneg (F : Facts c) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ xbar c 2 t :=
  (mul_nonneg (chi_pos F).le (exp_pos _).le).trans ((task_lower F).1 t ht)

/-- The outputs' reference paths: silent before their response, the shared-pool
response inside it, and (for the first problem's outputs) decay afterwards. -/
theorem output_paths (F : Facts c) :
    (∀ t ∈ Icc 0 (2 * dd), xbar c 12 t = 0 ∧ xbar c 13 t = 0) ∧
    (∀ t ∈ Icc (2 * dd) (2 * dd + 1),
      xbar c 12 t = respRef c.JA (c.JA + c.JB) c.g (t - 2 * dd) ∧
      xbar c 13 t = respRef c.JB (c.JB + c.JA) c.g (t - 2 * dd)) ∧
    (∀ t, 2 * dd + 1 ≤ t →
      xbar c 12 t ≤ (2 / 3 - c.g) * exp (-(t - (2 * dd + 1))) ∧
      xbar c 13 t ≤ (2 / 3 - c.g) * exp (-(t - (2 * dd + 1)))) ∧
    (∀ t ∈ Icc 0 (4 * dd + 11), xbar c 14 t = 0 ∧ xbar c 15 t = 0) ∧
    (∀ t, 4 * dd + 11 ≤ t →
      xbar c 14 t = respRef c.JC (c.JC + c.JD) c.g (t - (4 * dd + 11)) ∧
      xbar c 15 t = respRef c.JD (c.JD + c.JC) c.g (t - (4 * dd + 11))) := by
  have hd := dd_pos
  have hT := Tbar_output F
  have hsp := phaseOf_spec
  obtain ⟨hA0, hB0, hC0, hD0⟩ := J_nonneg F
  obtain ⟨hA1, hB1, hC1, hD1⟩ := J_le F
  have hI (i : Fin 16) (t : ℝ) := Tbar_integrable F i 0 t
  have hs (i : Fin 16) (hi : i ≠ 2) : startAct c i = 0 := by simp [startAct, hi]
  -- silent before the response
  have silent (i : Fin 16) (hi : i ≠ 2) (a : ℝ) (k : Fin 7)
      (hz : ∀ w, 0 < w → w < a → Tbar c i w = 0) :
      ∀ t ∈ Icc 0 a, xbar c i t = 0 := by
    intro t ht
    have h := expConv_held (x₀ := startAct c i) (c := 0) le_rfl ht.1 (hI i t)
      fun w hw ↦ hz w hw.1 (hw.2.trans_le ht.2)
    change xbar c i t = _ at h
    rw [h, expConv_zero, hs i hi]; simp
  have pre1 (i : Fin 16) (hi : i = 12 ∨ i = 13) : ∀ w, 0 < w → w < 2 * dd → Tbar c i w = 0 := by
    intro w _ hw
    have hk : phaseOf w ≠ 2 := fun h ↦ by have := ((hsp w).2.2.1 h).1; linarith
    rcases hi with rfl | rfl
    · exact (hT w).1 hk
    · exact (hT w).2.1 hk
  have pre2 (i : Fin 16) (hi : i = 14 ∨ i = 15) :
      ∀ w, 0 < w → w < 4 * dd + 11 → Tbar c i w = 0 := by
    intro w _ hw
    have hk : phaseOf w ≠ 6 := fun h ↦ by have := (hsp w).2.2.2.2.2.2 h; linarith
    rcases hi with rfl | rfl
    · exact (hT w).2.2.1 hk
    · exact (hT w).2.2.2.1 hk
  have s12 := silent 12 (by decide) _ 0 (pre1 12 (Or.inl rfl))
  have s13 := silent 13 (by decide) _ 0 (pre1 13 (Or.inr rfl))
  have s14 := silent 14 (by decide) _ 0 (pre2 14 (Or.inl rfl))
  have s15 := silent 15 (by decide) _ 0 (pre2 15 (Or.inr rfl))
  have r1 (t : ℝ) (ht : t ∈ Icc (2 * dd) (2 * dd + 1)) :
      xbar c 12 t = respRef c.JA (c.JA + c.JB) c.g (t - 2 * dd) ∧
      xbar c 13 t = respRef c.JB (c.JB + c.JA) c.g (t - 2 * dd) := by
    constructor
    · exact expConv_response (by linarith) ht.1 (hI 12 t) (s12 _ ⟨by linarith, le_rfl⟩)
        fun w hw ↦ (hT w).2.2.2.2.1 (phaseOf_2 hw.1.le (hw.2.trans_le ht.2))
    · exact expConv_response (by linarith) ht.1 (hI 13 t) (s13 _ ⟨by linarith, le_rfl⟩)
        fun w hw ↦ (hT w).2.2.2.2.2.1 (phaseOf_2 hw.1.le (hw.2.trans_le ht.2))
  have mg := response_margins (g := c.g) (K := F.K) (ΔJ := 0) (Jw := c.JA) (Jr := c.JB)
    (by linarith [F.g_low]) (by linarith [F.g_high]) F.K_gt F.pre hA1 hB0 hB1
    (by linarith [F.leadAB, F.dJ_pos]) le_rfl
  refine ⟨fun t ht ↦ ⟨s12 t ht, s13 t ht⟩, r1, fun t ht ↦ ?_,
    fun t ht ↦ ⟨s14 t ht, s15 t ht⟩, fun t ht ↦ ⟨?_, ?_⟩⟩
  · have hend := r1 (2 * dd + 1) ⟨by linarith, le_rfl⟩
    rw [show 2 * dd + 1 - 2 * dd = 1 by ring] at hend
    have u1 := mg.2.2.2.2 1 ⟨zero_le_one, le_rfl⟩ c.JA c.JB hA0 hA1 hB0 hB1
    have u2 := mg.2.2.2.2 1 ⟨zero_le_one, le_rfl⟩ c.JB c.JA hB0 hB1 hA0 hA1
    have hgh : 0 ≤ 2 / 3 - c.g := by linarith [F.g_high]
    have he1 : (2 / 3 - c.g) * (1 - exp (-1)) ≤ 2 / 3 - c.g := by
      nlinarith [exp_pos (-1)]
    have post (i : Fin 16) (hi : i = 12 ∨ i = 13) (hb : xbar c i (2 * dd + 1) ≤ 2 / 3 - c.g) :
        xbar c i t ≤ (2 / 3 - c.g) * exp (-(t - (2 * dd + 1))) := by
      have h := expConv_held (x₀ := startAct c i) (c := 0) (a := 2 * dd + 1) (by linarith) ht
        (hI i t) fun w hw ↦ by
          have hk : phaseOf w ≠ 2 := fun h ↦ by have := ((hsp w).2.2.1 h).2; linarith [hw.1]
          rcases hi with rfl | rfl
          · exact (hT w).1 hk
          · exact (hT w).2.1 hk
      change xbar c i t = _ at h
      rw [h, show expConv 1 (startAct c i) (Tbar c i) (2 * dd + 1) = xbar c i (2 * dd + 1)
        from rfl]
      nlinarith [exp_pos (-(t - (2 * dd + 1)))]
    exact ⟨post 12 (Or.inl rfl) (by rw [hend.1]; linarith),
      post 13 (Or.inr rfl) (by rw [hend.2]; linarith)⟩
  · exact expConv_response (by linarith) ht (hI 14 t) (s14 _ ⟨by linarith, le_rfl⟩)
      fun w hw ↦ (hT w).2.2.2.2.2.2.1 (phaseOf_6 hw.1.le)
  · exact expConv_response (by linarith) ht (hI 15 t) (s15 _ ⟨by linarith, le_rfl⟩)
      fun w hw ↦ (hT w).2.2.2.2.2.2.2 (phaseOf_6 hw.1.le)

end
end MindFormal.A737AllaisWitness
