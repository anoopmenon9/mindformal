import MindFormal.Chapters.Ch13.A737AllaisWitness.Consistency

set_option linter.style.header false

/-! The calendar input, the prepared links (one common money-to-response rule
and one common task inhibition), and the exact design identity: the designed
supports are the positive parts of the reference raw inputs at every time. -/
namespace MindFormal.A737AllaisWitness
noncomputable section
open Set Real MeasureTheory A730ValueChoice A730ValueChoice.Coefficients DescriptionWeightsAlgebra

variable (c : Cal)

/-- The calendar input of each phase: every non-output content receives its
designed support; an offered output receives the response input `1 + 4x_task`. -/
def phaseInput (k : Fin 7) (t : ℝ) (i : Fin 16) : ℝ :=
  if i = 12 ∨ i = 13 then (if k = 2 then 1 + 4 * xbar c 2 t else 0)
  else if i = 14 ∨ i = 15 then (if k = 6 then 1 + 4 * xbar c 2 t else 0)
  else phaseSupport c k t i

def ubar (t : ℝ) (i : Fin 16) : ℝ := piece (fun k s ↦ phaseInput c k s i) t

/-- The prepared links: each output receives its option's outcome codes at
`G(m)/(χϑ)` (one common rule, zero for zero gain) and the task cue at `−4`. -/
def Wbar (i j : Fin 16) : ℝ :=
  if j = 2 ∧ (i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) then -4
  else if i = 12 ∧ j = 4 then c.coef c.Gs
  else if i = 13 ∧ j = 5 then c.coef c.Gh
  else if i = 13 ∧ j = 6 then c.coef c.Gs
  else if i = 13 ∧ j = 7 then c.coef 0
  else if i = 14 ∧ j = 8 then c.coef c.Gs
  else if i = 14 ∧ j = 9 then c.coef 0
  else if i = 15 ∧ j = 10 then c.coef c.Gh
  else if i = 15 ∧ j = 11 then c.coef 0
  else 0

/-- The reference raw input: drive equal to the calendar input, no residue,
the prepared links on the reference activities. -/
def rawbar (t : ℝ) (j : Fin 16) : ℝ := ubar c t j + ∑ l, Wbar c j l * xbar c l t

variable {c}

theorem coef_zero : c.coef 0 = 0 := by simp [Cal.coef]

theorem ubar_eq (t : ℝ) (i : Fin 16) : ubar c t i = phaseInput c (phaseOf t) t i := piece_eq _ t

theorem row_sums (x : Fin 16 → ℝ) :
    (∀ j : Fin 16, j.val < 12 → ∑ l, Wbar c j l * x l = 0) ∧
    ∑ l, Wbar c 12 l * x l = c.coef c.Gs * x 4 - 4 * x 2 ∧
    ∑ l, Wbar c 13 l * x l = c.coef c.Gh * x 5 + c.coef c.Gs * x 6 - 4 * x 2 ∧
    ∑ l, Wbar c 14 l * x l = c.coef c.Gs * x 8 - 4 * x 2 ∧
    ∑ l, Wbar c 15 l * x l = c.coef c.Gh * x 10 - 4 * x 2 := by
  refine ⟨fun j hj ↦ ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases j <;> simp_all [Wbar]
  · simp [Wbar, Fin.sum_univ_succ]; ring
  · simp [Wbar, Fin.sum_univ_succ, coef_zero]; ring
  · simp [Wbar, Fin.sum_univ_succ, coef_zero]; ring
  · simp [Wbar, Fin.sum_univ_succ, coef_zero]; ring

/-- The task cue inhibits each output outside its own response: its row is
nonpositive there. -/
theorem inhibition (F : Facts c) {t : ℝ} (ht : 0 ≤ t) :
    (phaseOf t ≠ 2 → c.coef c.Gs * xbar c 4 t - 4 * xbar c 2 t ≤ 0) ∧
    (phaseOf t ≠ 2 → c.coef c.Gh * xbar c 5 t + c.coef c.Gs * xbar c 6 t - 4 * xbar c 2 t ≤ 0) ∧
    (phaseOf t ≠ 6 → c.coef c.Gs * xbar c 8 t - 4 * xbar c 2 t ≤ 0) ∧
    (phaseOf t ≠ 6 → c.coef c.Gh * xbar c 10 t - 4 * xbar c 2 t ≤ 0) := by
  have hd := dd_pos
  have hχ := chi_pos F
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
  obtain ⟨hA0, hB0, hC0, hD0⟩ := J_nonneg F
  obtain ⟨hA1, hB1, hC1, hD1⟩ := J_le F
  have hR := retained_rows F
  obtain ⟨tl1, tl2⟩ := task_lower F
  have hinh := F.inhibit
  have hret : ret ^ 2 = exp (-(2 * dd)) := by
    rw [← exp_neg_dd, ← exp_nat_mul]; ring_nf
  have hcoef (G : ℝ) (hG : 0 ≤ G) : 0 ≤ c.coef G := by simp only [Cal.coef]; positivity
  have hcap (G w : ℝ) : c.coef G * (c.χ * w * (1 - ret)) = G * w := by
    simp only [Cal.coef, ret]; field_simp; ring
  have hGs := F.Gs_nonneg
  have hGh := F.Gh_nonneg
  -- the task cue before the second problem's response: at least `χ ret²`
  have early (s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ 2 * dd) : 1 ≤ 4 * xbar c 2 s := by
    have h1 := tl1 s hs0
    have h2 : exp (-(2 * dd)) ≤ exp (-s) := exp_le_exp.mpr (by linarith)
    rw [← hret] at h2
    nlinarith [sq_nonneg ret]
  -- after the first problem's onset: the decayed bound
  have late (s : ℝ) (hs : 2 * dd ≤ s) : exp (-(s - 2 * dd)) ≤ 4 * xbar c 2 s := by
    have h1 := tl1 s (by linarith)
    have e : exp (-s) = ret ^ 2 * exp (-(s - 2 * dd)) := by rw [hret, ← exp_add]; ring_nf
    rw [e] at h1
    have : 1 ≤ 4 * c.χ * ret ^ 2 := by nlinarith
    nlinarith [exp_pos (-(s - 2 * dd))]
  -- during the second problem's readings: the blank's restoration
  have second (s : ℝ) (hs1 : 2 * dd + 11 ≤ s) (hs2 : s ≤ 4 * dd + 11) : 1 ≤ 4 * xbar c 2 s := by
    have h1 := tl2 s hs1
    have h2 : exp (-(2 * dd)) ≤ exp (-(s - (2 * dd + 11))) := exp_le_exp.mpr (by linarith)
    rw [← hret] at h2
    have h10 := exp_neg_ten
    have : c.χ * (1 - 1 / 1000) * ret ^ 2 ≤
        c.χ * (1 - exp (-10)) * exp (-(s - (2 * dd + 11))) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hχ.le) h2 (by positivity)
      exact mul_nonneg hχ.le (by linarith)
    nlinarith
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases le_or_gt t (2 * dd) with h1 | h1
    · have hb := (p4.2.1 t ht).2
      have := mul_le_mul_of_nonneg_left hb (hcoef c.Gs hGs)
      rw [hcap, F.w11, mul_one] at this
      have hs1 : c.Gs ≤ 1 := by
        have := F.SA_eq; simp only [Cal.SA, F.w11, one_mul] at this; linarith
      linarith [early t ht h1]
    · rw [hR.1 t h1.le]
      have := late t h1.le
      nlinarith [exp_pos (-(t - 2 * dd))]
  · rcases le_or_gt t (2 * dd) with h1 | h1
    · have h5 := mul_le_mul_of_nonneg_left (p5.2.1 t ht).2 (hcoef c.Gh hGh)
      have h6 := mul_le_mul_of_nonneg_left (p6.2.1 t ht).2 (hcoef c.Gs hGs)
      rw [hcap] at h5 h6
      have hSB := F.SB_le
      simp only [Cal.SB] at hSB
      linarith [early t ht h1]
    · rw [hR.2.1 t h1.le]
      have := late t h1.le
      nlinarith [exp_pos (-(t - 2 * dd))]
  · have hlt : t < 4 * dd + 11 := by
      by_contra hc; exact h (phaseOf_6 (not_lt.mp hc))
    rcases le_or_gt t (2 * dd + 11) with h1 | h1
    · rw [p8.2.2 t ⟨ht, h1⟩, mul_zero]; linarith [task_nonneg F ht]
    · have h8 := mul_le_mul_of_nonneg_left (p8.2.1 t ht).2 (hcoef c.Gs hGs)
      rw [hcap] at h8
      have hSC := F.SC_le
      simp only [Cal.SC] at hSC
      linarith [second t h1.le hlt.le]
  · have hlt : t < 4 * dd + 11 := by
      by_contra hc; exact h (phaseOf_6 (not_lt.mp hc))
    rcases le_or_gt t (3 * dd + 11) with h1 | h1
    · rw [p10.2.2 t ⟨ht, h1⟩, mul_zero]; linarith [task_nonneg F ht]
    · have h10 := mul_le_mul_of_nonneg_left (p10.2.1 t ht).2 (hcoef c.Gh hGh)
      rw [hcap] at h10
      have hSD := F.SD_le
      simp only [Cal.SD] at hSD
      linarith [second t (by linarith) hlt.le]

theorem phaseSupport_outputs_zero (k : Fin 7) (t : ℝ) :
    (k ≠ 2 → phaseSupport c k t 12 = 0 ∧ phaseSupport c k t 13 = 0) ∧
    (k ≠ 6 → phaseSupport c k t 14 = 0 ∧ phaseSupport c k t 15 = 0) := by
  fin_cases k <;> simp [phaseSupport]

theorem phase_outputs (t : ℝ) :
    phaseInput c 2 t 12 = 1 + 4 * xbar c 2 t ∧ phaseInput c 2 t 13 = 1 + 4 * xbar c 2 t ∧
    phaseInput c 6 t 14 = 1 + 4 * xbar c 2 t ∧ phaseInput c 6 t 15 = 1 + 4 * xbar c 2 t ∧
    phaseSupport c 2 t 12 = 1 + c.JA * exp (-(t - 2 * dd)) ∧
    phaseSupport c 2 t 13 = 1 + c.JB * exp (-(t - 2 * dd)) ∧
    phaseSupport c 6 t 14 = 1 + c.JC * exp (-(t - (4 * dd + 11))) ∧
    phaseSupport c 6 t 15 = 1 + c.JD * exp (-(t - (4 * dd + 11))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [phaseInput, phaseSupport]

theorem phase_outputs_off {k : Fin 7} (t : ℝ) :
    (k ≠ 2 → phaseInput c k t 12 = 0 ∧ phaseInput c k t 13 = 0) ∧
    (k ≠ 6 → phaseInput c k t 14 = 0 ∧ phaseInput c k t 15 = 0) := by
  constructor <;> intro h <;> simp [phaseInput, h]

/-- The design identity: at every nonnegative time each designed support is
the positive part of the reference raw input. -/
theorem design_identity (F : Facts c) {t : ℝ} (ht : 0 ≤ t) (j : Fin 16) :
    max (rawbar c t j) 0 = zbar c t j := by
  have hR := retained_rows F
  have hI := inhibition F ht
  obtain ⟨hrow, r12, r13, r14, r15⟩ := row_sums (c := c) (fun l ↦ xbar c l t)
  have hsp := phaseOf_spec t
  obtain ⟨hA0, hB0, hC0, hD0⟩ := J_nonneg F
  rw [rawbar, ubar_eq, zbar_eq]
  have hnn := phaseSupport_nonneg c (J_nonneg F) (phaseOf t) t j
  have hcases : j.val < 12 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by
    fin_cases j <;> simp
  rcases hcases with hj | rfl | rfl | rfl | rfl
  · rw [hrow j hj]
    have hne : ¬ (j = 12 ∨ j = 13) ∧ ¬ (j = 14 ∨ j = 15) := by
      constructor <;> rintro (rfl | rfl) <;> simp at hj
    simp only [phaseInput, hne.1, hne.2, ite_false, add_zero]
    exact max_eq_left hnn
  · rw [r12]
    by_cases h : phaseOf t = 2
    · have hx := hR.1 t (hsp.2.2.1 h).1
      have hp := mul_nonneg hA0 (exp_pos (-(t - 2 * dd))).le
      rw [h, (phase_outputs t).1, (phase_outputs t).2.2.2.2.1, max_eq_left (by linarith)]
      linarith
    · rw [((phaseSupport_outputs_zero (c := c) _ t).1 h).1,
        ((phase_outputs_off (c := c) t).1 h).1]
      exact max_eq_right (by linarith [hI.1 h])
  · rw [r13]
    by_cases h : phaseOf t = 2
    · have hx := hR.2.1 t (hsp.2.2.1 h).1
      have hp := mul_nonneg hB0 (exp_pos (-(t - 2 * dd))).le
      rw [h, (phase_outputs t).2.1, (phase_outputs t).2.2.2.2.2.1, max_eq_left (by linarith)]
      linarith
    · rw [((phaseSupport_outputs_zero (c := c) _ t).1 h).2,
        ((phase_outputs_off (c := c) t).1 h).2]
      exact max_eq_right (by linarith [hI.2.1 h])
  · rw [r14]
    by_cases h : phaseOf t = 6
    · have hx := hR.2.2.1 t (hsp.2.2.2.2.2.2 h)
      have hp := mul_nonneg hC0 (exp_pos (-(t - (4 * dd + 11)))).le
      rw [h, (phase_outputs t).2.2.1, (phase_outputs t).2.2.2.2.2.2.1, max_eq_left (by linarith)]
      linarith
    · rw [((phaseSupport_outputs_zero (c := c) _ t).2 h).1,
        ((phase_outputs_off (c := c) t).2 h).1]
      exact max_eq_right (by linarith [hI.2.2.1 h])
  · rw [r15]
    by_cases h : phaseOf t = 6
    · have hx := hR.2.2.2 t (hsp.2.2.2.2.2.2 h)
      have hp := mul_nonneg hD0 (exp_pos (-(t - (4 * dd + 11)))).le
      rw [h, (phase_outputs t).2.2.2.1, (phase_outputs t).2.2.2.2.2.2.2, max_eq_left (by linarith)]
      linarith
    · rw [((phaseSupport_outputs_zero (c := c) _ t).2 h).2,
        ((phase_outputs_off (c := c) t).2 h).2]
      exact max_eq_right (by linarith [hI.2.2.2 h])

end
end MindFormal.A737AllaisWitness
