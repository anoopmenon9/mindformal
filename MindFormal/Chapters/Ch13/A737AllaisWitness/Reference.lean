import MindFormal.Chapters.Ch13.A737AllaisWitness.Pools

set_option linter.style.header false

/-! The reference: Equation I's targets on the designed complete supports and
the activities they produce from the prepared start, by phase. -/
namespace MindFormal.A737AllaisWitness
noncomputable section
open Set Real MeasureTheory A730ValueChoice A730ValueChoice.Coefficients DescriptionWeightsAlgebra

variable (c : Cal)

/-- Equation I's reference target on the designed supports. -/
def Tbar (i : Fin 16) (t : ℝ) : ℝ := normalizedTarget (1 / 2) c.g (zbar c t) i
/-- The prepared start: the task cue at `χ`, every other content silent. -/
def startAct (i : Fin 16) : ℝ := if i = 2 then c.χ else 0
/-- The reference activity: Equation I's solution from the start. -/
def xbar (i : Fin 16) (t : ℝ) : ℝ := expConv 1 (startAct c i) (Tbar c i) t

variable {c}

theorem J_nonneg (F : Facts c) : 0 ≤ c.JA ∧ 0 ≤ c.JB ∧ 0 ≤ c.JC ∧ 0 ≤ c.JD := by
  have hχ : 0 < c.χ := by have := F.g_high; simp only [Cal.χ]; linarith
  have hw (m : ℕ) (p : ℝ) : 0 ≤ c.w m p := read_nonneg hχ
  have := F.Gs_nonneg; have := F.Gh_nonneg
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Cal.JA, Cal.JB, Cal.JC, Cal.JD, Cal.SA, Cal.SB,
    Cal.SC, Cal.SD, ret] <;> have := hw 1 1 <;> have := hw 3 (10 / 100) <;>
    have := hw 3 (89 / 100) <;> have := hw 2 (11 / 100) <;> have := hw 2 (10 / 100) <;> positivity

theorem J_le (F : Facts c) : c.JA ≤ 1 ∧ c.JB ≤ 1 ∧ c.JC ≤ 1 ∧ c.JD ≤ 1 := by
  have hSC : 0 ≤ c.SC := by
    have := (J_nonneg F).2.2.1; simp only [Cal.JC, ret] at this; linarith
  refine ⟨?_, F.SB_le, ?_, F.SD_le⟩
  · simp only [Cal.JA, F.SA_eq, ret]; norm_num
  · simp only [Cal.JC, ret]; nlinarith [F.SC_le]

theorem zbar_nonneg (F : Facts c) (t : ℝ) (i : Fin 16) : 0 ≤ zbar c t i := by
  rw [zbar_eq]; exact phaseSupport_nonneg c (J_nonneg F) _ t i

theorem zpool_pos (F : Facts c) (t : ℝ) : 0 < zpool c t := by
  have : 0 ≤ ∑ j, zbar c t j := Finset.sum_nonneg fun j _ ↦ zbar_nonneg F t j
  simp only [zpool, pool]; linarith

theorem Tbar_eq (t : ℝ) (i : Fin 16) :
    Tbar c i t = max (zbar c t i / zpool c t - c.g) 0 := rfl

theorem Tbar_nonneg (t : ℝ) (i : Fin 16) : 0 ≤ Tbar c i t := le_max_right _ _

theorem Tbar_zero (F : Facts c) {t : ℝ} {i : Fin 16} (h : zbar c t i = 0) : Tbar c i t = 0 := by
  rw [Tbar_eq, h, zero_div, zero_sub, max_eq_right]
  linarith [F.g_low]

theorem Tbar_le (F : Facts c) (t : ℝ) (i : Fin 16) : Tbar c i t ≤ 1 := by
  rw [Tbar_eq]
  have hP := zpool_pos F t
  have hz : zbar c t i ≤ zpool c t := by
    have := Finset.single_le_sum (fun j _ ↦ zbar_nonneg F t j) (Finset.mem_univ i)
    simp only [zpool, pool]; linarith
  have : zbar c t i / zpool c t ≤ 1 := (div_le_one hP).mpr hz
  exact max_le (by linarith [F.g_low]) zero_le_one

theorem Tbar_measurable (i : Fin 16) : Measurable (Tbar c i) := by
  have hz (j : Fin 16) := zbar_measurable c j
  have hs : Measurable fun t ↦ ∑ j, zbar c t j := Finset.measurable_sum _ fun j _ ↦ hz j
  unfold Tbar normalizedTarget pool
  exact (((hz i).div (measurable_const.add hs)).sub measurable_const).max measurable_const

theorem Tbar_integrable (F : Facts c) (i : Fin 16) (a b : ℝ) :
    IntervalIntegrable (Tbar c i) volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
    (Tbar_measurable i).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun t ↦ ?_
  change ‖Tbar c i t‖ ≤ ‖(1 : ℝ)‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Tbar_nonneg t i), abs_one]
  exact Tbar_le F t i

theorem xbar_continuous (F : Facts c) (i : Fin 16) : Continuous (xbar c i) := by
  unfold xbar expConv
  have hc : Continuous fun t ↦ ∫ w in (0 : ℝ)..t, exp (1 * w) * Tbar c i w :=
    intervalIntegral.continuous_primitive (fun a b ↦
      ((Tbar_integrable F i a b).continuousOn_mul
        (by fun_prop : Continuous fun w : ℝ ↦ exp (1 * w)).continuousOn)) 0
  fun_prop

/-! ### Targets by phase -/

theorem chi_pos (F : Facts c) : 0 < c.χ := by
  have := F.g_high; simp only [Cal.χ]; linarith

/-- In its own reading phase an outcome code's target is `χ w_m(p)`. -/
theorem Tbar_code (F : Facts c) (t : ℝ) :
    (phaseOf t = 0 → Tbar c 4 t = c.χ * c.w 1 1) ∧
    (phaseOf t = 1 → Tbar c 5 t = c.χ * c.w 3 (10 / 100)) ∧
    (phaseOf t = 1 → Tbar c 6 t = c.χ * c.w 3 (89 / 100)) ∧
    (phaseOf t = 4 → Tbar c 8 t = c.χ * c.w 2 (11 / 100)) ∧
    (phaseOf t = 5 → Tbar c 10 t = c.χ * c.w 2 (10 / 100)) := by
  have hχ := chi_pos F
  have hP := zpool_phase c t
  have key (z P : ℝ) (m : ℕ) (p : ℝ) (hz : z = 1 + 4 * p) (hPm : P = 9 + m) :
      max (z / P - c.g) 0 = c.χ * c.w m p := by
    simp only [Cal.w, fam, DescriptionWeightsAlgebra.read]
    rw [mul_div_cancel₀ _ hχ.ne', hz, hPm]
    congr 2; ring
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    rw [Tbar_eq, zbar_eq, h]
  · rw [hP.1 h]; exact key _ _ _ _ (by simp [phaseSupport]; norm_num) (by norm_num)
  · rw [hP.2.1 h]; exact key _ _ _ _ (by simp [phaseSupport]; norm_num) (by norm_num)
  · rw [hP.2.1 h]; exact key _ _ _ _ (by simp [phaseSupport]; norm_num) (by norm_num)
  · rw [hP.2.2.2.2.1 h]; exact key _ _ _ _ (by simp [phaseSupport]; norm_num) (by norm_num)
  · rw [hP.2.2.2.2.2.1 h]; exact key _ _ _ _ (by simp [phaseSupport]; norm_num) (by norm_num)

/-- Each code is silent outside its own reading phase. -/
theorem zbar_code_zero (t : ℝ) :
    (phaseOf t ≠ 0 → zbar c t 4 = 0) ∧ (phaseOf t ≠ 1 → zbar c t 5 = 0) ∧
    (phaseOf t ≠ 1 → zbar c t 6 = 0) ∧ (phaseOf t ≠ 4 → zbar c t 8 = 0) ∧
    (phaseOf t ≠ 5 → zbar c t 10 = 0) := by
  simp only [zbar_eq]
  generalize phaseOf t = k
  fin_cases k <;> simp [phaseSupport]

/-- The task cue's target: zero while reading, `χ` in the blank. -/
theorem Tbar_task (F : Facts c) (t : ℝ) :
    ((phaseOf t = 0 ∨ phaseOf t = 1 ∨ phaseOf t = 4 ∨ phaseOf t = 5) → Tbar c 2 t = 0) ∧
    (phaseOf t = 3 → Tbar c 2 t = c.χ) := by
  have hP := zpool_phase c t
  have hg := F.g_low
  have hz : zbar c t 2 = 1 / 2 := by
    rw [zbar_eq]; generalize phaseOf t = k; fin_cases k <;> simp [phaseSupport]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [Tbar_eq, hz]
    rcases h with h | h | h | h
    · rw [hP.1 h, max_eq_right (by linarith)]
    · rw [hP.2.1 h, max_eq_right (by linarith)]
    · rw [hP.2.2.2.2.1 h, max_eq_right (by linarith)]
    · rw [hP.2.2.2.2.2.1 h, max_eq_right (by linarith)]
  · rw [Tbar_eq, hz, hP.2.2.2.1 h, max_eq_left (by have := F.g_high; linarith)]
    simp [Cal.χ]

/-- Outputs: silent except in their own response, where the target is the
shared-pool response target. -/
theorem Tbar_output (F : Facts c) (t : ℝ) :
    (phaseOf t ≠ 2 → Tbar c 12 t = 0) ∧ (phaseOf t ≠ 2 → Tbar c 13 t = 0) ∧
    (phaseOf t ≠ 6 → Tbar c 14 t = 0) ∧ (phaseOf t ≠ 6 → Tbar c 15 t = 0) ∧
    (phaseOf t = 2 → Tbar c 12 t = respTarget c.JA (c.JA + c.JB) c.g (t - 2 * dd)) ∧
    (phaseOf t = 2 → Tbar c 13 t = respTarget c.JB (c.JB + c.JA) c.g (t - 2 * dd)) ∧
    (phaseOf t = 6 → Tbar c 14 t = respTarget c.JC (c.JC + c.JD) c.g (t - (4 * dd + 11))) ∧
    (phaseOf t = 6 → Tbar c 15 t = respTarget c.JD (c.JD + c.JC) c.g (t - (4 * dd + 11))) := by
  have hP := zpool_phase c t
  obtain ⟨hA0, hB0, hC0, hD0⟩ := J_nonneg F
  obtain ⟨hA1, hB1, hC1, hD1⟩ := J_le F
  have hz (k : Fin 7) (i : Fin 16) (hk : phaseOf t = k) (h : phaseSupport c k t i = 0) :
      Tbar c i t = 0 := Tbar_zero F (by rw [zbar_eq, hk, h])
  have resp {J J' τ : ℝ} (h0 : 0 ≤ J) (h1 : J ≤ 1) (h0' : 0 ≤ J') (h1' : J' ≤ 1) (hτ : 0 ≤ τ) :
      max ((1 + J * exp (-τ)) / (3 + (J + J') * exp (-τ)) - c.g) 0 =
        respTarget J (J + J') c.g τ := by
    have := (respTarget_range (g := c.g) h0 h1 h0' h1' hτ).1
    rw [respTarget] at this ⊢
    rw [max_eq_left (by linarith [F.g_high])]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
    fun h ↦ ?_⟩
  · exact Tbar_zero F (by rw [zbar_eq]; revert h; generalize phaseOf t = k; intro h
                          fin_cases k <;> simp_all [phaseSupport])
  · exact Tbar_zero F (by rw [zbar_eq]; revert h; generalize phaseOf t = k; intro h
                          fin_cases k <;> simp_all [phaseSupport])
  · exact Tbar_zero F (by rw [zbar_eq]; revert h; generalize phaseOf t = k; intro h
                          fin_cases k <;> simp_all [phaseSupport])
  · exact Tbar_zero F (by rw [zbar_eq]; revert h; generalize phaseOf t = k; intro h
                          fin_cases k <;> simp_all [phaseSupport])
  · have hτ := ((phaseOf_spec t).2.2.1 h).1
    rw [Tbar_eq, zbar_eq, h, hP.2.2.1 h]
    simpa [phaseSupport] using resp (τ := t - 2 * dd) hA0 hA1 hB0 hB1 (by linarith)
  · have hτ := ((phaseOf_spec t).2.2.1 h).1
    rw [Tbar_eq, zbar_eq, h, hP.2.2.1 h, add_comm c.JA c.JB]
    simpa [phaseSupport] using resp (τ := t - 2 * dd) hB0 hB1 hA0 hA1 (by linarith)
  · have hτ := (phaseOf_spec t).2.2.2.2.2.2 h
    rw [Tbar_eq, zbar_eq, h, hP.2.2.2.2.2.2 h]
    simpa [phaseSupport] using resp (τ := t - (4 * dd + 11)) hC0 hC1 hD0 hD1 (by linarith)
  · have hτ := (phaseOf_spec t).2.2.2.2.2.2 h
    rw [Tbar_eq, zbar_eq, h, hP.2.2.2.2.2.2 h, add_comm c.JC c.JD]
    simpa [phaseSupport] using resp (τ := t - (4 * dd + 11)) hD0 hD1 hC0 hC1 (by linarith)

end
end MindFormal.A737AllaisWitness
