import MindFormal.Chapters.Ch13.A737AllaisWitness.Calendar

set_option linter.style.header false

/-! The two calibrations' numerical facts: the weights from the complete
fields, the scores, retained scores and leads, inhibition and race margins. -/
namespace MindFormal.A737AllaisWitness
noncomputable section
open Set Real A730ValueChoice A730ValueChoice.Coefficients DescriptionWeightsAlgebra

/-- The required numerical certificate of one calibration. -/
structure Facts (c : Cal) where
  g_low : 1 / 20 < c.g
  g_high : c.g < 1 / 5
  Gs_nonneg : 0 ≤ c.Gs
  Gh_nonneg : 0 ≤ c.Gh
  w11 : c.w 1 1 = 1
  SB_le : c.SB ≤ 1
  SC_le : c.SC ≤ 1
  SD_le : c.SD ≤ 1
  SA_eq : c.SA = 1
  inhibit : 1 ≤ 4 * c.χ * ret ^ 2 * (1 - 1 / 1000)
  dJ : ℝ
  dJ_pos : 0 < dJ
  leadAB : dJ ≤ c.JA - c.JB
  leadDC : dJ ≤ c.JD - c.JC
  K : ℝ
  K_gt : 1 < K
  K_log : log K ≤ 1
  pre : (2 / 3 - c.g) * (1 - 1 / K) ≤ 1 / 40
  deadline : 1 / 20 + 1 / 10 ^ 6 < (1 / 5 - c.g) * (5 / 8)
  lead : 2 * (1 / 10 ^ 6) < dJ * (1 - 1 / K) / 15

theorem log_le_one_of {K : ℝ} (h0 : 0 < K) (h : K ≤ 2) : log K ≤ 1 := by
  have := log_le_sub_one_of_pos h0; linarith

theorem cal1_weights :
    cal1.w 1 1 = 1 ∧ cal1.w 3 (10 / 100) = 11 / 126 ∧ cal1.w 3 (89 / 100) = 5 / 7 ∧
    cal1.w 2 (11 / 100) = 28 / 231 ∧ cal1.w 2 (10 / 100) = 26 / 231 := by
  obtain ⟨-, -, -, -, h11, h210, h211, -, h310, h389, -⟩ := ac7_values
  have hχ : cal1.χ = 21 / 50 := by norm_num [Cal.χ, cal1]
  simp only [Cal.w, hχ, show cal1.g = 2 / 25 from rfl]
  exact ⟨h11, h310, h389, h211, h210⟩

def facts1 : Facts cal1 := by
  obtain ⟨h11, h310, h389, h211, h210⟩ := cal1_weights
  have hχ : cal1.χ = 21 / 50 := by norm_num [Cal.χ, cal1]
  refine {
    g_low := by norm_num [cal1]
    g_high := by norm_num [cal1]
    Gs_nonneg := by norm_num [cal1]
    Gh_nonneg := by norm_num [cal1]
    w11 := h11
    SB_le := by simp only [Cal.SB, h310, h389]; norm_num [cal1]
    SC_le := by simp only [Cal.SC, h211]; norm_num [cal1]
    SD_le := by simp only [Cal.SD, h210]; norm_num [cal1]
    SA_eq := by simp only [Cal.SA, h11]; norm_num [cal1]
    inhibit := by rw [hχ]; norm_num [ret]
    dJ := 907 / 13860
    dJ_pos := by norm_num
    leadAB := by simp only [Cal.JA, Cal.JB, Cal.SA, Cal.SB, h11, h310, h389]; norm_num [cal1, ret]
    leadDC := by simp only [Cal.JD, Cal.JC, Cal.SD, Cal.SC, h210, h211]; norm_num [cal1, ret]
    K := 184 / 179
    K_gt := by norm_num
    K_log := log_le_one_of (by norm_num) (by norm_num)
    pre := by norm_num [cal1]
    deadline := by norm_num [cal1]
    lead := by norm_num }

theorem cal2_weights :
    cal2.w 1 1 = 1 ∧ cal2.w 3 (10 / 100) = 1 / 93 ∧ cal2.w 3 (89 / 100) = 107 / 155 ∧
    cal2.w 2 (11 / 100) = 81 / 1705 ∧ cal2.w 2 (10 / 100) = 13 / 341 ∧
    cal2.w 3 (1 / 100) = 0 := by
  have hχ : cal2.χ = 31 / 80 := by norm_num [Cal.χ, cal2]
  simp only [Cal.w, hχ, show cal2.g = 9 / 80 from rfl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fam_active (by norm_num [famPool])]; norm_num [famPool]
  · rw [fam_active (by norm_num [famPool])]; norm_num [famPool]
  · rw [fam_active (by norm_num [famPool])]; norm_num [famPool]
  · rw [fam_active (by norm_num [famPool])]; norm_num [famPool]
  · rw [fam_active (by norm_num [famPool])]; norm_num [famPool]
  · simp only [fam, DescriptionWeightsAlgebra.read]; norm_num [famPool]

def facts2 : Facts cal2 := by
  obtain ⟨h11, h310, h389, h211, h210, -⟩ := cal2_weights
  have hχ : cal2.χ = 31 / 80 := by norm_num [Cal.χ, cal2]
  refine {
    g_low := by norm_num [cal2]
    g_high := by norm_num [cal2]
    Gs_nonneg := by norm_num [cal2]
    Gh_nonneg := by norm_num [cal2]
    w11 := h11
    SB_le := by simp only [Cal.SB, h310, h389]; norm_num [cal2]
    SC_le := by simp only [Cal.SC, h211]; norm_num [cal2]
    SD_le := by simp only [Cal.SD, h210]; norm_num [cal2]
    SA_eq := by simp only [Cal.SA, h11]; norm_num [cal2]
    inhibit := by rw [hχ]; norm_num [ret]
    dJ := 1939 / 13640
    dJ_pos := by norm_num
    leadAB := by simp only [Cal.JA, Cal.JB, Cal.SA, Cal.SB, h11, h310, h389]; norm_num [cal2, ret]
    leadDC := by simp only [Cal.JD, Cal.JC, Cal.SD, Cal.SC, h210, h211]; norm_num [cal2, ret]
    K := 71 / 69
    K_gt := by norm_num
    K_log := log_le_one_of (by norm_num) (by norm_num)
    pre := by norm_num [cal2]
    deadline := by norm_num [cal2]
    lead := by norm_num }

end
end MindFormal.A737AllaisWitness
