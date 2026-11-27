import MindFormal.Chapters.Ch13.A730ValueChoice.AllaisFields
import MindFormal.Tools.A737AllaisWitness.Margins

set_option linter.style.header false

/-! The original pair's two-problem questionnaire: a common calibration, the
sixteen contents, the calendar of phases and the designed complete supports.

Contents: `0, 1` the two primary ports; `2` the task cue; `3` the neutral
background; `4` A_o's 100; `5, 6, 7` B_o's 500, 100, 0; `8, 9` C_o's 100, 0;
`10, 11` D_o's 500, 0; `12–15` the four outputs A, B, C, D.

Phases: read A_o `[0, d)`, read B_o `[d, 2d)`, respond `[2d, 2d+1)`, blank
`[2d+1, 2d+11)`, read C_o `[2d+11, 3d+11)`, read D_o `[3d+11, 4d+11)`,
respond `[4d+11, …)`, with `d = log(200/199)`. -/
namespace MindFormal.A737AllaisWitness
noncomputable section
open Set Real A730ValueChoice A730ValueChoice.Coefficients DescriptionWeightsAlgebra

/-- Retention and exposure of one reading of duration `d`. -/
def ret : ℝ := 199 / 200
def dd : ℝ := log (200 / 199)

theorem dd_pos : 0 < dd := log_pos (by norm_num)
theorem exp_neg_dd : exp (-dd) = ret := by
  rw [dd, exp_neg, exp_log (by norm_num)]; norm_num [ret]
theorem dd_small : dd ≤ 1 / 199 := by
  have h := log_le_sub_one_of_pos (show (0 : ℝ) < 200 / 199 by norm_num)
  rw [dd]; linarith [show (200 : ℝ) / 199 - 1 = 1 / 199 by norm_num]

/-- A common calibration: the activity threshold and the common money reads
of 100 and 500 million; zero gain reads zero. -/
structure Cal where
  g : ℝ
  Gs : ℝ
  Gh : ℝ

namespace Cal
variable (c : Cal)

/-- The one fixed activity unit, `(z∘ + z_p)/P₁ − g` at `z∘ = 1, z_p = 4, L = 5`. -/
def χ : ℝ := 1 / 2 - c.g
/-- The complete-field description weight. -/
def w (m : ℕ) (p : ℝ) : ℝ := fam 1 4 5 c.g c.χ m p
def SA : ℝ := c.w 1 1 * c.Gs
def SB : ℝ := c.w 3 (10 / 100) * c.Gh + c.w 3 (89 / 100) * c.Gs
def SC : ℝ := c.w 2 (11 / 100) * c.Gs
def SD : ℝ := c.w 2 (10 / 100) * c.Gh
/-- Retained scores: A_o and C_o are read first, B_o and D_o second. -/
def JA : ℝ := ret * c.SA
def JB : ℝ := c.SB
def JC : ℝ := ret * c.SC
def JD : ℝ := c.SD
/-- The common money-to-response rule `G(m)/(χϑ)`, `ϑ = 1 − d_ret = 1/200`. -/
def coef (G : ℝ) : ℝ := 200 * G / c.χ

end Cal

/-- The ζ = 1 calibration at the (AC7) field. -/
def cal1 : Cal := ⟨2 / 25, 1, 5 / 3⟩
/-- The second common field with linear money. -/
def cal2 : Cal := ⟨9 / 80, 1, 5⟩

/-- The nested phase selector. -/
def piece (f : Fin 7 → ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < dd then f 0 t else if t < 2 * dd then f 1 t else if t < 2 * dd + 1 then f 2 t
  else if t < 2 * dd + 11 then f 3 t else if t < 3 * dd + 11 then f 4 t
  else if t < 4 * dd + 11 then f 5 t else f 6 t

theorem piece_measurable {f : Fin 7 → ℝ → ℝ} (hf : ∀ k, Measurable (f k)) :
    Measurable (piece f) := by
  unfold piece
  refine Measurable.ite measurableSet_Iio (hf 0) ?_
  refine Measurable.ite measurableSet_Iio (hf 1) ?_
  refine Measurable.ite measurableSet_Iio (hf 2) ?_
  refine Measurable.ite measurableSet_Iio (hf 3) ?_
  refine Measurable.ite measurableSet_Iio (hf 4) ?_
  exact Measurable.ite measurableSet_Iio (hf 5) (hf 6)

theorem piece_0 {f : Fin 7 → ℝ → ℝ} {t : ℝ} (h : t < dd) : piece f t = f 0 t := by
  simp [piece, h]
theorem piece_1 {f : Fin 7 → ℝ → ℝ} {t : ℝ} (h1 : dd ≤ t) (h2 : t < 2 * dd) :
    piece f t = f 1 t := by
  simp [piece, not_lt.mpr h1, h2]
theorem piece_2 {f : Fin 7 → ℝ → ℝ} {t : ℝ} (h1 : 2 * dd ≤ t) (h2 : t < 2 * dd + 1) :
    piece f t = f 2 t := by
  have := dd_pos
  simp [piece, not_lt.mpr (show dd ≤ t by linarith), not_lt.mpr h1, h2]
theorem piece_3 {f : Fin 7 → ℝ → ℝ} {t : ℝ} (h1 : 2 * dd + 1 ≤ t) (h2 : t < 2 * dd + 11) :
    piece f t = f 3 t := by
  have := dd_pos
  simp [piece, not_lt.mpr (show dd ≤ t by linarith), not_lt.mpr (show 2 * dd ≤ t by linarith),
    not_lt.mpr h1, h2]
theorem piece_4 {f : Fin 7 → ℝ → ℝ} {t : ℝ} (h1 : 2 * dd + 11 ≤ t) (h2 : t < 3 * dd + 11) :
    piece f t = f 4 t := by
  have := dd_pos
  simp [piece, not_lt.mpr (show dd ≤ t by linarith), not_lt.mpr (show 2 * dd ≤ t by linarith),
    not_lt.mpr (show 2 * dd + 1 ≤ t by linarith), not_lt.mpr h1, h2]
theorem piece_5 {f : Fin 7 → ℝ → ℝ} {t : ℝ} (h1 : 3 * dd + 11 ≤ t) (h2 : t < 4 * dd + 11) :
    piece f t = f 5 t := by
  have := dd_pos
  simp [piece, not_lt.mpr (show dd ≤ t by linarith), not_lt.mpr (show 2 * dd ≤ t by linarith),
    not_lt.mpr (show 2 * dd + 1 ≤ t by linarith), not_lt.mpr (show 2 * dd + 11 ≤ t by linarith),
    not_lt.mpr h1, h2]
theorem piece_6 {f : Fin 7 → ℝ → ℝ} {t : ℝ} (h1 : 4 * dd + 11 ≤ t) : piece f t = f 6 t := by
  have := dd_pos
  simp [piece, not_lt.mpr (show dd ≤ t by linarith), not_lt.mpr (show 2 * dd ≤ t by linarith),
    not_lt.mpr (show 2 * dd + 1 ≤ t by linarith), not_lt.mpr (show 2 * dd + 11 ≤ t by linarith),
    not_lt.mpr (show 3 * dd + 11 ≤ t by linarith), not_lt.mpr h1]

/-- The designed complete transformed supports of each phase: every described
outcome has `1 + 4p` while its description is read, the background `4` while
reading, the task cue `1/2` throughout, and an offered output `1 + J e^{−τ}`
during its response. -/
def phaseSupport (c : Cal) (k : Fin 7) (t : ℝ) : Fin 16 → ℝ :=
  match k with
  | 0 => ![0, 0, 1 / 2, 4, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1 => ![0, 0, 1 / 2, 4, 0, 7 / 5, 114 / 25, 26 / 25, 0, 0, 0, 0, 0, 0, 0, 0]
  | 2 => ![0, 0, 1 / 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 + c.JA * exp (-(t - 2 * dd)),
      1 + c.JB * exp (-(t - 2 * dd)), 0, 0]
  | 3 => ![0, 0, 1 / 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 4 => ![0, 0, 1 / 2, 4, 0, 0, 0, 0, 36 / 25, 114 / 25, 0, 0, 0, 0, 0, 0]
  | 5 => ![0, 0, 1 / 2, 4, 0, 0, 0, 0, 0, 0, 7 / 5, 23 / 5, 0, 0, 0, 0]
  | 6 => ![0, 0, 1 / 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 + c.JC * exp (-(t - (4 * dd + 11))),
      1 + c.JD * exp (-(t - (4 * dd + 11)))]

def zbar (c : Cal) (t : ℝ) (i : Fin 16) : ℝ := piece (fun k s ↦ phaseSupport c k s i) t

set_option linter.flexible false in
theorem phaseSupport_measurable (c : Cal) (k : Fin 7) (i : Fin 16) :
    Measurable (fun s ↦ phaseSupport c k s i) := by
  fin_cases k <;> fin_cases i <;> simp [phaseSupport] <;> fun_prop

theorem zbar_measurable (c : Cal) (i : Fin 16) : Measurable (fun t ↦ zbar c t i) :=
  piece_measurable fun k ↦ phaseSupport_measurable c k i

end
end MindFormal.A737AllaisWitness
