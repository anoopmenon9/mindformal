import MindFormal.Tools.DescriptionWeightsAlgebra.Core
set_option linter.style.header false

/-! Allais's original pair as score algebra: the four description scores with
separable outcome coefficients and the zero-gain read kept, the exact
two-comparison test with and without division, the subcertainty budget, the
context-dependent replacement, and the support-and-load coefficient family
`read χ g (z∘ + z_p p) P_m`. Real algebra only; no mind object. -/
namespace MindFormal.A730ValueChoice
noncomputable section
open DescriptionWeightsAlgebra

/-- The eight outcome coefficients of the original pair: the sure 100 of
A_o; the 500, 100 and 0 of B_o; the 100 and 0 of C_o; the 500 and 0 of D_o. -/
structure Coefficients where
  As : ℝ
  Bh : ℝ
  Bs : ℝ
  Bz : ℝ
  Cs : ℝ
  Cz : ℝ
  Dh : ℝ
  Dz : ℝ

namespace Coefficients

/-- (AO1): separable scores, each outcome's coefficient times its amount's
one common read; `G0` is the read of zero gain. No certainty term exists. -/
def sA (w : Coefficients) (Gs : ℝ) : ℝ := w.As * Gs
def sB (w : Coefficients) (Gh Gs G0 : ℝ) : ℝ := w.Bh * Gh + w.Bs * Gs + w.Bz * G0
def sC (w : Coefficients) (Gs G0 : ℝ) : ℝ := w.Cs * Gs + w.Cz * G0
def sD (w : Coefficients) (Gh G0 : ℝ) : ℝ := w.Dh * Gh + w.Dz * G0

/-- Both original choices as strict score comparisons: A_o over B_o and
D_o over C_o. -/
def Pair (w : Coefficients) (Gh Gs G0 : ℝ) : Prop :=
  w.sB Gh Gs G0 < w.sA Gs ∧ w.sC Gs G0 < w.sD Gh G0

/-- One coefficient function at the tested probabilities; the sure outcome
takes `w 1`. -/
def common (w : ℝ → ℝ) : Coefficients :=
  ⟨w 1, w (10 / 100), w (89 / 100), w (1 / 100), w (11 / 100), w (89 / 100),
    w (10 / 100), w (90 / 100)⟩

/-- The undivided test: valid at zero or clipped coefficients. -/
theorem pair_iff_undivided (w : Coefficients) {Gh Gs G0 : ℝ} (h0 : G0 = 0) :
    w.Pair Gh Gs G0 ↔ w.Bh * Gh < (w.As - w.Bs) * Gs ∧ w.Cs * Gs < w.Dh * Gh := by
  subst h0
  simp only [Pair, sA, sB, sC, sD, mul_zero, add_zero]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- (AC4)/(AO3): with positive high-prize coefficients and a positive sure
read, the exact ratio test and its nonemptiness condition. -/
theorem pair_iff_ratio (w : Coefficients) {Gh Gs G0 : ℝ} (h0 : G0 = 0) (hGs : 0 < Gs)
    (hBh : 0 < w.Bh) (hDh : 0 < w.Dh) :
    (w.Pair Gh Gs G0 ↔ w.Cs / w.Dh < Gh / Gs ∧ Gh / Gs < (w.As - w.Bs) / w.Bh) ∧
    ((∃ R : ℝ, w.Cs / w.Dh < R ∧ R < (w.As - w.Bs) / w.Bh) ↔
      w.Bs + w.Bh / w.Dh * w.Cs < w.As) := by
  refine ⟨?_, ?_⟩
  · rw [pair_iff_undivided w h0, div_lt_div_iff₀ hDh hGs, div_lt_div_iff₀ hGs hBh]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · have key : w.Bs + w.Bh / w.Dh * w.Cs < w.As ↔ w.Cs * w.Bh < (w.As - w.Bs) * w.Dh := by
      rw [show w.Bh / w.Dh * w.Cs = w.Cs * w.Bh / w.Dh by ring, ← lt_sub_iff_add_lt',
        div_lt_iff₀ hDh]
    rw [key, ← div_lt_div_iff₀ hDh hBh]
    constructor
    · rintro ⟨R, h1, h2⟩
      exact h1.trans h2
    · intro h
      exact ⟨(w.Cs / w.Dh + (w.As - w.Bs) / w.Bh) / 2, by linarith, by linarith⟩

/-- (AO2): common separable weights, the exact interval, the subcertainty
budget, nonemptiness exactly at subcertainty, and the consequence-order
intersection, which nondecreasing weights make vacuous. -/
theorem common_pair (w : ℝ → ℝ) {Gh Gs G0 : ℝ} (h0 : G0 = 0) (hGs : 0 < Gs)
    (h10 : 0 < w (10 / 100)) :
    ((common w).Pair Gh Gs G0 ↔
      w (11 / 100) / w (10 / 100) < Gh / Gs ∧ Gh / Gs < (w 1 - w (89 / 100)) / w (10 / 100)) ∧
    ((common w).sA Gs - (common w).sB Gh Gs G0) + ((common w).sD Gh G0 - (common w).sC Gs G0) =
      Gs * (w 1 - w (89 / 100) - w (11 / 100)) ∧
    ((∃ R : ℝ, w (11 / 100) / w (10 / 100) < R ∧ R < (w 1 - w (89 / 100)) / w (10 / 100)) ↔
      w (89 / 100) + w (11 / 100) < w 1) ∧
    ((common w).Pair Gh Gs G0 ∧ 1 < Gh / Gs ↔
      max 1 (w (11 / 100) / w (10 / 100)) < Gh / Gs ∧
        Gh / Gs < (w 1 - w (89 / 100)) / w (10 / 100)) ∧
    (w (10 / 100) ≤ w (11 / 100) → 1 ≤ w (11 / 100) / w (10 / 100)) := by
  have hr : ((common w).Pair Gh Gs G0 ↔ w (11 / 100) / w (10 / 100) < Gh / Gs ∧
      Gh / Gs < (w 1 - w (89 / 100)) / w (10 / 100)) ∧
      ((∃ R : ℝ, w (11 / 100) / w (10 / 100) < R ∧ R < (w 1 - w (89 / 100)) / w (10 / 100)) ↔
        w (89 / 100) + w (10 / 100) / w (10 / 100) * w (11 / 100) < w 1) :=
    pair_iff_ratio (common w) h0 hGs h10 h10
  refine ⟨hr.1, ?_, ?_, ?_, ?_⟩
  · subst h0; simp only [common, sA, sB, sC, sD]; (try ring)
  · rw [hr.2, div_self h10.ne', one_mul]
  · rw [hr.1, max_lt_iff]; tauto
  · intro h; rw [le_div_iff₀ h10]; linarith

/-- Probability weights collapse the interval to `11/10` for every common
money read: no ratio satisfies both comparisons. -/
theorem probability_weights_collapse {c Gh Gs : ℝ} (hc : 0 < c) (hGs : 0 < Gs) :
    ¬ (common (fun p ↦ c * p)).Pair Gh Gs 0 := by
  have h10 : 0 < (fun p : ℝ ↦ c * p) (10 / 100) := by change 0 < c * (10 / 100); positivity
  rw [(common_pair (fun p ↦ c * p) rfl hGs h10).1]
  rintro ⟨h1, h2⟩
  have e1 : c * (11 / 100) / (c * (10 / 100)) = 11 / 10 := by field_simp
  have e2 : (c * 1 - c * (89 / 100)) / (c * (10 / 100)) = 11 / 10 := by field_simp; ring
  rw [e1] at h1; rw [e2] at h2; linarith

/-! ### The complete support-and-load family -/

/-- (AC6): the coefficient of a represented outcome of probability `p` in a
catalogue of `m` represented outcomes: `χ⁻¹[(z∘+z_p p)/P_m − g]₊` with
`P_m = L + m z∘ + z_p`. -/
def fam (zc zp L g χ : ℝ) (m : ℕ) (p : ℝ) : ℝ :=
  read χ g (zc + zp * p) (L + m * zc + zp)

/-- The pool of a catalogue with `m` represented outcomes. -/
def famPool (zc zp L : ℝ) (m : ℕ) : ℝ := L + m * zc + zp

/-- The original pair's actual catalogue coefficients: the sure unit `w₁(1)`,
B_o's three-outcome weights and C_o, D_o's two-outcome weights. -/
def actual (zc zp L g χ : ℝ) : Coefficients :=
  ⟨fam zc zp L g χ 1 1, fam zc zp L g χ 3 (10 / 100), fam zc zp L g χ 3 (89 / 100),
    fam zc zp L g χ 3 (1 / 100), fam zc zp L g χ 2 (11 / 100), fam zc zp L g χ 2 (89 / 100),
    fam zc zp L g χ 2 (10 / 100), fam zc zp L g χ 2 (90 / 100)⟩

/-- The same pair read with common binary coefficients for B_o. -/
def binary (zc zp L g χ : ℝ) : Coefficients :=
  ⟨fam zc zp L g χ 1 1, fam zc zp L g χ 2 (10 / 100), fam zc zp L g χ 2 (89 / 100),
    fam zc zp L g χ 2 (1 / 100), fam zc zp L g χ 2 (11 / 100), fam zc zp L g χ 2 (89 / 100),
    fam zc zp L g χ 2 (10 / 100), fam zc zp L g χ 2 (90 / 100)⟩

theorem fam_active {zc zp L g χ : ℝ} {m : ℕ} {p : ℝ}
    (ha : 0 ≤ (zc + zp * p) / famPool zc zp L m - g) :
    fam zc zp L g χ m p = ((zc + zp * p) / famPool zc zp L m - g) / χ :=
  read_active ha

/-- One fixed sure unit: at `χ = (z∘+z_p)/P₁ − g > 0`, `w₁(1) = 1`. -/
theorem sure_unit {zc zp L g χ : ℝ} (hχ : χ = (zc + zp) / famPool zc zp L 1 - g)
    (hχp : 0 < χ) : fam zc zp L g χ 1 1 = 1 := by
  rw [fam_active (by rw [mul_one, ← hχ]; exact hχp.le), mul_one, ← hχ, div_self hχp.ne']

/-- Adding a represented outcome only raises the pool, so it lowers (weakly)
every coefficient at fixed χ; strictly where the larger catalogue is active. -/
theorem fam_antitone {zc zp L g χ p : ℝ} {m m' : ℕ} (hχ : 0 < χ)
    (hP : 0 < famPool zc zp L m) (hz : 0 < zc + zp * p) (hzc : 0 < zc) (hm : m < m') :
    fam zc zp L g χ m' p ≤ fam zc zp L g χ m p ∧
      (0 < (zc + zp * p) / famPool zc zp L m' - g →
        fam zc zp L g χ m' p < fam zc zp L g χ m p) := by
  have hmm : (m : ℝ) + 1 ≤ m' := by exact_mod_cast hm
  have hPP : famPool zc zp L m < famPool zc zp L m' := by
    simp only [famPool]; nlinarith
  have hq : (zc + zp * p) / famPool zc zp L m' < (zc + zp * p) / famPool zc zp L m :=
    div_lt_div_of_pos_left hz hP hPP
  refine ⟨?_, fun ha ↦ ?_⟩
  · unfold fam DescriptionWeightsAlgebra.read
    simp only [famPool] at hq
    exact div_le_div_of_nonneg_right (max_le_max (by linarith) le_rfl) hχ.le
  · rw [fam_active ha.le, fam_active (by linarith)]
    exact div_lt_div_of_pos_right (by linarith) hχ

/-- Subcertainty of active binary complements: `w₂(p) + w₂(1−p) < 1` exactly
when `g > z∘ L/(P₁ P₂)`; the certainty step `w₁(1) − w₂(1)` is the positive
competing-load gap `(z∘+z_p) z∘/(χ P₁ P₂)`. -/
theorem binary_subcertainty {zc zp L g χ p : ℝ} (hzc : 0 < zc) (hzp : 0 ≤ zp) (hL : 0 < L)
    (hχ : χ = (zc + zp) / famPool zc zp L 1 - g) (hχp : 0 < χ)
    (ha : 0 ≤ (zc + zp * p) / famPool zc zp L 2 - g)
    (ha' : 0 ≤ (zc + zp * (1 - p)) / famPool zc zp L 2 - g) :
    (fam zc zp L g χ 2 p + fam zc zp L g χ 2 (1 - p) < fam zc zp L g χ 1 1 ↔
      zc * L / (famPool zc zp L 1 * famPool zc zp L 2) < g) ∧
    (0 ≤ (zc + zp) / famPool zc zp L 2 - g →
      fam zc zp L g χ 1 1 - fam zc zp L g χ 2 1 =
        (zc + zp) * zc / (χ * famPool zc zp L 1 * famPool zc zp L 2) ∧
      0 < fam zc zp L g χ 1 1 - fam zc zp L g χ 2 1) := by
  have hP1 : 0 < famPool zc zp L 1 := by simp only [famPool]; positivity
  have hP2 : 0 < famPool zc zp L 2 := by simp only [famPool]; positivity
  have h1 := sure_unit hχ hχp
  refine ⟨?_, fun hs ↦ ?_⟩
  · rw [h1, fam_active ha, fam_active ha', ← add_div, div_lt_one hχp, hχ]
    have key : (zc + zp * p) / famPool zc zp L 2 - g +
        ((zc + zp * (1 - p)) / famPool zc zp L 2 - g) -
          ((zc + zp) / famPool zc zp L 1 - g) =
        zc * L / (famPool zc zp L 1 * famPool zc zp L 2) - g := by
      simp only [famPool] at *
      field_simp
      push_cast
      ring
    constructor <;> intro h <;> linarith
  · have hw : fam zc zp L g χ 2 1 = ((zc + zp) / famPool zc zp L 2 - g) / χ := by
      rw [fam_active (by rw [mul_one]; exact hs), mul_one]
    have e : fam zc zp L g χ 1 1 - fam zc zp L g χ 2 1 =
        (zc + zp) * zc / (χ * famPool zc zp L 1 * famPool zc zp L 2) := by
      rw [h1, hw]
      have hd : 1 = ((zc + zp) / famPool zc zp L 1 - g) / χ := by
        rw [← hχ, div_self hχp.ne']
      rw [hd, ← sub_div]
      simp only [famPool] at *
      field_simp
      push_cast
      ring
    refine ⟨e, ?_⟩
    rw [e]
    positivity

/-- The actual third outcome strengthens the sure comparison: at nonnegative
reads, B_o's three-outcome score is at most its binary-coefficient score. -/
theorem third_outcome_strengthens {zc zp L g χ Gh Gs : ℝ} (hzc : 0 < zc) (hzp : 0 ≤ zp)
    (hL : 0 < L) (hχp : 0 < χ) (hGh : 0 ≤ Gh) (hGs : 0 ≤ Gs) :
    (actual zc zp L g χ).sB Gh Gs 0 ≤ (binary zc zp L g χ).sB Gh Gs 0 := by
  have hP : 0 < famPool zc zp L 2 := by simp only [famPool]; positivity
  have h1 := (fam_antitone (g := g) (p := 10 / 100) hχp hP (by positivity) hzc
    (by norm_num : 2 < 3)).1
  have h2 := (fam_antitone (g := g) (p := 89 / 100) hχp hP (by positivity) hzc
    (by norm_num : 2 < 3)).1
  simp only [actual, binary, Coefficients.sB, mul_zero, add_zero]
  nlinarith [mul_le_mul_of_nonneg_right h1 hGh, mul_le_mul_of_nonneg_right h2 hGs]


/-- Binary subcertainty at .89 + .11 suffices for the actual (AO3) interval:
the third outcome only lowers B_o's coefficients at fixed χ. -/
theorem binary_sufficient {zc zp L g χ : ℝ} (hzc : 0 < zc) (hzp : 0 ≤ zp) (hL : 0 < L)
    (hχp : 0 < χ) (h10 : 0 < fam zc zp L g χ 2 (10 / 100))
    (hsub : fam zc zp L g χ 2 (89 / 100) + fam zc zp L g χ 2 (11 / 100) < fam zc zp L g χ 1 1) :
    fam zc zp L g χ 3 (89 / 100) +
      fam zc zp L g χ 3 (10 / 100) / fam zc zp L g χ 2 (10 / 100) * fam zc zp L g χ 2 (11 / 100) <
        fam zc zp L g χ 1 1 := by
  have hP : 0 < famPool zc zp L 2 := by simp only [famPool]; positivity
  have h1 := (fam_antitone (g := g) (p := 10 / 100) hχp hP (by positivity) hzc
    (by norm_num : 2 < 3)).1
  have h2 := (fam_antitone (g := g) (p := 89 / 100) hχp hP (by positivity) hzc
    (by norm_num : 2 < 3)).1
  have h0 : 0 ≤ fam zc zp L g χ 3 (10 / 100) := read_nonneg hχp
  have h11 : 0 ≤ fam zc zp L g χ 2 (11 / 100) := read_nonneg hχp
  have hr : fam zc zp L g χ 3 (10 / 100) / fam zc zp L g χ 2 (10 / 100) ≤ 1 :=
    (div_le_one h10).mpr h1
  nlinarith [mul_le_mul_of_nonneg_right hr h11]

end Coefficients
end
end MindFormal.A730ValueChoice
