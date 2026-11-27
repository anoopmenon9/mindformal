import MindFormal.Chapters.Ch13.A730ValueChoice.AllaisFields
import MindTag

set_option linter.style.header false

/-! 16.13, Allais's original pair: the score clauses 2–6 on complete fields. -/
namespace MindFormal.A730ValueChoice
noncomputable section
open Set DescriptionWeights DescriptionWeightsAlgebra Coefficients
open scoped BigOperators

/-- 16.13.2 (AO1–AO2). For common separable description weights `w`, one common
read per amount (`G_s` of 100 million, `G_h` of 500 million, `G0` of zero gain,
with `G0 = 0`) and no certainty term, at `G_s > 0` and `w(.10) > 0`: both strict
original choices (A_o over B_o, D_o over C_o) hold exactly when
`w(.11)/w(.10) < G_h/G_s < (w(1) − w(.89))/w(.10)`; the two desired gaps sum to
`G_s (w(1) − w(.89) − w(.11))`; the interval is nonempty exactly at subcertainty
`w(1) > w(.89) + w(.11)`; imposing `R_G > 1` intersects it with `(1, ∞)`, which
nondecreasing weights leave unchanged. Undivided, at any coefficients including
zero or clipped ones, the pair is `w(.10) G_h < (w(1) − w(.89)) G_s` and
`w(.11) G_s < w(.10) G_h`. Probability weights `w(p) = c p` give the empty
interval at `11/10` for every common money read. -/
@[clause "16.13" 2]
theorem result_16_13_2_L730 :
    (∀ (w : ℝ → ℝ) (Gh Gs G0 : ℝ), G0 = 0 →
      ((common w).Pair Gh Gs G0 ↔
        w (10 / 100) * Gh < (w 1 - w (89 / 100)) * Gs ∧ w (11 / 100) * Gs < w (10 / 100) * Gh)) ∧
    (∀ (w : ℝ → ℝ) (Gh Gs G0 : ℝ), G0 = 0 → 0 < Gs → 0 < w (10 / 100) →
      ((common w).Pair Gh Gs G0 ↔
        w (11 / 100) / w (10 / 100) < Gh / Gs ∧ Gh / Gs < (w 1 - w (89 / 100)) / w (10 / 100)) ∧
      ((common w).sA Gs - (common w).sB Gh Gs G0) + ((common w).sD Gh G0 - (common w).sC Gs G0) =
        Gs * (w 1 - w (89 / 100) - w (11 / 100)) ∧
      ((∃ R : ℝ, w (11 / 100) / w (10 / 100) < R ∧ R < (w 1 - w (89 / 100)) / w (10 / 100)) ↔
        w (89 / 100) + w (11 / 100) < w 1) ∧
      ((common w).Pair Gh Gs G0 ∧ 1 < Gh / Gs ↔
        max 1 (w (11 / 100) / w (10 / 100)) < Gh / Gs ∧
          Gh / Gs < (w 1 - w (89 / 100)) / w (10 / 100)) ∧
      (w (10 / 100) ≤ w (11 / 100) → 1 ≤ w (11 / 100) / w (10 / 100))) ∧
    (∀ c Gh Gs : ℝ, 0 < c → 0 < Gs → ¬ (common (fun p ↦ c * p)).Pair Gh Gs 0) :=
  ⟨fun w _ _ _ h0 ↦ pair_iff_undivided (common w) h0,
    fun w _ _ _ h0 hGs h10 ↦ common_pair w h0 hGs h10,
    fun _ _ _ hc hGs ↦ probability_weights_collapse hc hGs⟩

/-- 16.13.3 (AC5–AC6, AO3). On every complete field of Equation I (floor and
every transformed support in the pool), when the `m` represented outcomes have
supports `z∘ + z_p p_i` (`Σ p_i = 1`) and the floor with all other supports sums
to `L`, the pool is `P_m = L + m z∘ + z_p` and each represented outcome's
coefficient is `w_m(p_i) = χ⁻¹[(z∘ + z_p p_i)/P_m − g]₊`; on the run on the
mind's own noise this is its actual target over `χ`. At `χ = (z∘+z_p)/P₁ − g > 0`
the sure outcome has the one fixed unit `w₁(1) = 1`. Active binary complements
are subcertain exactly when `g > z∘L/(P₁P₂)`, and the certainty step
`w₁(1) − w₂(1) = (z∘+z_p)z∘/(χP₁P₂) > 0`; for every `z∘, L > 0` the opening
`z∘L/(P₁P₂) < g < z∘/P₂` is nonempty and every `g` in it realizes subcertainty
of all complements with positive `χ`. The actual third outcome keeps its mention
support in `P₃`, lowers every valuable coefficient (strictly where active) and
strengthens the sure comparison at nonnegative reads. The exact context-dependent
test (AO3), with positive high-prize coefficients, is
`w₂(.11)/w₂(.10) < G_h/G_s < (1 − w₃(.89))/w₃(.10)`, nonempty exactly when
`w₃(.89) + (w₃(.10)/w₂(.10)) w₂(.11) < 1`, and binary subcertainty at .89 + .11
suffices for it. -/
@[clause "16.13" 3]
theorem result_16_13_3_L730 {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J) :
    (∀ (C : Type) [Fintype C] [DecidableEq C] (σ : ℝ) (F : Field C σ) (O : Finset C)
      (p : C → ℝ) (zc zp L g χ : ℝ), ∑ i ∈ O, p i = 1 → (∀ i ∈ O, F.z i = zc + zp * p i) →
      σ + ∑ j ∈ Oᶜ, F.z j = L →
      F.total = famPool zc zp L O.card ∧ ∀ i ∈ O, F.weight χ g i = fam zc zp L g χ O.card (p i)) ∧
    (∀ (ω : Ω) (t : ℝ) (O : Finset (Fin N)) (p : Fin N → ℝ) (zc zp L χ : ℝ),
      ∑ i ∈ O, p i = 1 → (∀ i ∈ O, (runField E ω t).z i = zc + zp * p i) →
      (E.supportHistory ω).data.activity.σ + ∑ j ∈ Oᶜ, (runField E ω t).z j = L →
      ∀ i ∈ O, (E.supportHistory ω).target i t / χ =
        fam zc zp L (E.supportHistory ω).data.activity.g χ O.card (p i)) ∧
    (∀ zc zp L g χ : ℝ, χ = (zc + zp) / famPool zc zp L 1 - g → 0 < χ →
      fam zc zp L g χ 1 1 = 1) ∧
    (∀ zc zp L g χ p : ℝ, 0 < zc → 0 ≤ zp → 0 < L → χ = (zc + zp) / famPool zc zp L 1 - g →
      0 < χ → 0 ≤ (zc + zp * p) / famPool zc zp L 2 - g →
      0 ≤ (zc + zp * (1 - p)) / famPool zc zp L 2 - g →
      (fam zc zp L g χ 2 p + fam zc zp L g χ 2 (1 - p) < fam zc zp L g χ 1 1 ↔
        zc * L / (famPool zc zp L 1 * famPool zc zp L 2) < g) ∧
      (0 ≤ (zc + zp) / famPool zc zp L 2 - g →
        fam zc zp L g χ 1 1 - fam zc zp L g χ 2 1 =
          (zc + zp) * zc / (χ * famPool zc zp L 1 * famPool zc zp L 2) ∧
        0 < fam zc zp L g χ 1 1 - fam zc zp L g χ 2 1)) ∧
    (∀ zc zp L : ℝ, 0 < zc → 0 ≤ zp → 0 < L →
      zc * L / (famPool zc zp L 1 * famPool zc zp L 2) < zc / famPool zc zp L 2 ∧
      ∀ g, zc * L / (famPool zc zp L 1 * famPool zc zp L 2) < g → g < zc / famPool zc zp L 2 →
        0 < (zc + zp) / famPool zc zp L 1 - g ∧ ∀ p ∈ Icc (0 : ℝ) 1,
          fam zc zp L g ((zc + zp) / famPool zc zp L 1 - g) 2 p +
            fam zc zp L g ((zc + zp) / famPool zc zp L 1 - g) 2 (1 - p) <
          fam zc zp L g ((zc + zp) / famPool zc zp L 1 - g) 1 1) ∧
    (∀ zc zp L g χ p : ℝ, 0 < χ → 0 < zc → 0 ≤ zp → 0 < L → 0 ≤ p →
      famPool zc zp L 3 = famPool zc zp L 2 + zc ∧
      fam zc zp L g χ 3 p ≤ fam zc zp L g χ 2 p ∧
      (0 < (zc + zp * p) / famPool zc zp L 3 - g → fam zc zp L g χ 3 p < fam zc zp L g χ 2 p)) ∧
    (∀ zc zp L g χ Gh Gs : ℝ, 0 < zc → 0 ≤ zp → 0 < L → 0 < χ → 0 ≤ Gh → 0 ≤ Gs →
      (binary zc zp L g χ).sA Gs - (binary zc zp L g χ).sB Gh Gs 0 ≤
        (actual zc zp L g χ).sA Gs - (actual zc zp L g χ).sB Gh Gs 0) ∧
    (∀ zc zp L g χ Gh Gs : ℝ, 0 < Gs → 0 < fam zc zp L g χ 3 (10 / 100) →
      0 < fam zc zp L g χ 2 (10 / 100) →
      ((actual zc zp L g χ).Pair Gh Gs 0 ↔
        fam zc zp L g χ 2 (11 / 100) / fam zc zp L g χ 2 (10 / 100) < Gh / Gs ∧
          Gh / Gs < (fam zc zp L g χ 1 1 - fam zc zp L g χ 3 (89 / 100)) /
            fam zc zp L g χ 3 (10 / 100)) ∧
      ((∃ R : ℝ, fam zc zp L g χ 2 (11 / 100) / fam zc zp L g χ 2 (10 / 100) < R ∧
          R < (fam zc zp L g χ 1 1 - fam zc zp L g χ 3 (89 / 100)) / fam zc zp L g χ 3 (10 / 100)) ↔
        fam zc zp L g χ 3 (89 / 100) + fam zc zp L g χ 3 (10 / 100) / fam zc zp L g χ 2 (10 / 100) *
          fam zc zp L g χ 2 (11 / 100) < fam zc zp L g χ 1 1)) ∧
    (∀ zc zp L g χ : ℝ, 0 < zc → 0 ≤ zp → 0 < L → 0 < χ → 0 < fam zc zp L g χ 2 (10 / 100) →
      fam zc zp L g χ 2 (89 / 100) + fam zc zp L g χ 2 (11 / 100) < fam zc zp L g χ 1 1 →
      fam zc zp L g χ 3 (89 / 100) + fam zc zp L g χ 3 (10 / 100) / fam zc zp L g χ 2 (10 / 100) *
        fam zc zp L g χ 2 (11 / 100) < fam zc zp L g χ 1 1) := by
  refine ⟨fun C _ _ σ F O p zc zp L g χ hp hs hl ↦ family_field F O p hp hs hl,
    fun ω t O p zc zp L χ hp hs hl i hi ↦ ?_, fun _ _ _ _ _ hχ hχp ↦ sure_unit hχ hχp,
    fun _ _ _ _ _ _ hzc hzp hL hχ hχp ha ha' ↦ binary_subcertainty hzc hzp hL hχ hχp ha ha',
    fun zc zp L hzc hzp hL ↦ ?_, fun zc zp L g χ p hχ hzc hzp hL hp ↦ ?_,
    fun zc zp L g χ Gh Gs hzc hzp hL hχ hGh hGs ↦ ?_,
    fun _ _ _ _ _ _ _ hGs h3 h2 ↦ pair_iff_ratio _ rfl hGs h3 h2,
    fun _ _ _ _ _ hzc hzp hL hχ h10 hsub ↦ binary_sufficient hzc hzp hL hχ h10 hsub⟩
  · rw [← (family_field (g := (E.supportHistory ω).data.activity.g) (χ := χ) (runField E ω t)
      O p hp hs hl).2 i hi, runField_target]
  · have hP1 : 0 < famPool zc zp L 1 := by simp only [famPool]; positivity
    have hP2 : 0 < famPool zc zp L 2 := by simp only [famPool]; positivity
    have hlt : zc * L / (famPool zc zp L 1 * famPool zc zp L 2) < zc / famPool zc zp L 2 := by
      rw [div_lt_div_iff₀ (mul_pos hP1 hP2) hP2]
      have : L < famPool zc zp L 1 := by simp only [famPool]; push_cast; linarith
      nlinarith [mul_pos hzc hP2]
    refine ⟨hlt, fun g hg1 hg2 ↦ ?_⟩
    have hχp : 0 < (zc + zp) / famPool zc zp L 1 - g := by
      have : zc / famPool zc zp L 2 ≤ (zc + zp) / famPool zc zp L 1 := by
        rw [div_le_div_iff₀ hP2 hP1]
        simp only [famPool]
        push_cast
        nlinarith [mul_nonneg hzp hL.le, sq_nonneg zc, mul_nonneg hzc.le hzp, sq_nonneg zp]
      linarith
    refine ⟨hχp, fun p hp ↦ ?_⟩
    have hact : ∀ q ∈ Icc (0 : ℝ) 1, 0 ≤ (zc + zp * q) / famPool zc zp L 2 - g := by
      intro q hq
      have : zc / famPool zc zp L 2 ≤ (zc + zp * q) / famPool zc zp L 2 :=
        div_le_div_of_nonneg_right (by nlinarith [hq.1]) hP2.le
      linarith
    exact (binary_subcertainty hzc hzp hL rfl hχp (hact p hp)
      (hact (1 - p) ⟨by linarith [hp.2], by linarith [hp.1]⟩)).1.mpr (by linarith)
  · have hP : 0 < famPool zc zp L 2 := by simp only [famPool]; positivity
    have h := fam_antitone (g := g) (p := p) hχ hP (by positivity) hzc (by norm_num : 2 < 3)
    exact ⟨by simp only [famPool]; push_cast; ring, h.1, h.2⟩
  · have := third_outcome_strengthens (g := g) hzc hzp hL hχ hGh hGs
    simp only [actual, binary, sA] at this ⊢
    linarith

/-- 16.13.4 (AO4). At `z∘ = 1, z_p = 4, L = 5, g = 2/25, χ = 21/50` the sure unit
holds and the complete pools are 10, 11, 12, realized by complete (AC7) fields
(floor 1/2, background 9/2, outcome supports `1 + 4p`) for every catalogue. The
weights are `w₂(.10, .11, .89) = 26/231, 28/231, 184/231`,
`w₃(.10, .89, .01) = 11/126, 5/7, 1/63`. With every mention in its pool and
`G0 = 0`, the actual pair holds exactly for `14/13 < G_h/G_s < 36/11`, the
common-binary pair exactly for `14/13 < G_h/G_s < 47/26`, distinct intervals.
Linear money, `G_h = 5 G_s`, fails the first comparison at every `G_s > 0`; at
`G_s = 1` the scores are `(1, 145/126, 4/33, 130/231)` with gaps `−19/126` and
`34/77`, and binary B gives `−83/231`, the two binary gaps summing to `19/231`. -/
@[clause "16.13" 4]
theorem result_16_13_4_L730 :
    ((21 / 50 : ℝ) = (1 + 4) / famPool 1 4 5 1 - 2 / 25 ∧
      famPool 1 4 5 1 = 10 ∧ famPool 1 4 5 2 = 11 ∧ famPool 1 4 5 3 = 12 ∧
      fam 1 4 5 (2 / 25) (21 / 50) 1 1 = 1 ∧
      fam 1 4 5 (2 / 25) (21 / 50) 2 (10 / 100) = 26 / 231 ∧
      fam 1 4 5 (2 / 25) (21 / 50) 2 (11 / 100) = 28 / 231 ∧
      fam 1 4 5 (2 / 25) (21 / 50) 2 (89 / 100) = 184 / 231 ∧
      fam 1 4 5 (2 / 25) (21 / 50) 3 (10 / 100) = 11 / 126 ∧
      fam 1 4 5 (2 / 25) (21 / 50) 3 (89 / 100) = 5 / 7 ∧
      fam 1 4 5 (2 / 25) (21 / 50) 3 (1 / 100) = 1 / 63) ∧
    (∀ (m : ℕ) (ps : Fin m → ℝ) (hps : ∀ i, 0 ≤ ps i), ∑ i, ps i = 1 →
      (ac7Field ps hps).total = 9 + m ∧
      ∀ i, (ac7Field ps hps).weight (21 / 50) (2 / 25) (Sum.inl i) =
        fam 1 4 5 (2 / 25) (21 / 50) m (ps i)) ∧
    (∀ Gh Gs : ℝ, 0 < Gs →
      ((actual 1 4 5 (2 / 25) (21 / 50)).Pair Gh Gs 0 ↔ 14 / 13 < Gh / Gs ∧ Gh / Gs < 36 / 11)) ∧
    (∀ Gh Gs : ℝ, 0 < Gs →
      ((binary 1 4 5 (2 / 25) (21 / 50)).Pair Gh Gs 0 ↔ 14 / 13 < Gh / Gs ∧ Gh / Gs < 47 / 26)) ∧
    (47 / 26 : ℝ) < 36 / 11 ∧
    (∀ Gs : ℝ, 0 < Gs →
      (actual 1 4 5 (2 / 25) (21 / 50)).sA Gs <
        (actual 1 4 5 (2 / 25) (21 / 50)).sB (5 * Gs) Gs 0) ∧
    ((actual 1 4 5 (2 / 25) (21 / 50)).sA 1 = 1 ∧
      (actual 1 4 5 (2 / 25) (21 / 50)).sB 5 1 0 = 145 / 126 ∧
      (actual 1 4 5 (2 / 25) (21 / 50)).sC 1 0 = 4 / 33 ∧
      (actual 1 4 5 (2 / 25) (21 / 50)).sD 5 0 = 130 / 231 ∧
      (actual 1 4 5 (2 / 25) (21 / 50)).sA 1 - (actual 1 4 5 (2 / 25) (21 / 50)).sB 5 1 0 =
        -19 / 126 ∧
      (actual 1 4 5 (2 / 25) (21 / 50)).sD 5 0 - (actual 1 4 5 (2 / 25) (21 / 50)).sC 1 0 =
        34 / 77 ∧
      (binary 1 4 5 (2 / 25) (21 / 50)).sA 1 - (binary 1 4 5 (2 / 25) (21 / 50)).sB 5 1 0 =
        -83 / 231 ∧
      ((binary 1 4 5 (2 / 25) (21 / 50)).sA 1 - (binary 1 4 5 (2 / 25) (21 / 50)).sB 5 1 0) +
        ((binary 1 4 5 (2 / 25) (21 / 50)).sD 5 0 - (binary 1 4 5 (2 / 25) (21 / 50)).sC 1 0) =
          19 / 231) := by
  obtain ⟨-, -, -, -, h11, h210, h211, h289, h310, h389, h301⟩ := ac7_values
  have hpos3 : 0 < fam 1 4 5 (2 / 25) (21 / 50) 3 (10 / 100) := by rw [h310]; norm_num
  have hpos2 : 0 < fam 1 4 5 (2 / 25) (21 / 50) 2 (10 / 100) := by rw [h210]; norm_num
  refine ⟨ac7_values, fun m ps hps hs ↦ ac7Field_family ps hps hs _ _, fun Gh Gs hGs ↦ ?_,
    fun Gh Gs hGs ↦ ?_, by norm_num, fun Gs hGs ↦ ?_, ?_⟩
  · rw [(pair_iff_ratio (actual 1 4 5 (2 / 25) (21 / 50)) (Gh := Gh) rfl hGs hpos3 hpos2).1]
    simp only [actual, h11, h210, h211, h310, h389]
    norm_num
  · rw [(pair_iff_ratio (binary 1 4 5 (2 / 25) (21 / 50)) (Gh := Gh) rfl hGs hpos2 hpos2).1]
    simp only [binary, h11, h210, h211, h289]
    norm_num
  · simp only [actual, sA, sB, h11, h310, h389]
    nlinarith
  · simp only [actual, binary, sA, sB, sC, sD, h11, h210, h211, h289, h310, h389]
    norm_num

/-- 16.13.5 (AO5–AO6). On every complete field, a gain code with support
`g P₀ + d m` in a pool `P₀ + D m` (`P₀ > 0, D ≥ 0, m ≥ 0, gD ≤ d`) has the settled
target `(d − gD) m/(P₀ + D m)`; with a common projected read `γ` and linear
presence its read is `G(m) = A m/(P₀ + D m)`, `A = γ(d − gD)`, which reads zero
at zero gain. For `A, P₀, m_s > 0, D ≥ 0` the amplitude cancels:
`G(5m_s)/G(m_s) = 5(1+ζ)/(1+5ζ)`, `ζ = D m_s/P₀`. At the fixed (AC7) field the
actual score pair with these common reads holds exactly for
`19/125 < ζ < 51/5` (the common-binary pair for `83/105 < ζ < 51/5`); the sure
comparison ties at `19/125` and fails below, the reduced comparison ties at
`51/5` and fails above. -/
@[clause "16.13" 5]
theorem result_16_13_5_L730 :
    (∀ (C : Type) [Fintype C] (σ : ℝ) (F : Field C σ) (k : C) (P0 D d g m γ : ℝ),
      0 < P0 → 0 ≤ D → 0 ≤ m → g * D ≤ d → F.z k = g * P0 + d * m → F.total = P0 + D * m →
      normalizedTarget σ g F.z k = (d - g * D) * m / (P0 + D * m) ∧
      γ * normalizedTarget σ g F.z k = gainCurve (γ * (d - g * D)) P0 D m) ∧
    (∀ A P0 D : ℝ, gainCurve A P0 D 0 = 0) ∧
    (∀ A P0 D ms : ℝ, 0 < A → 0 < P0 → 0 ≤ D → 0 < ms →
      gainCurve A P0 D (5 * ms) / gainCurve A P0 D ms =
        5 * (1 + D * ms / P0) / (1 + 5 * (D * ms / P0)) ∧
      ((actual 1 4 5 (2 / 25) (21 / 50)).Pair (gainCurve A P0 D (5 * ms)) (gainCurve A P0 D ms)
          (gainCurve A P0 D 0) ↔ 19 / 125 < D * ms / P0 ∧ D * ms / P0 < 51 / 5) ∧
      ((binary 1 4 5 (2 / 25) (21 / 50)).Pair (gainCurve A P0 D (5 * ms)) (gainCurve A P0 D ms)
          (gainCurve A P0 D 0) ↔ 83 / 105 < D * ms / P0 ∧ D * ms / P0 < 51 / 5) ∧
      (D * ms / P0 = 19 / 125 →
        (actual 1 4 5 (2 / 25) (21 / 50)).sB (gainCurve A P0 D (5 * ms)) (gainCurve A P0 D ms) 0 =
          (actual 1 4 5 (2 / 25) (21 / 50)).sA (gainCurve A P0 D ms)) ∧
      (D * ms / P0 = 51 / 5 →
        (actual 1 4 5 (2 / 25) (21 / 50)).sC (gainCurve A P0 D ms) 0 =
          (actual 1 4 5 (2 / 25) (21 / 50)).sD (gainCurve A P0 D (5 * ms)) 0) ∧
      (D * ms / P0 < 19 / 125 →
        (actual 1 4 5 (2 / 25) (21 / 50)).sA (gainCurve A P0 D ms) <
          (actual 1 4 5 (2 / 25) (21 / 50)).sB (gainCurve A P0 D (5 * ms))
            (gainCurve A P0 D ms) 0) ∧
      (51 / 5 < D * ms / P0 →
        (actual 1 4 5 (2 / 25) (21 / 50)).sD (gainCurve A P0 D (5 * ms)) 0 <
          (actual 1 4 5 (2 / 25) (21 / 50)).sC (gainCurve A P0 D ms) 0)) := by
  have hzero : ∀ A P0 D : ℝ, gainCurve A P0 D 0 = 0 := fun _ _ _ ↦ by simp [gainCurve]
  refine ⟨fun C _ σ F k P0 D d g m γ hP0 hD hm hdg hz hp ↦ ?_, hzero,
    fun A P0 D ms hA hP0 hD hms ↦ ?_⟩
  · have h := gain_code_target F k hP0 hD hm hdg hz hp
    refine ⟨h, ?_⟩
    rw [h, gainCurve]
    ring
  · obtain ⟨hpos, hr⟩ := gain_ratio hA hP0 hD hms
    have hζ : 0 ≤ D * ms / P0 := by positivity
    have z := ac7_zeta hpos hζ hr
    rw [hzero]
    exact ⟨hr, z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2⟩

/-- 16.13.6 (AO7). The explicit `ζ_G = 1` calibration `G(m̂) = 2m̂/(1+m̂)` (the
gain curve with `A = 2, P₀ = D = 1` in units of 100 million) has `G_s = 1`,
`G_h = 5/3`, `G(0) = 0`. It has a feasible complete gain field on every
normalized amount `m̂ ∈ [0, 5]`: floor 1/2, gain support `(2 + 22m̂)/25`, the
remaining load with the floor `(23 + 3m̂)/25`, above the floor, pool `1 + m̂`,
and projected read `γ₊ = 5/2` returning `G(m̂)`; at `m̂ = 0` the gain code sits
exactly at its cutoff. With these common reads the (AC7) scores are
`(1, 325/378, 4/33, 130/693)` with original-pair gaps `53/378` and `46/693`;
common binary coefficients give B `62/63`, first gap `1/63`, the two binary
gaps summing to the deficit `19/231`. -/
@[clause "16.13" 6]
theorem result_16_13_6_L730 :
    (gainCurve 2 1 1 1 = 1 ∧ gainCurve 2 1 1 5 = 5 / 3 ∧ gainCurve 2 1 1 0 = 0 ∧
      (1 : ℝ) * 1 / 1 = 1 ∧ ∀ m : ℝ, gainCurve 2 1 1 m = 2 * m / (1 + m)) ∧
    (∀ m ∈ Icc (0 : ℝ) 5, ∃ F : Field (Fin 2) (1 / 2),
      F.z 0 = (2 + 22 * m) / 25 ∧ 1 / 2 + F.z 1 = (23 + 3 * m) / 25 ∧ 1 / 2 < (23 + 3 * m) / 25 ∧
      F.total = 1 + m ∧ 5 / 2 * normalizedTarget (1 / 2) (2 / 25) F.z 0 = gainCurve 2 1 1 m ∧
      (m = 0 → F.z 0 / F.total - 2 / 25 = 0)) ∧
    ((actual 1 4 5 (2 / 25) (21 / 50)).sA (gainCurve 2 1 1 1) = 1 ∧
      (actual 1 4 5 (2 / 25) (21 / 50)).sB (gainCurve 2 1 1 5) (gainCurve 2 1 1 1)
        (gainCurve 2 1 1 0) = 325 / 378 ∧
      (actual 1 4 5 (2 / 25) (21 / 50)).sC (gainCurve 2 1 1 1) (gainCurve 2 1 1 0) = 4 / 33 ∧
      (actual 1 4 5 (2 / 25) (21 / 50)).sD (gainCurve 2 1 1 5) (gainCurve 2 1 1 0) = 130 / 693 ∧
      (actual 1 4 5 (2 / 25) (21 / 50)).sA (gainCurve 2 1 1 1) -
        (actual 1 4 5 (2 / 25) (21 / 50)).sB (gainCurve 2 1 1 5) (gainCurve 2 1 1 1)
          (gainCurve 2 1 1 0) = 53 / 378 ∧
      (actual 1 4 5 (2 / 25) (21 / 50)).sD (gainCurve 2 1 1 5) (gainCurve 2 1 1 0) -
        (actual 1 4 5 (2 / 25) (21 / 50)).sC (gainCurve 2 1 1 1) (gainCurve 2 1 1 0) = 46 / 693 ∧
      (binary 1 4 5 (2 / 25) (21 / 50)).sB (gainCurve 2 1 1 5) (gainCurve 2 1 1 1)
        (gainCurve 2 1 1 0) = 62 / 63 ∧
      (binary 1 4 5 (2 / 25) (21 / 50)).sA (gainCurve 2 1 1 1) -
        (binary 1 4 5 (2 / 25) (21 / 50)).sB (gainCurve 2 1 1 5) (gainCurve 2 1 1 1)
          (gainCurve 2 1 1 0) = 1 / 63 ∧
      (1 / 63 : ℝ) + 46 / 693 = 19 / 231) := by
  obtain ⟨-, -, -, -, h11, h210, h211, h289, h310, h389, h301⟩ := ac7_values
  have g1 : gainCurve 2 1 1 1 = 1 := by norm_num [gainCurve]
  have g5 : gainCurve 2 1 1 5 = 5 / 3 := by norm_num [gainCurve]
  have g0 : gainCurve 2 1 1 0 = 0 := by norm_num [gainCurve]
  refine ⟨⟨g1, g5, g0, by norm_num, fun m ↦ by simp [gainCurve]⟩, fun m hm ↦ ?_, ?_⟩
  · let F : Field (Fin 2) (1 / 2) :=
      { z := ![(2 + 22 * m) / 25, (21 + 6 * m) / 50]
        nonneg := by
          intro i
          fin_cases i
          · simp only [Fin.zero_eta, Matrix.cons_val_zero]; linarith [hm.1]
          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            linarith [hm.1] }
    have htot : F.total = 1 + m := by
      simp only [Field.total, pool, F, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    have hz0 : F.z 0 = (2 + 22 * m) / 25 := rfl
    have hz1 : F.z 1 = (21 + 6 * m) / 50 := rfl
    have ht := gain_code_target F 0 (P0 := 1) (D := 1) (d := 22 / 25) (g := 2 / 25) (m := m)
      one_pos zero_le_one hm.1 (by norm_num) (by rw [hz0]; ring) (by rw [htot]; ring)
    refine ⟨F, hz0, by rw [hz1]; ring, by linarith [hm.1], htot, ?_, fun h0 ↦ ?_⟩
    · rw [ht, gainCurve]
      ring
    · rw [hz0, htot, h0]
      norm_num
  · simp only [actual, binary, sA, sB, sC, sD, g1, g5, g0, h11, h210, h211, h289, h310, h389]
    norm_num

end
end MindFormal.A730ValueChoice
