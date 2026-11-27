import MindFormal.Chapters.Ch07Concepts.CoholdingNativeBox
set_option linter.style.header false

namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
open AccessibleOutcome CoholdingExample CoholdingCertificate

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The rectangular reference margins are derived from the explicit
ramp, its D4 filter and compact complete-row quadrature. No learned bank,
trace cap or value solution is an input. -/
theorem ramp_interior (H : ℝ≥0) (P : Parameters) {t₀ A δ : ℝ} (ht₀ : 0 < t₀)
    (a U : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i) (haA : ∀ i, a i ≤ A)
    (t : HorizonTime H) :
    InFormationInterior (A + δ) (‖rampPath H P t₀ a U‖ + δ) δ δ
      (rampPath H P t₀ a U t) := by
  have hrate : 0 < (P.rate : ℝ) := by exact_mod_cast P.rate_pos
  refine ⟨rampPath_physical H P ht₀ a U ha t, ?_, ?_, ?_, ?_⟩
  · intro i
    have hx := mul_le_mul_of_nonneg_left (ramp_bounds ht₀ t.property.1).2 (ha i)
    change a i * ramp t₀ t + δ ≤ A + δ
    linarith [haA i]
  · intro i
    have hx := mul_le_mul_of_nonneg_left
      (rampTrace_bounds hrate ht₀ t.property.1).2 (ha i)
    change a i * rampTrace P.rate t₀ t + δ ≤ A + δ
    linarith [haA i]
  · intro i j
    have h := (norm_le_pi_norm (rampPath H P t₀ a U t) (.inl (i, j))).trans
      (ContinuousMap.norm_coe_le_norm (rampPath H P t₀ a U) t)
    change |mindRelation (rampPath H P t₀ a U t) i j| ≤ ‖rampPath H P t₀ a U‖ at h
    linarith
  · intro i
    change |(0 : ℝ)| + δ ≤ δ
    norm_num

/-- The exact source rectangular error bound for the constructed C5
preparation, including all original dimensions and native coordinates. -/
def sourceRampError (H : ℝ≥0) (P : Parameters) (t₀ A δ b : ℝ)
    (a U : Fin N → ℝ) : ℝ :=
  2 * b * Real.exp (2 * sourceLK N P ‖U‖ (A + δ)
    (‖rampPath H P t₀ a U‖ + δ) δ * H)

/-- Full native source-price theorem for a single finite C5 formation
block. Plain start, both writers, every diagonal, signed III, D4, reflection,
AC/L² controls, source L_K, removal of first exit and both native clocks
are derived. Acquired forward/return reads remain separate conclusions. -/
theorem native_source_ramp_price (H : ℝ≥0) (hH : 0 < H) (P : Parameters)
    {e t₀ A δ b : ℝ} (he : 0 < e) (ht₀ : 0 < t₀) (hA : 0 ≤ A)
    (G : EquationGround Ω (Sources N)) (hG : CompletedEquationGround G)
    (a U : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i) (hU : ∀ i, 0 ≤ U i)
    (haA : ∀ i, a i ≤ A) (hδ : 0 < δ) (hAδ : A + δ < 2) (hb : 0 < b)
    (hclose : sourceRampError H P t₀ A δ b a U < δ) :
    0 < rampPrice H P t₀ e a U b ∧
      rampPrice H P t₀ e a U b ≤ G.μ.real
        (nativeCorridor (setting H N P he G hG U hU) (rampPath H P t₀ a U) δ) := by
  let := G.probability
  have hp := DeterministicBrownianShift.Joint.ct1_scaled_tube_price
    (groundFiltration G) hH (fun _ ↦ e) (fun _ ↦ he) (rawControl P t₀ a U)
    (rawControl_ac P t₀ H a U) (rawControl_zero P t₀ a U)
    (rawControl_memLp P t₀ H a U) (activityCoordinates N)
    (rawControl_nonactivity P t₀ a U) hb
  rw [rawControl_activity_energy] at hp
  have hinc := source_rawTube_native H P he G hG U hU (rawControl P t₀ a U)
    (rampPath H P t₀ a U) (add_nonneg hA hδ.le) (add_nonneg (norm_nonneg _) hδ.le)
    hAδ hδ hb (fun i ↦ norm_le_pi_norm U i) (ramp_interior H P ht₀ a U ha haA)
    (rampState_zero P t₀ a U) (rampPath_innovation H P ht₀ he G hG a U ha hU) hclose
  have hp' : 0 < rampPrice H P t₀ e a U b ∧ rampPrice H P t₀ e a U b ≤
      G.μ.real {ω | ∀ j, ∀ t ≤ H,
        |e * G.brownian j t ω - rawControl P t₀ a U j (t : ℝ)| < b} := by
    simpa only [rampPrice, Sources, Finset.prod_const, Finset.card_univ,
      Fintype.card_eq_nat_card] using hp
  refine ⟨hp'.1, hp'.2.trans ?_⟩
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hinc)

/-- A concrete positive raw radius closes the source first-exit test.
Its smallness prices the seed and is not a high-probability acquisition claim. -/
theorem sourceRampError_small_radius (H : ℝ≥0) (P : Parameters) (t₀ A : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (a U : Fin N → ℝ) :
    ∃ b : ℝ, 0 < b ∧ sourceRampError H P t₀ A δ b a U < δ := by
  let C := 2 * Real.exp (2 * sourceLK N P ‖U‖ (A + δ)
    (‖rampPath H P t₀ a U‖ + δ) δ * H)
  have hC : 0 < C := mul_pos (by norm_num) (Real.exp_pos _)
  refine ⟨δ / (C + 1), div_pos hδ (by positivity), ?_⟩
  change 2 * (δ / (C + 1)) * Real.exp _ < δ
  have hb : C * (δ / (C + 1)) < δ := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < C + 1)]
    nlinarith
  convert hb using 1
  dsimp only [C]
  ring

end
end MindFormal.ConceptPreparation
