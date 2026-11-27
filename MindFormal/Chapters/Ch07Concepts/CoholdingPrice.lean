import MindFormal.Chapters.Ch07Concepts.CoholdingPreparation
set_option linter.style.header false

/-! A constructed plain-start C5 reference has a positive native price on
the original independent source basis. This is an untagged preparation
result; the calibrated complete-bank and subsequent read claims are not
premises disguised as parameter inequalities. -/

namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
open AccessibleOutcome CoholdingExample CoholdingCertificate

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The exact energy drops only zero relation/value CONTROLS, retaining
every original relation/value source in the product price. -/
theorem rawControl_activity_energy (H : ℝ≥0) (P : Parameters) (t₀ e : ℝ)
    (a U : Fin N → ℝ) :
    (∑ j ∈ activityCoordinates N, ∫ t in Ioc (0 : ℝ) (H : ℝ),
      (deriv (rawControl P t₀ a U j) t) ^ 2 / e ^ 2) =
      ∑ i, ∫ t in Ioc (0 : ℝ) (H : ℝ),
        (deriv (activityControl P t₀ a U i) t) ^ 2 / e ^ 2 := by
  rw [activityCoordinates, Finset.sum_image]
  · rfl
  · intro i hi j hj hij
    exact Sum.inl.inj (Sum.inr.inj hij)

/-- CT1's printed price for this common-amplitude compatible family.
All N+N²+N scalar innovations enter the finite product. -/
def rampPrice (H : ℝ≥0) (P : Parameters) (t₀ e : ℝ) (a U : Fin N → ℝ) (b : ℝ) : ℝ :=
  (BrownianAbsorption.lowerFactor
    (Real.pi ^ 2 * e ^ 2 * (H : ℝ) / (8 * b ^ 2)) ^ Fintype.card (Sources N)) ^ 2 *
      Real.exp (-(∑ i, ∫ t in Ioc (0 : ℝ) (H : ℝ),
        (deriv (activityControl P t₀ a U i) t) ^ 2 / e ^ 2))

/-- The exact current library comparison used here, distinct from the
source's sharper rectangular L_K which has its own derivation. -/
def rampError (H : ℝ≥0) (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N)) (hG : CompletedEquationGround G)
    (t₀ : ℝ) (a U : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i) (δ b : ℝ) : ℝ :=
  let C := setting H N P he G hG U hU
  2 * b * Real.exp (2 * (fullBoxLipschitz C.deterministic.data C.deterministic.regular
    C.inputBound (‖rampPath H P t₀ a U‖ + δ) : ℝ) * H)

/-- Complete native assembly for the explicit C5 reference. Primitive
source/admission, its full reflected state, both clocks, zero relation/value
controls, D4, and finite energy are all derived. The remaining geometric
inequalities concern only a finite chosen neighborhood and its driver radius.
This theorem does not assert acquired read/return margins. -/
theorem native_ramp_price (H : ℝ≥0) (hH : 0 < H) (P : Parameters) {e t₀ A δ b : ℝ}
    (he : 0 < e) (ht₀ : 0 < t₀) (G : EquationGround Ω (Sources N))
    (hG : CompletedEquationGround G) (a U : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hU : ∀ i, 0 ≤ U i) (haA : ∀ i, a i ≤ A)
    (hδ : 0 < δ) (hAδ : A + δ < 2) (hb : 0 < b)
    (hclose : rampError H P he G hG t₀ a U hU δ b < δ) :
    0 < rampPrice H P t₀ e a U b ∧
      rampPrice H P t₀ e a U b ≤
        G.μ.real (nativeCorridor (setting H N P he G hG U hU) (rampPath H P t₀ a U) δ) := by
  let C := setting H N P he G hG U hU
  have hinit : rampPath H P t₀ a U ⟨0, le_rfl, H.coe_nonneg⟩ = C.start.val :=
    rampState_zero P t₀ a U
  have hp := rawTube_native_price C hH (fun _ ↦ e) (fun _ ↦ he)
    (scalarLoading_apply N he) (rawControl P t₀ a U)
    (rawControl_ac P t₀ H a U) (rawControl_zero P t₀ a U)
    (rawControl_memLp P t₀ H a U) (activityCoordinates N)
    (rawControl_nonactivity P t₀ a U) (rampPath H P t₀ a U)
    (rampPath_physical H P ht₀ a U ha) hinit
    (rampPath_innovation H P ht₀ he G hG a U ha hU)
    (norm_nonneg _) hδ hb (ContinuousMap.norm_coe_le_norm _)
    hclose (rampPath_guard H P ht₀ he G hG a U ha hU haA hAδ)
  rw [rawControl_activity_energy] at hp
  simpa only [rampPrice, Sources, Finset.prod_const, Finset.card_univ,
    Fintype.card_eq_nat_card, C, setting] using hp

/-- Every positive chosen neighborhood admits a positive radius for
the full reflected estimate. No stochastic enclosure is an assumption. -/
theorem rampError_small_radius (H : ℝ≥0) (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N)) (hG : CompletedEquationGround G)
    (t₀ : ℝ) (a U : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ rampError H P he G hG t₀ a U hU δ b < δ := by
  let C := setting H N P he G hG U hU
  let K := 2 * Real.exp (2 * (fullBoxLipschitz C.deterministic.data C.deterministic.regular
    C.inputBound (‖rampPath H P t₀ a U‖ + δ) : ℝ) * H)
  have hK : 0 < K := mul_pos (by norm_num) (Real.exp_pos _)
  refine ⟨δ / (K + 1), div_pos hδ (by positivity), ?_⟩
  change 2 * (δ / (K + 1)) * Real.exp _ < δ
  have hb : K * (δ / (K + 1)) < δ := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < K + 1)]
    nlinarith
  convert hb using 1
  dsimp only [K]
  ring

/-- A positive native price is obtained for every finite plain-start
ramped formation display in the declared source corner and strict activity
cap. This is existence of a preparation event, not a reliable seed claim. -/
theorem native_ramp_positive (H : ℝ≥0) (hH : 0 < H) (P : Parameters) {e t₀ A δ : ℝ}
    (he : 0 < e) (ht₀ : 0 < t₀) (G : EquationGround Ω (Sources N))
    (hG : CompletedEquationGround G) (a U : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hU : ∀ i, 0 ≤ U i) (haA : ∀ i, a i ≤ A)
    (hδ : 0 < δ) (hAδ : A + δ < 2) :
    ∃ b : ℝ, 0 < b ∧ 0 < rampPrice H P t₀ e a U b ∧
      rampPrice H P t₀ e a U b ≤
        G.μ.real (nativeCorridor (setting H N P he G hG U hU) (rampPath H P t₀ a U) δ) := by
  obtain ⟨b, hb, hc⟩ := rampError_small_radius H P he G hG t₀ a U hU hδ
  exact ⟨b, hb, native_ramp_price H hH P he ht₀ G hG a U ha hU haA hδ hAδ hb hc⟩

end
end MindFormal.ConceptPreparation
