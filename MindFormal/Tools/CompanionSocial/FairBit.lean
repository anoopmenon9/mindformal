import Mathlib

set_option linter.style.header false

namespace MindFormal.CompanionSocial
noncomputable section
open Set MeasureTheory
open scoped ENNReal
attribute [local instance] Classical.propDecidable

variable {R : Type*} [MeasurableSpace R]

/-- The joint complete-record/bit law specified by a version of the
conditional probability of bit=1. This identity is the conditional-law
premise, not an assertion about an estimator or its risk. -/
def bitJoint (μ : Measure R) (p : R → ℝ) : Measure (R × Bool) :=
  (μ.withDensity (fun r ↦ ENNReal.ofReal (1 - p r))).map (fun r ↦ (r, false)) +
    (μ.withDensity (fun r ↦ ENNReal.ofReal (p r))).map (fun r ↦ (r, true))

/-- `R` is the COMPLETE deadline record of the specified instrument. A
[0,1]-valued measurable version of its bit posterior is declared, together
with the actual joint law's conditional-distribution identity. -/
structure BitRecord (R : Type*) [MeasurableSpace R] where
  recordLaw : Measure R
  probability : IsProbabilityMeasure recordLaw
  jointLaw : Measure (R × Bool)
  posterior : R → ℝ
  measurable : Measurable posterior
  bounds : ∀ r, posterior r ∈ Icc (0 : ℝ) 1
  conditional : jointLaw = bitJoint recordLaw posterior

instance (B : BitRecord R) : IsProbabilityMeasure B.recordLaw := B.probability

def binaryCost (p : ℝ) (decision : Bool) : ℝ := if decision then 1 - p else p

def squareCost (p a : ℝ) : ℝ := (1 - p) * a ^ 2 + p * (a - 1) ^ 2

def binaryRisk (B : BitRecord R) (decision : R → Bool) : ℝ≥0∞ :=
  ∫⁻ z, (if z.2 = decision z.1 then 0 else 1) ∂B.jointLaw

def squareRisk (B : BitRecord R) (estimate : R → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal ((estimate z.1 - if z.2 then 1 else 0) ^ 2) ∂B.jointLaw

theorem bitRecord_lintegral (B : BitRecord R) (f : R × Bool → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ z, f z ∂B.jointLaw) =
      ∫⁻ r, ENNReal.ofReal (1 - B.posterior r) * f (r, false) +
        ENNReal.ofReal (B.posterior r) * f (r, true) ∂B.recordLaw := by
  have h0 : Measurable (fun r : R ↦ (r, false)) := measurable_id.prodMk measurable_const
  have h1 : Measurable (fun r : R ↦ (r, true)) := measurable_id.prodMk measurable_const
  have hf0 : Measurable (fun r : R ↦ f (r, false)) := hf.comp h0
  have hf1 : Measurable (fun r : R ↦ f (r, true)) := hf.comp h1
  have hp0 : Measurable (fun r ↦ ENNReal.ofReal (1 - B.posterior r)) :=
    (measurable_const.sub B.measurable).ennreal_ofReal
  rw [B.conditional, bitJoint, lintegral_add_measure,
    lintegral_map hf h0, lintegral_map hf h1,
    lintegral_withDensity_eq_lintegral_mul _ hp0 hf0,
    lintegral_withDensity_eq_lintegral_mul _ B.measurable.ennreal_ofReal hf1]
  exact (lintegral_add_left (show Measurable (fun r ↦
    ENNReal.ofReal (1 - B.posterior r) * f (r, false)) from hp0.mul hf0)
      (fun r ↦ ENNReal.ofReal (B.posterior r) * f (r, true))).symm

theorem binaryRisk_formula (B : BitRecord R) (d : R → Bool) (hd : Measurable d) :
    binaryRisk B d = ∫⁻ r, ENNReal.ofReal (binaryCost (B.posterior r) (d r)) ∂B.recordLaw := by
  rw [binaryRisk, bitRecord_lintegral]
  · apply lintegral_congr
    intro r
    cases d r <;> simp [binaryCost]
  · exact Measurable.ite (measurableSet_eq_fun measurable_snd (hd.comp measurable_fst))
      measurable_const measurable_const

theorem squareRisk_formula (B : BitRecord R) (a : R → ℝ) (ha : Measurable a) :
    squareRisk B a = ∫⁻ r, ENNReal.ofReal (squareCost (B.posterior r) (a r)) ∂B.recordLaw := by
  rw [squareRisk, bitRecord_lintegral]
  · apply lintegral_congr
    intro r
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, squareCost]
    rw [ENNReal.ofReal_add (mul_nonneg (by linarith [(B.bounds r).2]) (sq_nonneg _))
      (mul_nonneg (B.bounds r).1 (sq_nonneg _)),
      ENNReal.ofReal_mul (by linarith [(B.bounds r).2]),
      ENNReal.ofReal_mul (B.bounds r).1]
  · have hb : Measurable (fun z : R × Bool ↦ (if z.2 then 1 else 0 : ℝ)) :=
      (measurable_of_countable (fun b : Bool ↦ (if b then 1 else 0 : ℝ))).comp measurable_snd
    exact (((ha.comp measurable_fst).sub hb).pow_const 2).ennreal_ofReal

theorem binaryCost_nonneg {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (d : Bool) :
    0 ≤ binaryCost p d := by cases d <;> simp [binaryCost] <;> linarith [hp.1, hp.2]

theorem squareCost_decompose (p a : ℝ) :
    squareCost p a = (a - p) ^ 2 + p * (1 - p) := by unfold squareCost; ring

theorem binary_lower (B : BitRecord R) (A : Set R) (hA : MeasurableSet A)
    (fair : ∀ᵐ r ∂B.recordLaw, r ∈ A → B.posterior r = 1 / 2)
    (d : R → Bool) (hd : Measurable d) : B.recordLaw A / 2 ≤ binaryRisk B d := by
  rw [binaryRisk_formula B d hd]
  calc
    B.recordLaw A / 2 = ∫⁻ r, A.indicator (fun _ ↦ (2 : ℝ≥0∞)⁻¹) r ∂B.recordLaw := by
      rw [lintegral_indicator_const hA]
      simp [div_eq_mul_inv, mul_comm]
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [fair] with r hr
      by_cases h : r ∈ A
      · rw [Set.indicator_of_mem h, hr h]
        cases d r <;> norm_num [binaryCost, ENNReal.ofReal_div_of_pos]
      · simp [h]

theorem square_lower (B : BitRecord R) (A : Set R) (hA : MeasurableSet A)
    (fair : ∀ᵐ r ∂B.recordLaw, r ∈ A → B.posterior r = 1 / 2)
    (a : R → ℝ) (ha : Measurable a) : B.recordLaw A / 4 ≤ squareRisk B a := by
  rw [squareRisk_formula B a ha]
  calc
    B.recordLaw A / 4 = ∫⁻ r, A.indicator (fun _ ↦ (4 : ℝ≥0∞)⁻¹) r ∂B.recordLaw := by
      rw [lintegral_indicator_const hA]
      simp [div_eq_mul_inv, mul_comm]
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [fair] with r hr
      by_cases h : r ∈ A
      · rw [Set.indicator_of_mem h, hr h]
        have he : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4 : ℝ) := by
          norm_num [ENNReal.ofReal_div_of_pos]
        rw [he]
        apply ENNReal.ofReal_le_ofReal
        rw [squareCost_decompose]
        nlinarith [sq_nonneg (a r - 1 / 2)]
      · simp [h]

/-- The two optimizers are actual measurable functions of the complete
record, not supplied successful decoders. Exact post-reveal reading is the
printed posterior=0-or-1 premise. -/
theorem exact_reveal (B : BitRecord R) (A : Set R) (hA : MeasurableSet A)
    (fair : ∀ᵐ r ∂B.recordLaw, r ∈ A → B.posterior r = 1 / 2)
    (revealed : ∀ᵐ r ∂B.recordLaw, r ∉ A → B.posterior r = 0 ∨ B.posterior r = 1) :
    ∃ d : R → Bool, ∃ a : R → ℝ,
      Measurable d ∧ Measurable a ∧
      binaryRisk B d = B.recordLaw A / 2 ∧ squareRisk B a = B.recordLaw A / 4 ∧
      (∀ e, Measurable e → binaryRisk B d ≤ binaryRisk B e) ∧
      (∀ e, Measurable e → squareRisk B a ≤ squareRisk B e) := by
  let d : R → Bool := fun r ↦ if 1 / 2 ≤ B.posterior r then true else false
  have hd : Measurable d := Measurable.ite
    (measurableSet_le measurable_const B.measurable) measurable_const measurable_const
  have hb : binaryRisk B d = B.recordLaw A / 2 := by
    rw [binaryRisk_formula B d hd]
    calc
      _ = ∫⁻ r, A.indicator (fun _ ↦ (2 : ℝ≥0∞)⁻¹) r ∂B.recordLaw := by
        apply lintegral_congr_ae
        filter_upwards [fair, revealed] with r hf hr
        by_cases h : r ∈ A
        · simp [h, hf h, d, binaryCost]
          norm_num [ENNReal.ofReal_div_of_pos]
        · rcases hr h with he | he <;> norm_num [h, he, d, binaryCost]
      _ = _ := by rw [lintegral_indicator_const hA]; simp [div_eq_mul_inv, mul_comm]
  have hs : squareRisk B B.posterior = B.recordLaw A / 4 := by
    rw [squareRisk_formula B B.posterior B.measurable]
    calc
      _ = ∫⁻ r, A.indicator (fun _ ↦ (4 : ℝ≥0∞)⁻¹) r ∂B.recordLaw := by
        apply lintegral_congr_ae
        filter_upwards [fair, revealed] with r hf hr
        by_cases h : r ∈ A
        · norm_num [h, hf h, squareCost, ENNReal.ofReal_div_of_pos]
        · rcases hr h with he | he <;> norm_num [h, he, squareCost]
      _ = _ := by rw [lintegral_indicator_const hA]; simp [div_eq_mul_inv, mul_comm]
  exact ⟨d, B.posterior, hd, B.measurable, hb, hs,
    fun e he ↦ hb ▸ binary_lower B A hA fair e he,
    fun e he ↦ hs ▸ square_lower B A hA fair e he⟩

end
end MindFormal.CompanionSocial
