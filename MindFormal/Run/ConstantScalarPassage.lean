import MindFormal.Run.ActualScalarPassage
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
    {S : PhysicalNoiseData Ω N n T Λ J 𝒩} [IsProbabilityMeasure S.μ]
    {H : ℝ≥0} {R : FrozenReference S.data H}

/-- 02.20 / SE1, B5--B6: all ScalarPassage fields for constant scalar Brownian noise.
Inputs are primitive run data, H>0, a verified reference
and corridor control, stopped target enclosure with nonnegative lo,hi,
deterministic initial activity start>=0, and sigma>0 with a supplied Brownian
process whose sigma loading is the SAME actual innovation AE on [0,H].
This last premise identifies primitive noise, not a solved path or passage
estimate. All fields are constructed; the bounds are the explicit B6
exponential-gap bounds, and failure is exactly the corridor's allowance. -/
def constantScalarPassage (P : FrozenCorridorControl S R) (i : Fin N)
    (a lo hi start σ : ℝ) (he : ScalarTargetEnclosure P i a lo hi)
    (hH : 0 < H) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hs : 0 ≤ start) (hσ : 0 < σ)
    (hstart : ∀ z, mindActivity (S.start z).val i = start)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B S.μ)
    (hnoise : ∀ᵐ z ∂S.μ, ∀ t : HorizonTime (H : ℝ),
      actualScalarDriver S H i z t-actualScalarDriver S H i z ⟨0,le_rfl,H.coe_nonneg⟩ =
        σ*B ⟨t,t.property.1⟩ z) :
    ScalarPassage S.μ
      (fun z ↦ (actualScalarOU S H i lo z).IccExtend H.coe_nonneg)
      (fun z ↦ (actualScalarPath S H i z).IccExtend H.coe_nonneg)
      (fun z ↦ (actualScalarOU S H i hi z).IccExtend H.coe_nonneg) H a
      (scalarPassageLower H (actualScalarRate S) σ start lo a)
      (scalarPassageUpper H (actualScalarRate S) σ start hi a) P.failure :=
  { corridorScalarPassage P i a lo hi he with
    lower_passage := by
      have hb := scalarOU_passage_lower hB hH (actualScalarRate S) hσ hs hlo
        (actualScalarDriver S H i) (actualScalarDriver_measurable S H i) a hnoise
      simpa only [← scalarHit_iff_extension H.coe_nonneg,actualScalarOU,hstart] using hb
    upper_passage := by
      have hb := scalarOU_passage_upper hB hH (actualScalarRate S) hσ hs hhi
        (actualScalarDriver S H i) a hnoise
      simpa only [← scalarHit_iff_extension H.coe_nonneg,actualScalarOU,hstart] using hb }

/-- 02.20 / SE1, B5--B6 explicit actual sandwich. Under exactly the primitive noise,
start, target-enclosure and corridor hypotheses of constantScalarPassage,
the actual activity passage probability is between B6's explicit lower
bound minus P.failure and explicit upper bound plus P.failure. No passage
probability, same-path ordering or independent enclosure event is assumed. -/
theorem constant_scalar_passage_sandwich (P : FrozenCorridorControl S R) (i : Fin N)
    (a lo hi start σ : ℝ) (he : ScalarTargetEnclosure P i a lo hi)
    (hH : 0 < H) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hs : 0 ≤ start) (hσ : 0 < σ)
    (hstart : ∀ z, mindActivity (S.start z).val i = start)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B S.μ)
    (hnoise : ∀ᵐ z ∂S.μ, ∀ t : HorizonTime (H : ℝ),
      actualScalarDriver S H i z t-actualScalarDriver S H i z ⟨0,le_rfl,H.coe_nonneg⟩ =
        σ*B ⟨t,t.property.1⟩ z) :
    scalarPassageLower H (actualScalarRate S) σ start lo a-P.failure ≤
      S.μ.real {z | ∃ t ∈ Icc 0 (H : ℝ),
        a ≤ (actualScalarPath S H i z).IccExtend H.coe_nonneg t} ∧
    S.μ.real {z | ∃ t ∈ Icc 0 (H : ℝ),
        a ≤ (actualScalarPath S H i z).IccExtend H.coe_nonneg t} ≤
      scalarPassageUpper H (actualScalarRate S) σ start hi a+P.failure := by
  exact scalar_passage_sandwich S.μ
    (constantScalarPassage P i a lo hi start σ he hH hlo hhi hs hσ hstart B hB hnoise)

end
end MindFormal
