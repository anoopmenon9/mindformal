import MindTag
import MindFormal.Run.A678NativeRoles.PriceVariance

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678NativeRoles
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise A678NativeEncounter
open A617Market MarketComparisonMath
open scoped NNReal BigOperators

variable {Ω A J Pending History Mark : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace Pending] [MeasurableSpace History]
  [MeasurableSpace Mark] [StandardBorelSpace Mark] [Nonempty Mark] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (I : Instrument (Ω := Ω) (Pending := Pending) (History := History) (Mark := Mark))

/-- 18.15.8, IM2.4; L701. P: the complete native finite trade
instrument on the original joint Brownian ground, with every native writer,
act, clock, pulse, causal delivery, holding/affordability/no-trade mark and
the declared represented paid-price read. Its full mark can include all
finite encounters and a uniformly selected opportunity; no first-trade
restriction is made. H: PM1.9--PM1.10's supplied complete finite mark-TV
certificate, PM1.11's positive reference acceptance reserve, two separated
reference accepted probabilities above its conditional allowance, and the
ordinary native floor. Supplied steps: none. C: the computed native mark
law is identified on actual paths, native acceptance is positive, both
native accepted atoms exceed their reference masses minus d_H, and retaining
both ordered cross terms gives variance >= (P_L-d_H)(P_H-d_H)(p_H-p_L)^2>0.
The denominator reserve is retained; no infinite-time persistence is inferred. -/
@[clause "18.15" 8]
theorem result_18_15_8_L701 {K : ℕ}
    (paid : OfferRecord A N n V Λ Mark → Option (Fin K)) (hm : Measurable paid)
    (floor : FloorOnly E) (reference : MarkedMass (Option (Fin K))) (eps : ℝ)
    (certificate : tv (nativePriceMass E I paid hm).mass reference.mass ≤ eps)
    (reserve : eps < ∑ k, reference.mass (some k))
    (grid : Fin K → ℝ) (L H : Fin K) (separated : grid L < grid H)
    (low : min 1 (2 * eps / ((∑ k, reference.mass (some k)) - eps)) <
      acceptedProbability (fun k ↦ reference.mass (some k)) L)
    (high : min 1 (2 * eps / ((∑ k, reference.mass (some k)) - eps)) <
      acceptedProbability (fun k ↦ reference.mass (some k)) H) :
    let mass := fun k ↦ (nativePriceMass E I paid hm).mass (some k)
    let P := acceptedProbability mass
    let Q := acceptedProbability (fun k ↦ reference.mass (some k))
    let d := min 1 (2 * eps / ((∑ k, reference.mass (some k)) - eps))
    nativePriceMass E I paid hm =
      MarkedMass.ofLaw μ (paid ∘ I.record E) (hm.comp (I.measurable_record E)) ∧
    0 < ∑ k, mass k ∧
    (Q L - d ≤ P L ∧ Q H - d ≤ P H) ∧
    (Q L - d) * (Q H - d) * (grid H - grid L) ^ 2 ≤ priceVariance P grid ∧
    0 < (Q L - d) * (Q H - d) * (grid H - grid L) ^ 2 := by
  dsimp only
  have hc := nativePrice_conditional E I paid hm reference eps certificate reserve
  have heps : 0 ≤ eps := (tv_nonneg _ _).trans certificate
  have hr : 0 < ∑ k, reference.mass (some k) := lt_of_le_of_lt heps reserve
  exact ⟨nativePrice_actual E I paid hm floor, hc.1,
    conditional_variance_lower _ _ grid (accepted_normalization _ hc.1)
      (accepted_normalization _ hr)
      (fun k ↦ div_nonneg ((nativePriceMass E I paid hm).nonnegative (some k)) hc.1.le)
      _ hc.2 L H separated low high⟩

end
end MindFormal.A678NativeRoles
