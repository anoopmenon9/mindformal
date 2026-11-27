import MindFormal.Run.A678NativeEncounter.Encounter
import MindFormal.Run.MarkedRows
import MindFormal.Tools.A678NativeRoles.PriceVariance

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678NativeRoles
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise A678NativeEncounter
open A617Market MarketComparisonMath
open scoped NNReal BigOperators

instance finitePriceMeasurableSpace (K : ℕ) : MeasurableSpace (Option (Fin K)) := ⊤
instance finitePriceMeasurableSingleton (K : ℕ) :
    MeasurableSingletonClass (Option (Fin K)) := ⟨fun _ ↦ trivial⟩

variable {Ω A J Pending History Mark : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace Pending] [MeasurableSpace History]
  [MeasurableSpace Mark] [StandardBorelSpace Mark] [Nonempty Mark] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (I : Instrument (Ω := Ω) (Pending := Pending) (History := History) (Mark := Mark))

/-- The full finite trade instrument is an external read of the actual
joint encounter. Its mark may retain an entire finite trade vector and the
declared uniform opportunity/slot. The decoder reads paid prices, with
`none` for refusal, infeasibility or no trade. No independence, quiet focus,
finite memory, constant loading or first-purchase restriction is imposed. -/
def nativePriceMass {K : ℕ} (paid : OfferRecord A N n V Λ Mark → Option (Fin K))
    (hp : Measurable paid) : MarkedMass (Option (Fin K)) :=
  MarkedMass.ofLaw (I.kernel E ∘ₘ μ.map (I.enter E)) paid hp

theorem nativePrice_actual {K : ℕ}
    (paid : OfferRecord A N n V Λ Mark → Option (Fin K)) (hp : Measurable paid)
    (floor : FloorOnly E) :
    nativePriceMass E I paid hp =
      MarkedMass.ofLaw μ (paid ∘ I.record E) (hp.comp (I.measurable_record E)) := by
  have he : (nativePriceMass E I paid hp).mass =
      (MarkedMass.ofLaw μ (paid ∘ I.record E) (hp.comp (I.measurable_record E))).mass := by
    funext z
    change (I.kernel E ∘ₘ μ.map (I.enter E)).real (paid ⁻¹' {z}) =
      μ.real ((paid ∘ I.record E) ⁻¹' {z})
    rw [I.marginal E floor]
    exact map_measureReal_apply (I.measurable_record E) (hp (measurableSet_singleton z))
  have extMass : ∀ p q : MarkedMass (Option (Fin K)), p.mass = q.mass → p = q := by
    intro p q h
    cases p
    cases q
    dsimp only at h
    cases h
    rfl
  exact extMass _ _ he

/-- PM1.11 normalization is derived from the certificate's full mark-TV
bound, including no trade. The positive acceptance reserve stays explicit. -/
theorem nativePrice_conditional {K : ℕ}
    (paid : OfferRecord A N n V Λ Mark → Option (Fin K)) (hp : Measurable paid)
    (reference : MarkedMass (Option (Fin K))) (eps : ℝ)
    (certificate : tv (nativePriceMass E I paid hp).mass reference.mass ≤ eps)
    (reserve : eps < ∑ k, reference.mass (some k)) :
    0 < ∑ k, (nativePriceMass E I paid hp).mass (some k) ∧
      tv (acceptedProbability (fun k ↦ (nativePriceMass E I paid hp).mass (some k)))
        (acceptedProbability (fun k ↦ reference.mass (some k))) ≤
          min 1 (2 * eps / ((∑ k, reference.mass (some k)) - eps)) := by
  apply conditional_tv _ _ (fun k ↦ (nativePriceMass E I paid hp).nonnegative _)
    (fun k ↦ reference.nonnegative _) eps _ reserve
  rw [markedTV_option _ _ (nativePriceMass E I paid hp).total reference.total]
  exact certificate

end
end MindFormal.A678NativeRoles
