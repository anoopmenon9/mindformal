import MindFormal.Example.A910SearchReturns.SeedNative
import MindTag
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot

/-- 11.7.4. A raw crossing can seed later recruitment but is not itself
recruitment, and the positive-probability seed-and-writing event has a
separate price. The 11.6.1 admitted instance (two contents, the cue 0 and
the thought 1, eight original independent sources with constant amplitudes
ε_j ∈ (0,10⁻¹⁰], every activity, relation and value coordinate its own),
started empty; the world presents the cue alone at 1 before 200 and from
218 and never presents the thought. The seed event: the thought's own
activity source follows the drive (3/4)t on [0,200] and every other source
stays within 10⁻⁷ of zero. Its probability is at least the R9 price
p = [∏_c (4/π)(e^{-A_c}-e^{-9A_c}/3)]² e^{-E} > 0, A_c = π²ε_c²·200/(8·10⁻¹⁴),
E the full energy of the drive; on it, with no focus, the thought's own
target stays at most 1/100 while its activity is at least 71/100 on
[3,200] (the raw crossing) and both links into it are written to at least
53/100000 by 200. The recruitment certificate is separate: the event that
also keeps the original increments on [200,224] within 10⁻⁷ has probability
at least p(1-q), q = min(1, Σ_c 2exp(-10⁻¹⁴/(2ε_c²·24))) < 1; on it both
activities are below the awareness bar 1/20000 at 218 (the crossing did not
persist), the links stay at least 53/100000, and the cue alone brings the
thought above the bar, x₁(224) ≥ 1/16000. Values, both writers and both
clocks stay live. -/
@[clause "11.7" 4]
theorem result_11_7_4_L910 {Ω : Type*} [MeasurableSpace Ω]
    (D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)) [IsProbabilityMeasure D.μ]
    {ε : Fin 8 → ℝ} (P : CueProtocol D ε) :
    (seedRun D).EvaluatedCompleteRun ∧ 0 < rawSeedPrice ε ∧ seedReadFailure ε < 1 ∧
    ∃ Eseed E : Set Ω, MeasurableSet Eseed ∧ MeasurableSet E ∧ E ⊆ Eseed ∧
      rawSeedPrice ε ≤ D.μ.real Eseed ∧
      rawSeedPrice ε * (1 - seedReadFailure ε) ≤ D.μ.real E ∧
      (∀ ω ∈ Eseed,
        (∀ t, ((seedRun D).globalData ω).driver t = D.driver.path t ω) ∧
        ((seedRun D).globalData ω).state 0 = 0 ∧
        (∀ t, 0 ≤ t → ((seedRun D).globalData ω).input t = seedSched t) ∧
        (∀ t ∈ Icc (0 : ℝ) 200, ((seedRun D).globalData ω).pulse t = 0) ∧
        (∀ t ∈ Icc (3 : ℝ) 200, 71 / 100 ≤ mindActivity (((seedRun D).globalData ω).state t) 1 ∧
          ((seedRun D).globalData ω).target 1 t ≤ 1 / 100) ∧
        (∀ j, 53 / 100000 ≤ mindRelation (((seedRun D).globalData ω).state 200) 1 j)) ∧
      (∀ ω ∈ E,
        (∀ t ∈ Icc (0 : ℝ) 224, ((seedRun D).globalData ω).pulse t = 0) ∧
        (∀ t ∈ Icc (200 : ℝ) 224, ∀ j,
          53 / 100000 ≤ mindRelation (((seedRun D).globalData ω).state t) 1 j) ∧
        (∀ i, mindActivity (((seedRun D).globalData ω).state 218) i < 1 / 20000) ∧
        1 / 16000 ≤ mindActivity (((seedRun D).globalData ω).state 224) 1) :=
  seed_native D P

end
end MindFormal.A910SearchReturns
