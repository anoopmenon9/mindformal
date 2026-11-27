import MindTag
import MindFormal.Tools.A630EncounterLaws.ScalarCalendar

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Filter
open scoped Topology NNReal

/-- OM1 section 4, in its fixed-coefficient scalar comparison. Centering
the experienced payoff vectors gives the actual contrast forcing. Bounded
contrasts, an arbitrary centered entering mean, positive acquisition gain,
strict retention and positive blank variance give both directions of
contrast/mean/act convergence. The finite-start noise is the sum of every
retained blank variance; its positive lower bound and stationary limit,
response continuity and injectivity, and compactness are proved internally.
No endogenous calendar or moving-coefficient claim is made. -/
@[clause "19.13" 17]
theorem result_19_13_17_L631 {C : Type*} [Fintype C] [Nonempty C] [LinearOrder C]
    (U : ℕ → C → ℝ) (initial : C → ℝ) (hi : centered initial)
    {q b H : ℝ} (hq : 0 ≤ q) (hq1 : q<1) (hb : 0<b)
    (bounded : ∀ n a, |centerVector (U n) a| ≤ H)
    (blank : ℝ≥0) (hblank : 0<blank) :
    let h := fun n ↦ centerVector (U n)
    let z := retainedMean q b h initial
    let σ := fun n ↦ NNReal.sqrt (retainedVariance q blank n)
    ((∃ v, Tendsto h atTop (𝓝 v)) ↔ ∃ v, Tendsto z atTop (𝓝 v)) ∧
      ((∃ v, Tendsto z atTop (𝓝 v)) ↔
        ∃ p, Tendsto (fun n ↦ Quantal.response (gaussianErrors (σ n)) (z (n+1))) atTop (𝓝 p)) :=
  scalar_calendar_iff _ initial (fun n ↦ centerVector_centered (U n)) hi hq hq1 hb
    bounded blank hblank

end
end MindFormal.A630EncounterLaws
