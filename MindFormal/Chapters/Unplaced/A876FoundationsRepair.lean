import MindFormal.Chapters.Unplaced.A876FoundationsRepair.Writers
import MindFormal.Chapters.Unplaced.A876FoundationsRepair.Continuation
import MindFormal.Chapters.Unplaced.A876FoundationsRepair.Laws
set_option linter.style.header false
set_option linter.unusedFintypeInType false

namespace MindFormal.A876FoundationsRepair
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 04.10.3: realizable native protocols with the printed stopped-domain
physical pathwise uniqueness and S4 coefficient identities have identical
coupled paths. Every actual focus/action boundary, release and residual
pulse expiry lies in the computed finite block decomposition. Transport
preserves the native random input/start/coefficient localizations and all
original Brownian rows. No uniform HSLocalCoeff.Realization is assumed. -/
@[clause "04.10" 3]
theorem result_04_10_3_L877
    {E E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
    {H : ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    {D : ProtocolDomain (Ω := Ω) (N := N) (n := n) (V := V) (Λ := Λ)}
    (c : NativeSourceComparison E E' H τ D) :
    ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), t ≤ H → (t : WithTop ℝ≥0) ≤ τ ω →
      E.observed.path a t ω = E'.observed.path a t ω :=
  native_source_matched_modes c

end
end MindFormal.A876FoundationsRepair
