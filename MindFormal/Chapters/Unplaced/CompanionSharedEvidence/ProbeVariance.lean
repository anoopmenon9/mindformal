import MindFormal.Run.CompanionSharedEvidence.ProbeVariance
import MindTag

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory Set Filter Asymptotics
open scoped NNReal Topology BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E F : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  (P : NativeProbe E) (Q : NativeProbe F)

/-- The actual native future success instrument includes the entering state,
release clocks, pulses, world, further learning and deadline. The ordinary
quiet training interval makes its full public record deterministic. Every
record-only predictor pays variance plus its squared bias, the mean attains
that lower bound, and its error is t Gamma+o(t). Smoothness, moment-domain,
localization and boundary compatibility are printed premises, not inferred
from a threshold test. Supplied proof steps: none. -/
@[clause "19.11" 1]
theorem result_19_11_1 {H : ℝ≥0} (quiet : QuietTraining E H)
    (ω₀ : Ω) (domain : NativeProbe.GeneratorDomain P ω₀) :
    (∀ t : ℝ≥0, t ≤ H → NativeProbe.PublicRisk P t ω₀) ∧
    (fun t ↦ variance (P.competence t) μ-t*P.gamma ω₀) =o[𝓝[>] 0] (fun t ↦ t) :=
  P.least_public_record quiet ω₀ domain

/-- The two admitted copies use the same native probe on identically
distributed independently driven training states. Their exact squared
competence difference is twice the first variance, so its expansion is
2t Gamma+o(t). This is independence of actual native outcomes, and neither
an independent observer read nor an asserted insensitive-probe witness.
Supplied proof steps: none. -/
@[clause "19.11" 2]
theorem result_19_11_2 (ω₀ : Ω) (domain : NativeProbe.GeneratorDomain P ω₀)
    (independent : ∀ t, IndepFun (P.competence t) (Q.competence t) μ)
    (same : ∀ t, IdentDistrib (P.competence t) (Q.competence t) μ μ) :
    (∀ t, (∫ ω, (P.competence t ω-Q.competence t ω)^2 ∂μ) =
      2*variance (P.competence t) μ) ∧
    (fun t ↦ (∫ ω, (P.competence t ω-Q.competence t ω)^2 ∂μ)-
      2*t*P.gamma ω₀) =o[𝓝[>] 0] (fun t ↦ t) :=
  P.independent_competence Q ω₀ domain independent same

/-- The private block is a W-only block of the ORIGINAL native amplitude.
An actual future probe's nonzero derivative in one such direction proves
the strictly positive lower coefficient and small-time variance, and two
independent identical-law native copies differ with positive probability.
No existence of a smooth sensitive native probe is asserted; C2 alone does
not imply this premise. Supplied proof steps: none. -/
@[clause "19.11" 3]
theorem result_19_11_3 (ω₀ : Ω) (domain : NativeProbe.GeneratorDomain P ω₀)
    (block : Finset J) (structural : NativeProbe.PrivateStructural (E := E) ω₀ block)
    (j : J) (hj : j ∈ block) (sensitive : P.derivativeDirection ω₀ j ≠ 0)
    (independent : ∀ t, IndepFun (P.competence t) (Q.competence t) μ)
    (same : ∀ t, IdentDistrib (P.competence t) (Q.competence t) μ μ) :
    NativeProbe.PrivateStructural (E := E) ω₀ block ∧
    (∑ k ∈ block, (P.derivativeDirection ω₀ k)^2) ≤ P.gamma ω₀ ∧
    0 < ∑ k ∈ block, (P.derivativeDirection ω₀ k)^2 ∧
    0 < P.gamma ω₀ ∧
    (∀ᶠ t in 𝓝[>] 0, 0 < variance (P.competence t) μ) ∧
    (∀ᶠ t in 𝓝[>] 0, 0 < μ {ω | P.competence t ω ≠ Q.competence t ω}) := by
  obtain ⟨hs,hl,hp,hg,hv⟩ := P.private_native_sensitivity ω₀ domain block structural j hj sensitive
  exact ⟨hs,hl,hp,hg,hv,P.private_copy_separation Q ω₀ domain hg independent same⟩

/-- OM3.4--5 on the same actual native continuation: deterministic complete
public training record, attained least risk t Gamma+o(t), independent-copy
2t Gamma+o(t), positive W-only private sensitivity when certified, and the
finite probability margin for every justified remainder and 0<m<1.
All writers, both clocks, complete future probe returns and original sources
remain native. Supplied proof steps: none. -/
@[clause "19.14" 9]
theorem result_19_14_9 {H : ℝ≥0} (quiet : QuietTraining E H)
    (ω₀ : Ω) (domain : NativeProbe.GeneratorDomain P ω₀)
    (independent : ∀ t, IndepFun (P.competence t) (Q.competence t) μ)
    (same : ∀ t, IdentDistrib (P.competence t) (Q.competence t) μ μ) :
    ((∀ t : ℝ≥0, t ≤ H → NativeProbe.PublicRisk P t ω₀) ∧
      (fun t ↦ variance (P.competence t) μ-t*P.gamma ω₀) =o[𝓝[>] 0] (fun t ↦ t)) ∧
    ((∀ t, (∫ ω, (P.competence t ω-Q.competence t ω)^2 ∂μ) =
      2*variance (P.competence t) μ) ∧
      (fun t ↦ (∫ ω, (P.competence t ω-Q.competence t ω)^2 ∂μ)-
        2*t*P.gamma ω₀) =o[𝓝[>] 0] (fun t ↦ t)) ∧
    (∀ block : Finset J, NativeProbe.PrivateStructural (E := E) ω₀ block →
      ∀ j ∈ block, P.derivativeDirection ω₀ j ≠ 0 →
      (∑ k ∈ block, (P.derivativeDirection ω₀ k)^2) ≤ P.gamma ω₀ ∧
      0 < P.gamma ω₀ ∧
      ∀ᶠ t in 𝓝[>] 0, 0 < μ {ω | P.competence t ω ≠ Q.competence t ω}) ∧
    (∀ t m remainder : ℝ, 0 < m → m < 1 →
      2*t*P.gamma ω₀-remainder ≤ ∫ ω, (P.competence t ω-Q.competence t ω)^2 ∂μ →
      max 0 (2*t*P.gamma ω₀-remainder-m^2)/(1-m^2) ≤
        μ.real {ω | m < |P.competence t ω-Q.competence t ω|}) := by
  refine ⟨P.least_public_record quiet ω₀ domain,
    P.independent_competence Q ω₀ domain independent same, ?_, ?_⟩
  · intro block hs j hj hn
    obtain ⟨_,hl,_,hg,_⟩ := P.private_native_sensitivity ω₀ domain block hs j hj hn
    exact ⟨hl,hg,P.private_copy_separation Q ω₀ domain hg independent same⟩
  · exact P.competence_separation_margin Q ω₀

end
end MindFormal.CompanionSharedEvidence
