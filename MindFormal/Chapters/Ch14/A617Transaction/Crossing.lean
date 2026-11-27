import MindTag
import MindFormal.Example.A617Transaction.PairLaw
set_option linter.style.header false
set_option linter.style.longLine false
namespace MindFormal.A617Transaction
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter A617Market MindFormal.A617Transaction.Symmetric
open scoped NNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The specified drive-independent symmetric construction remains a
native experiment with both clocks, unequal III rates, nonconstant gain,
all II terms, D4 and action-dependent primary returns. The fifth source
rotates the kind-1 twins into independent innovations. Their complete III
drifts cancel; a positive entering contrast has positive finite loss chance. -/
@[clause "17.19" 5]
theorem result_17_19_5_L619 {ε Δ : ℝ} (hε : 0 < ε) (hΔ : 0 < Δ)
    (G : EquationGround Ω (Fin 5)) (hG : CompletedEquationGround G) :
    Nonempty (InstanceAdmission (independentMind ε)) ∧
    IndepFun (fun ω t ↦ twinInnovation ε G false t ω)
      (fun ω t ↦ twinInnovation ε G true t ω) G.μ ∧
    (∀ H : ℝ≥0, ∀ᵐ ω ∂G.μ, ∀ t c, (pairData hε Δ G hG H ω).driver t c=
      ∑ j, independentMatrix ε c j*G.brownian j ⟨t,t.property.1⟩ ω) ∧
    (∀ H : ℝ≥0, ∀ᵐ ω ∂G.μ, ∀ t : HorizonTime (H:ℝ), pairContrast hε Δ G hG H t ω=
      Δ+2*ε*G.brownian 4 ⟨t,t.property.1⟩ ω) ∧
    (∀ H : ℝ≥0, H≠0 → 0 < G.μ.real (pairCrossing hε Δ G hG H)) :=
  ⟨⟨independentAdmission hε⟩,twin_independent ε G,pair_original_driver hε Δ G hG,
    pair_contrast hε Δ G hG,fun _ hH ↦ pair_crossing_positive hε hΔ G hG hH⟩

/-- TR4.4 for this same complete construction. The individual kind-1
innovation amplitude is sqrt(2)*epsilon, so its difference amplitude is
2*epsilon. The finite law and its limiting probability are exact. -/
@[clause "17.19" 6]
theorem result_17_19_6_L619 {ε Δ : ℝ} (hε : 0 < ε) (hΔ : 0 < Δ)
    (G : EquationGround Ω (Fin 5)) (hG : CompletedEquationGround G) :
    (∀ H : ℝ≥0, H≠0 → G.μ.real (pairCrossing hε Δ G hG H)=
      2*(1-normalCDF (Δ/(2*ε*Real.sqrt H)))) ∧
    Tendsto (fun H : ℝ≥0 ↦ G.μ.real (pairCrossing hε Δ G hG H)) atTop (𝓝 1) :=
  ⟨fun _ hH ↦ pair_crossing_law hε hΔ G hG hH,pair_crossing_limit hε hΔ G hG⟩
end
end MindFormal.A617Transaction
