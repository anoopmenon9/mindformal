import MindFormal.Example.A908NativePairs.ResponsiveNative
import MindTag
set_option linter.style.header false

namespace MindFormal.A908NativePairs
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot

/-- 04.30.4. Greater surprise alone does not imply a stronger final link.
The admitted responsive witness family: two contents, scalar value at one
horizon, c(r)=r, k(δ)=δ, ψ(z)=[z]₊, zero residue, D(u,q,v)=u+q/100,
M(z)=1+z/(1+z), Y=O=x, zero world input, eight original independent
Brownian sources with positive amplitudes at most 1/10000. The paired
runs share every original innovation and start identically in every
relation, activity and trace (receiver x=r=1/2, cue x=r=1/4, W₀₁=1, all
other links zero, cue value zero); only the receiver's initial value
differs, 2 (high) versus 1 (low). On a measurable event of probability at
least 1-16exp(-50): both drivers are the original innovations; the actual
first IV search of each run selects the receiver at time zero, so through
h=1/10000<ρ the receiver is examined in both; throughout [0,h] the high
run has strictly larger absolute complete surprise and strictly larger
gain; and yet its link W₀₁ ends lower by at least h/50. Hence
Pr(W_H(h) < W_L(h)) > 1/2. All writers, values, traces and both native
clocks stay live. -/
@[clause "04.30" 4]
theorem result_04_30_4_L908 {Ω : Type*} [MeasurableSpace Ω]
    (D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)) [IsProbabilityMeasure D.μ]
    {ε : Fin 8 → ℝ} (P : RespProtocol D ε) :
    (∀ ω, ((respHigh D).start ω).val = respStart 2 ∧ (D.start ω).val = respStart 1) ∧
    (∀ c : RespIndex, (∀ a k u, c ≠ .inr (.inr (.inl (a, k, u)))) →
      respStart 2 c = respStart 1 c) ∧
    D.EvaluatedCompleteRun ∧ (respHigh D).EvaluatedCompleteRun ∧
    (∃ E : Set Ω, MeasurableSet E ∧ 1 - 16 * Real.exp (-50) ≤ D.μ.real E ∧
      ∀ ω ∈ E,
        (∀ t, (D.globalData ω).driver t = D.driver.path t ω) ∧
        (∀ t, ((respHigh D).globalData ω).driver t = D.driver.path t ω) ∧
        ((((respHigh D).globalData ω).native respH true).search 0).event = some (0, 0) ∧
        (((D.globalData ω).native respH true).search 0).event = some (0, 0) ∧
        (∀ t ∈ Icc 0 respH, ((respHigh D).globalData ω).pulse t = respPulse ∧
          (D.globalData ω).pulse t = respPulse ∧
          (|respDelta ((D.globalData ω).state t)| <
            |respDelta (((respHigh D).globalData ω).state t)|) ∧
          respData.gain (fun a b ↦ |assembledResidual respData ((D.globalData ω).input t)
              ((D.globalData ω).state t) a b|) <
            respData.gain (fun a b ↦ |assembledResidual respData
              (((respHigh D).globalData ω).input t) (((respHigh D).globalData ω).state t) a b|)) ∧
        mindRelation (((respHigh D).globalData ω).state respH) 0 1 -
          mindRelation ((D.globalData ω).state respH) 0 1 ≤ -(respH / 50)) ∧
    1 / 2 < D.μ.real {ω | mindRelation (((respHigh D).globalData ω).state respH) 0 1 <
      mindRelation ((D.globalData ω).state respH) 0 1} := by
  obtain ⟨h1, h2, h3⟩ := resp_native D P
  refine ⟨fun ω ↦ ⟨rfl, by rw [P.start ω]; rfl⟩, fun c hc ↦ respStart_match 2 1 c hc, h1, h2, h3,
    resp_native_half D P⟩

end
end MindFormal.A908NativePairs
