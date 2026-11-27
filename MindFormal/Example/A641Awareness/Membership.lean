import MindFormal.Example.A641Awareness.TargetDifference
import MindFormal.Run.A641Awareness.BarSelection

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.ParameterFamily
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

theorem select_membership (P Q : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (x r : ℝ≥0) (W : ℝ) (v : Fin 2 → ℝ)
    (hx : 0 < x) (hq : (x:ℝ)+(Real.tanh (v 0)+Real.tanh (v 1))/10 < 10)
    (ordered : ∀ᵐ ω ∂G.μ,∃ δ : ℝ,0 < δ ∧ ∀ t ∈ Ioo 0 δ,
      mindActivity ((global Q G hG x r W v ω).state t) 0 <
        mindActivity ((global P G hG x r W v ω).state t) 0) :
    ∃ (n : ℕ) (q : ℚ),0 < q ∧ 0 < G.μ {ω |
      mindActivity ((withReadBar (global Q G hG x r W v ω) q).state (1/((n:ℝ)+1))) 0 < q ∧
      (q:ℝ) ≤ mindActivity ((withReadBar (global P G hG x r W v ω) q).state (1/((n:ℝ)+1))) 0} := by
  let : IsProbabilityMeasure G.μ := G.probability
  have quiet (D : Parameters) (ω : Ω) :
      ∃ H : ℝ≥0,0 < H ∧ ∀ t ∈ Icc (0:ℝ) H,∀ i,
        (global D G hG x r W v ω).reads.attention
          (physicalReadState i ((global D G hG x r W v ω).realPath t)) <
            (global D G hG x r W v ω).reads.attentionBar := by
    obtain ⟨H,hH,_,hquiet⟩ := initial_quiet D G hG x r W v hq ω
    exact ⟨H,hH,hquiet⟩
  exact native_bar_selection G.μ
    (fun ω ↦ global P G hG x r W v ω) (fun ω ↦ global Q G hG x r W v ω) 0
    (quiet P) (quiet Q) (fun ω ↦ by rw [global_start];exact hx) ordered

end
end MindFormal.A641Awareness.ParameterFamily
