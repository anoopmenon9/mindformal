import MindFormal.Example.A695LearningValue.PriceConditionalRead
import MindFormal.Tools.A695LearningValue.LabelAverages

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set MeasureTheory PriceStatistics
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

def D (information priced : Bool) (P : ReadBudget information) {noise : ℝ}
    (hn : 0 < noise) (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) : ℝ :=
  distinction (observedLaw information priced 0 P hn G hG ω)
    (observedLaw information priced 1 P hn G hG ω)
def X (information priced : Bool) (P : ReadBudget information) {noise : ℝ}
    (hn : 0 < noise) (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) : ℝ :=
  excess (observedLaw information priced 0 P hn G hG ω)
    (observedLaw information priced 1 P hn G hG ω)

def bounds (distinct : Prop) [Decidable distinct] (ε d x : ℝ) : Prop :=
  if distinct then 1-2*ε ≤ d ∧ (1-2*ε)^2 ≤ x else d ≤ 2*ε ∧ x ≤ 8*ε^2

theorem label_bounds (information priced : Bool) (p q : Law (Fin 4)) {ε : ℝ}
    (he : 0 ≤ ε) (he1 : ε ≤ 1 / 2)
    (hp : 1 - ε ≤ p.mass (labelCode (winner information priced 0)))
    (hq : 1 - ε ≤ q.mass (labelCode (winner information priced 1))) :
    bounds (information=priced) ε (distinction p q) (excess p q) := by
  cases information <;> cases priced
  · exact distinct_labels p q he1 (by decide : (0:Fin 4)≠1)
      (by simpa [winner,labelCode] using hp) (by simpa [winner,labelCode] using hq)
  · exact common_label p q he (by linarith) 2
      (by simpa [winner,labelCode] using hp) (by simpa [winner,labelCode] using hq)
  · exact common_label p q he (by linarith) 3
      (by simpa [winner,labelCode] using hp) (by simpa [winner,labelCode] using hq)
  · exact distinct_labels p q he1 (by decide : (2:Fin 4)≠3)
      (by simpa [winner,labelCode] using hp) (by simpa [winner,labelCode] using hq)

/-- The finite original-noise witness includes its acquired positive bank,
its past-measurable paid seed, conditional marginal labels, their product
read and averaging over shared random training. No probability-one
preparation or noisy infinite-time limit is claimed. -/
theorem native_outcomes (information : Bool) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1 / 2) :
    ∃ P : ReadBudget information, ∃ noise : ℝ, ∃ hn : 0 < noise,
      ∀ priced : Bool, ∃ dose seed,
        0 ≤ dose ∧ MeasurableSet seed ∧ MeasurableSet[G.filtration 8] seed ∧
        0 < G.μ seed ∧ ‖rows priced dose-limitingRow priced‖ < P.d/2 ∧
        (∀ ω ∈ seed, Prepared information priced P hn G hG ω) ∧
        (∀ᵐ ω ∂G.μ, ω ∈ seed → ∀ view : Fin 2,
          1-ε ≤ (observedLaw information priced view P hn G hG ω).mass
            (labelCode (winner information priced view))) ∧
        (∀ᵐ ω ∂G.μ, ω ∈ seed →
          bounds (information=priced) ε (D information priced P hn G hG ω)
            (X information priced P hn G hG ω)) ∧
        bounds (information=priced) ε
          (average G.μ seed (D information priced P hn G hG))
          (average G.μ seed (X information priced P hn G hG)) := by
  let := G.probability
  obtain ⟨P⟩ := read_budget_exists information
  obtain ⟨noise,hn,hread⟩ := conditional_read information P G hG he
  refine ⟨P,noise,hn,?_⟩
  intro priced
  obtain ⟨dose,seed,hdose,hm,hpast,hpos,hrows,hprep,hl⟩ := hread priced
  have hb : ∀ᵐ ω ∂G.μ, ω ∈ seed →
      bounds (information=priced) ε (D information priced P hn G hG ω)
        (X information priced P hn G hG ω) := by
    filter_upwards [hl] with ω hω hs
    exact label_bounds information priced _ _ he.le he1 (hω hs 0) (hω hs 1)
  have hmeas (view : Fin 2) (i : Fin 4) :
      Measurable (fun ω ↦ (observedLaw information priced view P hn G hG ω).mass i) :=
    ConditionalLabels.law_mass_measurable _ (G.filtration.le _) _ _ i
  have hD : Integrable (D information priced P hn G hG) G.μ :=
    distinction_integrable _ _ (hmeas 0) (hmeas 1)
  have hX : Integrable (X information priced P hn G hG) G.μ :=
    excess_integrable _ _ (hmeas 0) (hmeas 1)
  refine ⟨dose,seed,hdose,hm,hpast,hpos,hrows,hprep,hl,hb,?_⟩
  by_cases h : information=priced
  · simp only [bounds,h,ite_true] at hb ⊢
    exact ⟨average_lower hm hpos hD (hb.mono fun _ hh hs ↦ (hh hs).1),
      average_lower hm hpos hX (hb.mono fun _ hh hs ↦ (hh hs).2)⟩
  · simp only [bounds,h,ite_false] at hb ⊢
    exact ⟨average_upper hm hpos hD (hb.mono fun _ hh hs ↦ (hh hs).1),
      average_upper hm hpos hX (hb.mono fun _ hh hs ↦ (hh hs).2)⟩

/-- The evaluated error level makes both directions strict, including
excess distinction above the repeated-view variability. -/
theorem evaluated_error_bounds :
    (1-2*(1/100:ℝ)=98/100) ∧ (2*(1/100:ℝ)=2/100) ∧
    ((1-2*(1/100:ℝ))^2=9604/10000) ∧ (8*(1/100:ℝ)^2=8/10000) ∧
    (2*(1/100:ℝ)<1-2*(1/100:ℝ)) ∧ (8*(1/100:ℝ)^2<(1-2*(1/100:ℝ))^2) := by
  norm_num

end
end MindFormal.A695LearningValue.Price
