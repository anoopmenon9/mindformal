import MindFormal.Run.A641Practice.Teaching
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set Filter
open scoped Topology
variable {C T Λ E : Type*} {n K : ℕ} [Fintype C] [Fintype Λ] [MeasurableSpace E]

/-- AS6.3 uses the specified elapsed-time gain occupation and held
profiles. All cross-cue predictors and the binding writer enter its rate.
The finite trajectory and limit follow from that entire averaged row;
neither is asserted as an unqualified native mean. -/
@[clause "23.9" 4]
theorem result_23_9_4_L646 (d : MindDriftData C n T Λ) (factors : Fin K → C) (outcome : C)
    {Ccue xcue eteach xteach m₁ m₂ mcap w₀ : ℝ}
    (hK : 0 < K) (hβ : d.β ∈ Ioo (0:ℝ) 1)
    (hC : 0 < Ccue) (hx : 0 < xcue) (he : 0 < eteach) (hi : 0 < xteach)
    (h₂ : 0 ≤ m₂) (h₁₂ : m₂ ≤ m₁) (hc : 0 < mcap)
    (W : ℝ → Fin K → ℝ)
    (P : ∀ t, TeachingProfiles (E:=E) d factors outcome (W t) Ccue xcue eteach xteach m₁ m₂ mcap)
    (hstart : ∀ j, W 0 j=w₀)
    (hW : ∀ t, 0 ≤ t → ∀ j, HasDerivWithinAt (fun s ↦ W s j) ((P t).meanWriter j) (Ici 0) t) :
    let a := teachingAverage K ((1-d.β)*Ccue*xcue) (d.β*xteach) m₁ m₂ mcap
    let f := Ccue*((1-d.β)*eteach+d.β*xteach)*mcap
    0 < a ∧ 0 < f/a ∧
      (∀ t, 0 ≤ t → ∀ j, W t j=teachingCurve a f w₀ t) ∧
      (∀ j, Tendsto (fun t ↦ W t j) atTop (𝓝 (f/a))) := by
  have hd : 0 ≤ (1-d.β)*Ccue*xcue := (mul_pos (mul_pos (sub_pos.mpr hβ.2) hC) hx).le
  have hb : 0 < d.β*xteach := mul_pos hβ.1 hi
  have ha := (teaching_rates hK hd hb h₂ h₁₂ hc).2
  refine ⟨ha,div_pos (mul_pos (mul_pos hC ?_) hc) ha,?_⟩
  · exact add_pos (mul_pos (sub_pos.mpr hβ.2) he) hb
  apply teaching_trajectory hK hd hb h₂ h₁₂ hc W hstart
  intro t ht j
  simpa only [(P t).mean_writer j] using hW t ht j

end
end MindFormal.A641Practice
