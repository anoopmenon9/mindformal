import MindFormal.Tools.A641Practice.InteractionRisk
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- AS4 section 5, at its fixed independent calibrated channel comparison.
The target is a pure interaction of fair signs. The same B record is kept
while A precision changes. Both risks and each residual variance are actual
record projections, derived from the independent channels. No B record gives
exactly zero information gain; an informative B record and a positive A
precision gain give strictly positive information gain. The exact actual
read/cost comparison still charges execution and communication loss.
Repeated same-kind reports are retained together in their own channel. -/
@[clause "23.8" 18]
theorem result_23_8_18_L646 {s r₀ r₁ : Bool → MeasurableSpace Ω}
    (hs : ∀ i,s i≤m₀) (hr₀ : ∀ i,r₀ i≤s i) (hr₁ : ∀ i,r₁ i≤s i)
    (hind : iIndep s μ) (hB : r₁ false=r₀ false)
    (X : Bool → Ω → ℝ) (hX : ∀ i,StronglyMeasurable[s i] (X i))
    (hsgn : ∀ i ω,X i ω=-1 ∨ X i ω=1) (hmean : ∀ i,∫ ω,X i ω ∂μ=0)
    (Y : Ω →₂[μ] ℝ) (hY : Y=ᵐ[μ] fun ω ↦ ∏ i,X i ω) (γ : ℝ) :
    let ν₀ := fun i ↦ channelVariance (μ:=μ) ⟨r₀ i,(hr₀ i).trans (hs i)⟩ (X i)
    let ν₁ := fun i ↦ channelVariance (μ:=μ) ⟨r₁ i,(hr₁ i).trans (hs i)⟩ (X i)
    let h₀ : (⨆ i,r₀ i)≤m₀ := iSup_le (fun i ↦ (hr₀ i).trans (hs i))
    let h₁ : (⨆ i,r₁ i)≤m₀ := iSup_le (fun i ↦ (hr₁ i).trans (hs i))
    let I₀ := informationRisk h₀ (γ • Y)
    let I₁ := informationRisk h₁ (γ • Y)
    I₀-I₁=γ^2*(ν₀ true-ν₁ true)*(1-ν₀ false) ∧
    (r₀ false=⊥ → I₀=γ^2 ∧ I₁=γ^2) ∧
    (γ≠0 → 0<ν₀ true-ν₁ true → ν₀ false<1 → 0<I₀-I₁) ∧
    ∀ (read₀ read₁ : Ω →₂[μ] ℝ), AEStronglyMeasurable[⨆ i,r₀ i] read₀ μ →
      AEStronglyMeasurable[⨆ i,r₁ i] read₁ μ → ∀ (C₀ C₁ : ℝ),
      (recordRisk (γ • Y) read₁+C₁ < recordRisk (γ • Y) read₀+C₀ ↔
        γ^2*(ν₀ true-ν₁ true)*(1-ν₀ false) >
          executionRisk h₁ (γ • Y) read₁-executionRisk h₀ (γ • Y) read₀+C₁-C₀) := by
  dsimp only
  let ν₀ := fun i ↦ channelVariance (μ:=μ) ⟨r₀ i,(hr₀ i).trans (hs i)⟩ (X i)
  let ν₁ := fun i ↦ channelVariance (μ:=μ) ⟨r₁ i,(hr₁ i).trans (hs i)⟩ (X i)
  let h₀ : (⨆ i,r₀ i)≤m₀ := iSup_le (fun i ↦ (hr₀ i).trans (hs i))
  let h₁ : (⨆ i,r₁ i)≤m₀ := iSup_le (fun i ↦ (hr₁ i).trans (hs i))
  have hb : ν₁ false=ν₀ false := by
    dsimp only [ν₀,ν₁,channelVariance,clippedPosterior]
    rw [hB]
  have hi₀ := interaction_information_risk hs hr₀ hind X hX hsgn Y hY γ
  have hi₁ := interaction_information_risk hs hr₁ hind X hX hsgn Y hY γ
  change informationRisk h₀ (γ • Y)=γ^2*(ν₀ true+ν₀ false-ν₀ true*ν₀ false) at hi₀
  change informationRisk h₁ (γ • Y)=γ^2*(ν₁ true+ν₁ false-ν₁ true*ν₁ false) at hi₁
  have hgain : informationRisk h₀ (γ • Y)-informationRisk h₁ (γ • Y)=
      γ^2*(ν₀ true-ν₁ true)*(1-ν₀ false) := by rw [hi₀,hi₁,hb];ring
  refine ⟨hgain,?_,?_,?_⟩
  · intro hbot
    have hsq : (∫ ω,(X false ω)^2 ∂μ)=1 := by
      have he : (fun ω ↦ (X false ω)^2)=fun _ ↦ (1:ℝ) := by
        funext ω
        rcases hsgn false ω with h|h <;> rw [h] <;> norm_num
      rw [he]
      simp
    have hv : ν₀ false=1 := centered_channel_bot _ hbot _ (hmean false) hsq
    rw [hi₀,hi₁,hb,hv]
    constructor <;> ring
  · intro hγ hA hB'
    rw [hgain]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero hγ) hA) (sub_pos.mpr hB')
  · intro read₀ read₁ hr0 hr1 C₀ C₁
    have hd₀ := record_risk_decomposition h₀ (γ • Y) read₀ hr0
    have hd₁ := record_risk_decomposition h₁ (γ • Y) read₁ hr1
    change _ < _ ↔ _ > executionRisk h₁ (γ • Y) read₁-executionRisk h₀ (γ • Y) read₀+C₁-C₀
    rw [← hgain,hd₀,hd₁]
    constructor <;> intro h <;> linarith

end
end MindFormal.A641Practice
