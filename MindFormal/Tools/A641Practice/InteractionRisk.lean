import MindFormal.Tools.A641Practice.BernoulliRisk

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem information_risk_smul {m : MeasurableSpace Ω} (hm : m≤m₀)
    (γ : ℝ) (Y : Ω →₂[μ] ℝ) : informationRisk hm (γ • Y)=γ^2*informationRisk hm Y := by
  simp only [informationRisk,recordRisk,recordPosterior,map_smul,Submodule.coe_smul,← smul_sub,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]

/-- The interaction information error for the actual independent factor
records. The sign channels may retain any number of repeated reports. -/
theorem interaction_information_risk {s r : Bool → MeasurableSpace Ω}
    (hs : ∀ i,s i≤m₀) (hr : ∀ i,r i≤s i) (hind : iIndep s μ)
    (X : Bool → Ω → ℝ) (hX : ∀ i,StronglyMeasurable[s i] (X i))
    (hsgn : ∀ i ω,X i ω=-1 ∨ X i ω=1) (Y : Ω →₂[μ] ℝ)
    (hY : Y=ᵐ[μ] fun ω ↦ ∏ i,X i ω) (γ : ℝ) :
    let ν := fun i ↦ channelVariance (μ:=μ) ⟨r i,(hr i).trans (hs i)⟩ (X i)
    informationRisk (m:=⨆ i,r i) (iSup_le (fun i ↦ (hr i).trans (hs i))) (γ • Y)=
      γ^2*(ν true+ν false-ν true*ν false) := by
  dsimp only
  have hb (i : Bool) (ω : Ω) : |X i ω|≤1 := by
    rcases hsgn i ω with h|h <;> rw [h] <;> norm_num
  have hsq (i : Bool) : (∫ ω,(X i ω)^2 ∂μ)=1 := by
    have he : (fun ω ↦ (X i ω)^2)=fun _ ↦ (1:ℝ) := by
      funext ω
      rcases hsgn i ω with h|h <;> rw [h] <;> norm_num
    rw [he]
    simp
  rw [information_risk_smul,independent_channel_risk hs hr hind X hX hb Y hY]
  simp only [Fintype.prod_bool,hsq]
  ring

theorem centered_channel_bot (r : {m : MeasurableSpace Ω // m≤m₀}) (hr : r.val=⊥)
    (X : Ω → ℝ) (hmean : ∫ ω,X ω ∂μ=0) (hsq : ∫ ω,(X ω)^2 ∂μ=1) :
    channelVariance (μ:=μ) r X=1 := by
  dsimp only [channelVariance,clippedPosterior]
  rw [hr,condExp_bot,hmean]
  simpa using hsq

end
end MindFormal.A641Practice
