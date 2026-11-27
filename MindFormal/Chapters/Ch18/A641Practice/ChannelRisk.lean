import MindFormal.Tools.A641Practice.BernoulliRisk
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {Ω ι : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- AS6.13 on independent per-factor observation channels, retaining all
repeated measurements in their own channel. The Bernoulli factors have the
same mean pi and the target is their conjunction. The posterior product is
proved from independence; the variances are actual posterior squared errors.
This is information error, before any native execution discrepancy. -/
@[clause "23.9" 23]
theorem result_23_9_23_L646 [Fintype ι] {s r : ι → MeasurableSpace Ω}
    (hs : ∀ i,s i≤m₀) (hr : ∀ i,r i≤s i) (hind : iIndep s μ)
    (X : ι → Ω → ℝ) (hX : ∀ i,StronglyMeasurable[s i] (X i))
    (hbit : ∀ i ω,X i ω=0 ∨ X i ω=1) (π : ℝ) (hmean : ∀ i,∫ ω,X i ω ∂μ=π)
    (Y : Ω →₂[μ] ℝ) (hY : Y=ᵐ[μ] fun ω ↦ ∏ i,X i ω) :
    informationRisk (m:=⨆ i,r i) (iSup_le (fun i ↦ (hr i).trans (hs i))) Y=
      π^(Fintype.card ι)-∏ i,(π-channelVariance (μ:=μ) ⟨r i,(hr i).trans (hs i)⟩ (X i)) :=
  bernoulli_channel_risk hs hr hind X hX hbit π hmean Y hY

/-- AS6.12: exactly R of K independent Bernoulli bits give the displayed
optimal squared error. Each independent factor sigma-algebra may also contain
independent private noise. Any private record made only from the listed
factors and that noise is a subrecord and cannot improve this optimum; every
read using only that subrecord pays at least the same risk. An extra
informative input must be included in the record and changes this premise. -/
@[clause "23.9" 17]
theorem result_23_9_17_L646 [Fintype ι] [DecidableEq ι] {s : ι → MeasurableSpace Ω}
    (hs : ∀ i,s i≤m₀) (hind : iIndep s μ)
    (X : ι → Ω → ℝ) (hX : ∀ i,StronglyMeasurable[s i] (X i))
    (hbit : ∀ i ω,X i ω=0 ∨ X i ω=1) (π : ℝ) (hπ : π∈Icc 0 1)
    (hmean : ∀ i,∫ ω,X i ω ∂μ=π) (observed : Finset ι)
    (Y : Ω →₂[μ] ℝ) (hY : Y=ᵐ[μ] fun ω ↦ ∏ i,X i ω) :
    let r := exactBitRecord s observed
    let hm : (⨆ i,r i)≤m₀ := iSup_le (fun i ↦ by
      by_cases hi : i∈observed
      · simpa [r,exactBitRecord,hi] using hs i
      · simp [r,exactBitRecord,hi])
    informationRisk hm Y=π^(Fintype.card ι)*(1-π^(Fintype.card ι-observed.card)) ∧
    ∀ (privateRecord : {m : MeasurableSpace Ω // m≤⨆ i,r i}) (read : Ω →₂[μ] ℝ),
      AEStronglyMeasurable[privateRecord.val] read μ →
      π^(Fintype.card ι)*(1-π^(Fintype.card ι-observed.card)) ≤ recordRisk Y read := by
  dsimp only
  have h := exact_factor_risk hs hind X hX hbit π hπ hmean observed Y hY
  refine ⟨h,?_⟩
  intro privateRecord read hread
  have hm : (⨆ i,exactBitRecord s observed i)≤m₀ := iSup_le (fun i ↦ by
    by_cases hi : i∈observed
    · simpa [exactBitRecord,hi] using hs i
    · simp [exactBitRecord,hi])
  have hmono := information_risk_mono (privateRecord.property.trans hm) hm privateRecord.property Y
  have hd := record_risk_decomposition (privateRecord.property.trans hm) Y read hread
  have hn : 0≤executionRisk (privateRecord.property.trans hm) Y read := sq_nonneg _
  rw [h] at hmono
  linarith

end
end MindFormal.A641Practice
