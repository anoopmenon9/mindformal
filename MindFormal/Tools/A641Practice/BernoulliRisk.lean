import MindFormal.Tools.A641Practice.PosteriorRisk
import Mathlib.Probability.ConditionalExpectation

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {Ω ι : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit m₀ in
theorem bit_bound {x : ℝ} (h : x=0 ∨ x=1) : |x|≤1 := by
  rcases h with rfl|rfl <;> norm_num

omit m₀ in
theorem bit_square {x : ℝ} (h : x=0 ∨ x=1) : x^2=x := by
  rcases h with rfl|rfl <;> norm_num

theorem bernoulli_channel_risk [Fintype ι] {s r : ι → MeasurableSpace Ω}
    (hs : ∀ i,s i≤m₀) (hr : ∀ i,r i≤s i) (hind : iIndep s μ)
    (X : ι → Ω → ℝ) (hX : ∀ i,StronglyMeasurable[s i] (X i))
    (hbit : ∀ i ω,X i ω=0 ∨ X i ω=1) (π : ℝ) (hmean : ∀ i,∫ ω,X i ω ∂μ=π)
    (Y : Ω →₂[μ] ℝ) (hY : Y=ᵐ[μ] fun ω ↦ ∏ i,X i ω) :
    informationRisk (m:=⨆ i,r i) (iSup_le (fun i ↦ (hr i).trans (hs i))) Y=
      π^(Fintype.card ι)-∏ i,(π-channelVariance (μ:=μ) ⟨r i,(hr i).trans (hs i)⟩ (X i)) := by
  have he (i : ι) : (∫ ω,(X i ω)^2 ∂μ)=π := by
    simpa only [bit_square (hbit _ _)] using hmean i
  rw [independent_channel_risk hs hr hind X hX (fun i ω ↦ bit_bound (hbit i ω)) Y hY]
  simp only [he,Finset.prod_const,Finset.card_univ]

/-- An exact record of the listed factors; unlisted factors supply no record. -/
abbrev exactBitRecord [DecidableEq ι] (s : ι → MeasurableSpace Ω) (observed : Finset ι)
    (i : ι) : MeasurableSpace Ω := if i∈observed then s i else ⊥

omit m₀ in
theorem product_observed [Fintype ι] [DecidableEq ι] (observed : Finset ι) (π : ℝ) :
    (∏ i,if i∈observed then π else π^2)=
      π^(Fintype.card ι)*π^(Fintype.card ι-observed.card) := by
  classical
  have he (i : ι) : (if i∈observed then π else π^2)=
      π*(if i∈observed then 1 else π) := by split_ifs <;> ring
  simp only [he,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
  congr 1
  have hcompl : (fun i : ι ↦ if i∈observed then (1:ℝ) else π)=
      fun i ↦ if i∈observedᶜ then π else 1 := by
    funext i
    simp only [Finset.mem_compl]
    split_ifs <;> rfl
  rw [hcompl,Fintype.prod_ite_mem]
  simp only [Finset.prod_const,Finset.card_compl]

/-- Exact-factor posterior and information error. Independence concerns the
whole factor sigma-algebras, so no independence of errors after conditioning
on a successful read is asserted. -/
theorem exact_factor_risk [Fintype ι] [DecidableEq ι] {s : ι → MeasurableSpace Ω}
    (hs : ∀ i,s i≤m₀) (hind : iIndep s μ)
    (X : ι → Ω → ℝ) (hX : ∀ i,StronglyMeasurable[s i] (X i))
    (hbit : ∀ i ω,X i ω=0 ∨ X i ω=1) (π : ℝ) (hπ : π∈Icc 0 1)
    (hmean : ∀ i,∫ ω,X i ω ∂μ=π) (observed : Finset ι)
    (Y : Ω →₂[μ] ℝ) (hY : Y=ᵐ[μ] fun ω ↦ ∏ i,X i ω) :
    informationRisk (m:=⨆ i,exactBitRecord s observed i)
      (iSup_le (fun i ↦ (by
        by_cases hi : i∈observed
        · simpa [exactBitRecord,hi] using hs i
        · simp [exactBitRecord,hi]))) Y=
      π^(Fintype.card ι)*(1-π^(Fintype.card ι-observed.card)) := by
  let r := exactBitRecord s observed
  have hr (i : ι) : r i≤s i := by
    dsimp only [r,exactBitRecord]
    split_ifs <;> simp
  let hm : (⨆ i,r i)≤m₀ := iSup_le (fun i ↦ (hr i).trans (hs i))
  let P : ι → Ω → ℝ := fun i ω ↦ if i∈observed then X i ω else π
  have hPm (i : ι) : StronglyMeasurable[r i] (P i) := by
    by_cases hi : i∈observed
    · have hle : s i≤r i := by simp [r,exactBitRecord,hi]
      simpa only [P,hi,ite_true] using (hX i).mono hle
    · simp only [P,hi,ite_false]
      exact stronglyMeasurable_const
  have hPb (i : ι) (ω : Ω) : |P i ω|≤1 := by
    by_cases hi : i∈observed
    · simpa [P,hi] using bit_bound (hbit i ω)
    · simp only [P,hi,ite_false,abs_of_nonneg hπ.1]
      exact hπ.2
  have hPc (i : ι) : P i=ᵐ[μ] μ[X i|r i] := by
    have hXi := integrable_bounded_one ((hX i).mono (hs i)) (fun ω ↦ bit_bound (hbit i ω)) (μ:=μ)
    by_cases hi : i∈observed
    · simp only [P,r,exactBitRecord,hi,ite_true]
      rw [condExp_of_stronglyMeasurable (hs i) (hX i) hXi]
    · simp only [P,r,exactBitRecord,hi,ite_false,condExp_bot,hmean i]
      rfl
  have hp := product_posterior hs hr hind X P hX hPm
    (fun i ω ↦ bit_bound (hbit i ω)) hPb hPc
  have hc := (Lp.memLp Y).condExpL2_ae_eq_condExp (𝕜:=ℝ) hm
  rw [Lp.toLp_coeFn] at hc
  have hpost : recordPosterior hm Y=ᵐ[μ] fun ω ↦ ∏ i,P i ω :=
    hc.trans ((condExp_congr_ae hY).trans hp.symm)
  have hx2 (i : ι) : (∫ ω,(X i ω)^2 ∂μ)=π := by
    simpa only [bit_square (hbit _ _)] using hmean i
  have hp2 (i : ι) : (∫ ω,(P i ω)^2 ∂μ)=if i∈observed then π else π^2 := by
    by_cases hi : i∈observed
    · simpa [P,hi] using hx2 i
    · simp [P,hi]
  change informationRisk hm Y=_
  rw [information_risk_identity hm Y,independent_second_moment hs hind X hX Y hY,
    independent_second_moment hs hind P (fun i ↦ (hPm i).mono (hr i)) _ hpost]
  simp only [hx2,hp2,Finset.prod_const,Finset.card_univ,product_observed]
  ring

omit [IsProbabilityMeasure μ] in
/-- Losing information by passing to a function of the available record
cannot reduce the optimal squared error. Independent private randomization
may be included in that available record. -/
theorem information_risk_mono {m₁ m₂ : MeasurableSpace Ω}
    (h₁ : m₁≤m₀) (h₂ : m₂≤m₀) (hle : m₁≤m₂) (Y : Ω →₂[μ] ℝ) :
    informationRisk h₂ Y ≤ informationRisk h₁ Y := by
  have h := record_risk_decomposition h₂ Y (recordPosterior h₁ Y)
    ((aestronglyMeasurable_condExpL2 h₁ Y).mono hle)
  change informationRisk h₁ Y=informationRisk h₂ Y+executionRisk h₂ Y (recordPosterior h₁ Y) at h
  have hn : 0≤executionRisk h₂ Y (recordPosterior h₁ Y) := sq_nonneg _
  linarith

end
end MindFormal.A641Practice
