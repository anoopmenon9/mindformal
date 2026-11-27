import MindFormal.Tools.SequentialEvents

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- First failures pay actual conditional prices on the preceding successful
prefix. Neither the actual bits nor their failures are assumed independent. -/
theorem conditional_prefix_bill (initial : Set Ω) (stage : ℕ → Set Ω)
    (p : ℕ → ℝ) (hp : ∀ k,0 ≤ p k)
    (hstep : ∀ k,μ.real ((initial ∩ prefixEvent stage k) ∩ (stage k)ᶜ) ≤
      p k*μ.real (initial ∩ prefixEvent stage k)) (count : ℕ) :
    μ.real (initial ∩ prefixEvent stage count)ᶜ ≤
      μ.real initialᶜ+∑ k ∈ Finset.range count,p k := by
  induction count with
  | zero => simp [prefixEvent]
  | succ k ih =>
    have he : (initial ∩ prefixEvent stage (k+1))ᶜ=
        (initial ∩ prefixEvent stage k)ᶜ ∪
          ((initial ∩ prefixEvent stage k) ∩ (stage k)ᶜ) := by
      ext ω
      simp only [prefixEvent,Set.mem_compl_iff,Set.mem_inter_iff,Set.mem_union]
      tauto
    rw [he,Finset.sum_range_succ]
    have hone : μ.real (initial ∩ prefixEvent stage k) ≤ 1 := measureReal_le_one
    have hh := (hstep k).trans (mul_le_of_le_one_right (hp k) hone)
    exact (measureReal_union_le _ _).trans (by linarith)

/-- A finite battery pays its initialization, ordinary blocks, Draw blocks,
and separately charged paper/information errors exactly once. -/
theorem classified_prefix_bill (initial : Set Ω) (stage : ℕ → Set Ω)
    (isDraw : ℕ → Bool) {po ps : ℝ} (ho : 0 ≤ po) (hs : 0 ≤ ps)
    (hstep : ∀ k,μ.real ((initial ∩ prefixEvent stage k) ∩ (stage k)ᶜ) ≤
      (if isDraw k then ps else po)*μ.real (initial ∩ prefixEvent stage k))
    (count : ℕ) (ordinary draws : ℕ)
    (hordinary : (Finset.filter (fun k ↦ isDraw k=false) (Finset.range count)).card=ordinary)
    (hdraws : (Finset.filter (fun k ↦ isDraw k=true) (Finset.range count)).card=draws) :
    μ.real (initial ∩ prefixEvent stage count)ᶜ ≤
      μ.real initialᶜ+(ordinary : ℝ)*po+(draws : ℝ)*ps := by
  have hp : ∀ k,0 ≤ (if isDraw k then ps else po) := by
    intro k
    split_ifs <;> assumption
  have hh := conditional_prefix_bill initial stage (fun k ↦ if isDraw k then ps else po)
    hp hstep count
  have he : (∑ k ∈ Finset.range count,if isDraw k then ps else po)=
      (ordinary : ℝ)*po+(draws : ℝ)*ps := by
    rw [Finset.sum_ite]
    simp only [Finset.sum_const,nsmul_eq_mul,hdraws]
    have hc : (Finset.filter (fun k ↦ ¬ isDraw k=true) (Finset.range count)).card=ordinary := by
      simpa only [Bool.not_eq_true] using hordinary
    rw [hc]
    ring
  rw [he] at hh
  linarith

end
end MindFormal.A695LogicPaper.PrivatePaper
