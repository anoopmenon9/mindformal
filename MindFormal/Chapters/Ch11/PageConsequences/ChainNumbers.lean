import MindFormal.Chapters.Ch11.PageConsequences.Chain
import MindFormal.Chapters.Ch11.ReachablePassage.Certificate
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.PageConsequences
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- C1's exact uniform-product chain length, including the two endpoints.
The floor applies to a sufficient probability guarantee, not an exact task law. -/
theorem chain_length {p τ : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hτ : 0 < τ) (hτ1 : τ < 1) (k : ℕ) :
    τ ≤ p^k ↔ k ≤ ⌊Real.log τ/Real.log p⌋₊ := by
  have hlp : Real.log p < 0 := Real.log_neg hp hp1
  have hlt : Real.log τ < 0 := Real.log_neg hτ hτ1
  rw [Nat.le_floor_iff (div_nonneg_of_nonpos hlt.le hlp.le),le_div_iff_of_neg hlp]
  rw [← Real.log_pow]
  exact (Real.log_le_log_iff hτ (pow_pos hp k)).symm

theorem chain_endpoints {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    (∀ k : ℕ, τ ≤ (1:ℝ)^k) ∧ (∀ k : ℕ, 0 < k → ¬ τ ≤ (0:ℝ)^k) := by
  constructor
  · intro k; simpa using hτ1
  · intro k hk; simpa only [zero_pow (Nat.ne_of_gt hk),not_le] using hτ

/-- Separately priced acquisition multiplies the whole guarantee. At its
own probability threshold only zero uses are guaranteed when 0<p<1. -/
theorem acquired_chain_length {p p0 τ : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hp0 : 0 < p0) (hτ : 0 < τ) (hτ0 : τ < p0) (k : ℕ) :
    (τ ≤ p0*p^k ↔ k ≤ ⌊Real.log (τ/p0)/Real.log p⌋₊) := by
  rw [mul_comm p0,← div_le_iff₀ hp0]
  exact chain_length hp hp1 (div_pos hτ hp0) ((div_lt_one hp0).mpr hτ0) k

theorem acquisition_endpoints {p0 τ : ℝ} (hp0 : 0 < p0) (hτ : 0 < τ)
    (hτ0 : τ ≤ p0) :
    (∀ k : ℕ, τ ≤ p0*(1:ℝ)^k) ∧
    (∀ k : ℕ, 0 < k → ¬ τ ≤ p0*(0:ℝ)^k) ∧
    (∀ p : ℝ, 0 < p → p < 1 → ∀ k : ℕ, (p0 ≤ p0*p^k ↔ k=0)) ∧
    (∀ p : ℝ, ∀ k : ℕ, ¬ τ ≤ (0:ℝ)*p^k) := by
  refine ⟨fun _ ↦ by simpa using hτ0,?_,?_,?_⟩
  · intro k hk; simpa [zero_pow (Nat.ne_of_gt hk)] using hτ
  · intro p hp hp1 k
    constructor
    · intro h
      by_contra hn
      have hpow : p^k < 1 := pow_lt_one₀ hp.le hp1 hn
      nlinarith only [h,hpow,hp0]
    · intro hk; simp [hk]
  · intro p k; simpa using hτ

/-- The finite capacity certificate uses every individual settled margin.
A sufficient binding certificate can fail harmlessly, so only its inclusion
in the final event licenses equality in the separate product theorem. -/
theorem capacity_margins {Ω I : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (good : Set Ω)
    (hm : MeasurableSet good) (ε error α : ℝ) (mass : 1-ε ≤ μ.real good)
    (x : Ω → I → ℝ) (settled : I → ℝ) (S : Finset I)
    (tube : ∀ ω ∈ good, ∀ i ∈ S, |x ω i-settled i| ≤ error) :
    ((∀ i ∈ S, α+error < settled i) →
      1-ε ≤ μ.real {ω | ∀ i ∈ S, α < x ω i}) ∧
    ((∃ i ∈ S, settled i+error < α) →
      μ.real {ω | ∀ i ∈ S, α ≤ x ω i} ≤ min 1 ε) := by
  constructor
  · intro margins
    apply mass.trans (measureReal_mono ?_)
    intro ω hω i hi
    have hh := (abs_le.mp (tube ω hω i hi)).1
    linarith [margins i hi]
  · rintro ⟨i,hi,margin⟩
    apply le_min measureReal_le_one
    have sub : {ω | ∀ j ∈ S, α ≤ x ω j} ⊆ goodᶜ := by
      intro ω hω hg
      have hh := (abs_le.mp (tube ω hg i hi)).2
      linarith [hω i hi]
    have hc := probReal_add_probReal_compl (μ := μ) hm
    exact (measureReal_mono sub).trans (by linarith)

end
end MindFormal.PageConsequences
