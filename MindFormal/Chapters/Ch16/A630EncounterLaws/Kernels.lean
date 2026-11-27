import MindTag
import MindFormal.Tools.A630EncounterLaws.History
import MindFormal.Tools.A630EncounterLaws.MarkLimit

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory Page
open scoped BigOperators ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- OM1 section 5: complete conditional next-state/mark kernels, on the
same retained history, give sum-of-errors control of the full finite
record distribution. Any stopped certificate must include escape in its
row errors. An invariant law is neither needed nor inferred here. -/
@[clause "19.13" 21]
theorem result_19_13_21_L631 (K L : ℕ → Kernel (Recorded X Y) (X × Y))
    [∀ n, IsMarkovKernel (K n)] [∀ n, IsMarkovKernel (L n)]
    (initial : Measure (Recorded X Y)) [IsProbabilityMeasure initial]
    (ε : ℕ → ℝ) (rows : ∀ n h, totalVariation (K n h) (L n h) ≤ ε n) (R : ℕ) :
    totalVariation (evolving (fun n ↦ recordStep (K n) n) initial R)
      (evolving (fun n ↦ recordStep (L n) n) initial R) ≤ ∑ n ∈ Finset.range R, ε n :=
  complete_history_tv K L initial ε rows R

/-- OM1 section 5's separate stationary bill: actual and reference
invariants, reference minorization, state and full-mark row errors and
both positive lower free masses yield the three stated TV prices.
Finite-time enclosures do not supply these stationary hypotheses. -/
@[clause "19.13" 22]
theorem result_19_13_22_L631 (K L : Kernel X X) [IsMarkovKernel K] [IsMarkovKernel L]
    (M R : Kernel X Y) [IsMarkovKernel M] [IsMarkovKernel R]
    (P Q ν : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure ν] {χ εP εK d : ℝ} (hc : 0 < χ) (hc1 : χ ≤ 1)
    (minor : ∀ x, ENNReal.ofReal χ • ν ≤ L x)
    (states : ∀ x, totalVariation (K x) (L x) ≤ εP)
    (marks : ∀ x, totalVariation (M x) (R x) ≤ εK)
    (hP : K ∘ₘ P=P) (hQ : L ∘ₘ Q=Q)
    (free : Set Y) (hf : MeasurableSet free) (hd : 0 < d)
    (dp : d ≤ (M ∘ₘ P).real free) (dq : d ≤ (R ∘ₘ Q).real free) :
    totalVariation P Q ≤ εP/χ ∧
      totalVariation (M ∘ₘ P) (R ∘ₘ Q) ≤ εP/χ+εK ∧
      totalVariation (cond (M ∘ₘ P) free) (cond (R ∘ₘ Q) free) ≤
        min 1 (2*(εP/χ+εK)/d) :=
  stationary_bill K L M R P Q ν hc hc1 minor states marks hP hQ free hf hd dp dq

/-- OM1 section 1: a changing calendar step pays its uniform kernel
error in addition to the limiting kernel's contraction. The limiting
invariant and one-step minorization are distinct printed conditions. -/
@[clause "19.13" 31]
theorem result_19_13_31_L631 (K P : Kernel X X) [IsMarkovKernel K] [IsMarkovKernel P]
    (ν π ϖ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    [IsProbabilityMeasure ϖ] {χ ε : ℝ} (hc : 0 < χ) (hc1 : χ ≤ 1)
    (minor : ∀ x, ENNReal.ofReal χ • ν ≤ P x)
    (inv : P ∘ₘ π=π) (rows : ∀ x, totalVariation (K x) (P x) ≤ ε) :
    totalVariation (K ∘ₘ ϖ) π ≤ (1-χ)*totalVariation ϖ π+ε :=
  calendar_step K P ν π ϖ hc hc1 minor inv rows

/-- OM1 section 1: iteration of the changing-calendar recurrence gives
state-law convergence for uniformly vanishing kernel errors, including
nonsummable errors and full refresh. Scalar payoff convergence is not a
premise or a replacement for these complete kernel conditions. -/
@[clause "19.13" 34]
theorem result_19_13_34_L631 (K : ℕ → Kernel X X) [∀ n, IsMarkovKernel (K n)]
    (P : Kernel X X) [IsMarkovKernel P] (ν π initial : Measure X)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure π] [IsProbabilityMeasure initial]
    {χ : ℝ} (hc : 0 < χ) (hc1 : χ ≤ 1)
    (minor : ∀ x, ENNReal.ofReal χ • ν ≤ P x) (inv : P ∘ₘ π=π)
    (ε : ℕ → ℝ) (rows : ∀ n x, totalVariation (K n x) (P x) ≤ ε n)
    (vanishing : Tendsto ε atTop (nhds 0)) :
    Tendsto (fun n ↦ totalVariation (evolving K initial n) π) atTop (nhds 0) :=
  calendar_tendsto K P ν π initial hc hc1 minor inv ε rows vanishing

/-- OM1 section 1: a complete-state TV limit plus uniformly converging
mark kernels yields the complete mark limit. A positive limiting free
mass then yields eventual positive actual free mass and convergence of
the actual free-act read, with absent acts retained by that read. -/
@[clause "19.13" 35]
theorem result_19_13_35_L631 {D : Type*} [MeasurableSpace D]
    (P : ℕ → Measure X) [∀ n, IsProbabilityMeasure (P n)]
    (π : Measure X) [IsProbabilityMeasure π]
    (M : ℕ → Kernel X Y) [∀ n, IsMarkovKernel (M n)]
    (R : Kernel X Y) [IsMarkovKernel R]
    (states : Tendsto (fun n ↦ totalVariation (P n) π) atTop (nhds 0))
    (δ : ℕ → ℝ) (rows : ∀ n x, totalVariation (M n x) (R x) ≤ δ n)
    (vanishing : Tendsto δ atTop (nhds 0))
    (free : Set Y) (hf : MeasurableSet free) (positive : 0 < (R ∘ₘ π).real free)
    (act : Y → D) (ha : Measurable act) :
    Tendsto (fun n ↦ totalVariation (M n ∘ₘ P n) (R ∘ₘ π)) atTop (nhds 0) ∧
      (∀ᶠ n in atTop, 0 < (M n ∘ₘ P n).real free) ∧
      Tendsto (fun n ↦ totalVariation ((cond (M n ∘ₘ P n) free).map act)
        ((cond (R ∘ₘ π) free).map act)) atTop (nhds 0) := by
  have hm := marks_tendsto P π M R states δ rows vanishing
  exact ⟨hm,(free_tendsto _ _ free hf positive hm).1,
    projected_free_tendsto _ _ free hf positive hm act ha⟩

end
end MindFormal.A630EncounterLaws
