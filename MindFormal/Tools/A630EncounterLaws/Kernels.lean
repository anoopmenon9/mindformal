import MindFormal.Tools.A640Standards.KernelError
import MindFormal.Tools.A640SharedReports.StationaryError
import Mathlib.Analysis.SpecificLimits.Basic

set_option linter.style.header false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory A617Market Page A640Standards.KernelError
open scoped BigOperators ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Data processing keeps the complete record as the parent law. -/
theorem map_tv (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : X → Y) (hf : Measurable f) :
    totalVariation (P.map f) (Q.map f) ≤ totalVariation P Q := by
  rw [(totalVariation_attained (P.map f) (Q.map f)).1]
  let s := densityDecision (P.map f) (Q.map f)
  have hs := densityDecision_measurable (P.map f) (Q.map f)
  have hb := (totalVariation_attained P Q).2 (f ⁻¹' s) (hf hs)
  rw [Measure.real, Measure.map_apply hf hs, Measure.real, Measure.map_apply hf hs]
  exact (le_abs_self _).trans (by simpa only [measureReal_def,abs_sub_comm] using hb)

def evolving (K : ℕ → Kernel X X) (P : Measure X) : ℕ → Measure X
  | 0 => P
  | n+1 => K n ∘ₘ evolving K P n

theorem evolving_probability (K : ℕ → Kernel X X) [∀ n, IsMarkovKernel (K n)]
    (P : Measure X) [IsProbabilityMeasure P] (n : ℕ) :
    IsProbabilityMeasure (evolving K P n) := by
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure P)
  | succ n ih =>
    let := ih
    exact inferInstanceAs (IsProbabilityMeasure (K n ∘ₘ evolving K P n))

/-- The common retained space can be the complete history. Consequently
this estimate applies to adaptive record kernels without independence. -/
theorem history_tv (K L : ℕ → Kernel X X)
    [∀ n, IsMarkovKernel (K n)] [∀ n, IsMarkovKernel (L n)]
    (P : Measure X) [IsProbabilityMeasure P] (ε : ℕ → ℝ)
    (rows : ∀ n x, totalVariation (K n x) (L n x) ≤ ε n) (R : ℕ) :
    totalVariation (evolving K P R) (evolving L P R) ≤ ∑ n ∈ Finset.range R, ε n := by
  let : ∀ n, IsProbabilityMeasure (evolving K P n) := evolving_probability K P
  let : ∀ n, IsProbabilityMeasure (evolving L P n) := evolving_probability L P
  induction R with
  | zero =>
    rw [evolving, evolving, (totalVariation_attained P P).1]
    simp
  | succ n ih =>
    have ht := totalVariation_triangle (K n ∘ₘ evolving K P n)
      (L n ∘ₘ evolving K P n) (L n ∘ₘ evolving L P n)
    have hr := row_error (K n) (L n) (evolving K P n) (rows n)
    have hc := channel_tv (evolving K P n) (evolving L P n) (L n)
    change totalVariation (K n ∘ₘ evolving K P n) (L n ∘ₘ evolving L P n) ≤ _
    rw [Finset.sum_range_succ]
    linarith

/-- OM1's changing-calendar step, with the limiting invariant equation
and its actual minorization retained as separate printed holds. -/
theorem calendar_step (K P : Kernel X X) [IsMarkovKernel K] [IsMarkovKernel P]
    (ν π ϖ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    [IsProbabilityMeasure ϖ] {χ ε : ℝ} (hc : 0 < χ) (hc1 : χ ≤ 1)
    (minor : ∀ x, ENNReal.ofReal χ • ν ≤ P x)
    (inv : P ∘ₘ π = π) (rows : ∀ x, totalVariation (K x) (P x) ≤ ε) :
    totalVariation (K ∘ₘ ϖ) π ≤ (1-χ)*totalVariation ϖ π+ε := by
  have ht := totalVariation_triangle (K ∘ₘ ϖ) (P ∘ₘ ϖ) (P ∘ₘ π)
  have hr := row_error K P ϖ rows
  have hc := minorized_contraction P ν hc.le hc1 minor ϖ π
  rw [inv] at ht hc
  linarith

/-- The stationary bill uses actual invariant existence, uniform state
and full-mark errors, and both lower free masses. Finite tubes alone
supply none of the infinite-time hypotheses. -/
theorem stationary_bill (K L : Kernel X X) [IsMarkovKernel K] [IsMarkovKernel L]
    (M R : Kernel X Y) [IsMarkovKernel M] [IsMarkovKernel R]
    (P Q ν : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure ν] {χ εP εK d : ℝ} (hc : 0 < χ) (hc1 : χ ≤ 1)
    (minor : ∀ x, ENNReal.ofReal χ • ν ≤ L x)
    (states : ∀ x, totalVariation (K x) (L x) ≤ εP)
    (marks : ∀ x, totalVariation (M x) (R x) ≤ εK)
    (hP : K ∘ₘ P = P) (hQ : L ∘ₘ Q = Q)
    (free : Set Y) (hf : MeasurableSet free) (hd : 0 < d)
    (dp : d ≤ (M ∘ₘ P).real free) (dq : d ≤ (R ∘ₘ Q).real free) :
    totalVariation P Q ≤ εP/χ ∧
      totalVariation (M ∘ₘ P) (R ∘ₘ Q) ≤ εP/χ+εK ∧
      totalVariation (cond (M ∘ₘ P) free) (cond (R ∘ₘ Q) free) ≤
        min 1 (2*(εP/χ+εK)/d) := by
  have hs := invariant_error K L P Q ν hc hc1 minor states hP hQ
  have hm := (mark_error K L M R P Q ν hc hc1 minor states marks hP hQ).trans
    (min_le_right _ _)
  exact ⟨hs,hm,A640SharedReports.conditional_tv_lowerfree _ _ free hf hd dp dq hm⟩

end
end MindFormal.A630EncounterLaws
