import MindFormal.Tools.A630PaperPrograms.Certificates
import MindTag

set_option linter.style.header false

namespace MindFormal.A630PaperPrograms
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

/-- 25.9.4, TM1.1. P: the preparation/initialization event and complete
correct-operation events of any prescribed finite primitive word on the
original probability space. Each operation includes its command, all
paper effects and deadline; no later repair changes this prefix. H: the
events are measurable. C: the exact all-correct-prefix probability is
(1-epsilon0) times the product of the actual conditional successes.
Initialization is paid; null-prefix later factors are immaterial. These
are actual conditional ratios, not marginal errors or an independent-noise
factorization, and not an identity for terminal correctness after recovery. -/
@[clause "25.9" 4]
theorem result_25_9_4_L635 (μ : Measure Ω) [IsProbabilityMeasure μ]
    (entry : Set Ω) (operation : ℕ → Set Ω)
    (he : MeasurableSet entry) (ho : ∀ j, MeasurableSet (operation j)) (n : ℕ) :
    μ.real (completePrefix entry operation n) =
      (1 - μ.real entryᶜ) * (∏ j ∈ Finset.range n, (1 - actualError μ entry operation j)) ∧
    μ.real (completePrefix entry operation n)ᶜ =
      1 - (1 - μ.real entryᶜ) *
        (∏ j ∈ Finset.range n, (1 - actualError μ entry operation j)) := by
  have hi := probReal_add_probReal_compl (μ := μ) he
  have hp := exact_prefix μ entry operation ho n
  have hc := probReal_add_probReal_compl (μ := μ) (completePrefix_measurable he ho n)
  have hi' : μ.real entry = 1 - μ.real entryᶜ := by linarith
  rw [hi'] at hp
  exact ⟨hp, by linarith⟩

/-- 25.9.5, TM1.2. P: the same complete physical operation certificates,
with initialization and every write/move/look/report included. H: failure
allowances in [0,1], preparation probability and conditional failure bounds
on the actual complete reachable prefixes. These are precisely the printed
conditional certificate premises; no successful native word is assumed.
C: prefix error is at most the product bill and at most the capped sum.
No independent errors, fixed later entering state, or empty clocks are used. -/
@[clause "25.9" 5]
theorem result_25_9_5_L635 (μ : Measure Ω) [IsProbabilityMeasure μ]
    (entry : Set Ω) (operation : ℕ → Set Ω)
    (he : MeasurableSet entry) (ho : ∀ j, MeasurableSet (operation j))
    (p₀ : ℝ) (hp₀ : p₀ ∈ Icc (0 : ℝ) 1) (hentry : 1 - p₀ ≤ μ.real entry)
    (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1)
    (cert : ∀ j, 0 < μ.real (completePrefix entry operation j) →
      actualError μ entry operation j ≤ p j) (n : ℕ) :
    μ.real (completePrefix entry operation n)ᶜ ≤
      1 - (1 - p₀) * (∏ j ∈ Finset.range n, (1 - p j)) ∧
    1 - (1 - p₀) * (∏ j ∈ Finset.range n, (1 - p j)) ≤
      min 1 (p₀ + ∑ j ∈ Finset.range n, p j) :=
  complete_error_bill μ entry operation he ho p₀ hp₀ hentry p hp cert n

end
end MindFormal.A630PaperPrograms
