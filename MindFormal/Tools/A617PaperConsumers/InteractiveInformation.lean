import MindFormal.Tools.A617PaperConsumers.Information
import MindFormal.Tools.A617PaperConsumers.ExclusiveErrors
import Mathlib.Probability.Kernel.Composition.MeasureComp
set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory Page

variable {R U : Type*} [MeasurableSpace R] [MeasurableSpace U]

/-- The record space contains all available history. The received channel
may include the old record in U, so the common response instrument can retain
the complete path, every received value, and both complete timed records.
Fresh native innovations and test randomization belong to that instrument.
No terminal decision or successful native response is part of this definition. -/
def interactiveLaw (initial : Measure R) (channel : ℕ → Kernel R U)
    (native : ℕ → Kernel U R) : ℕ → Measure R
  | 0 => initial
  | n + 1 => native n ∘ₘ (channel n ∘ₘ interactiveLaw initial channel native n)

instance interactiveLaw_probability (initial : Measure R) [IsProbabilityMeasure initial]
    (channel : ℕ → Kernel R U) (native : ℕ → Kernel U R)
    [∀ n, IsMarkovKernel (channel n)] [∀ n, IsMarkovKernel (native n)] (m : ℕ) :
    IsProbabilityMeasure (interactiveLaw initial channel native m) := by
  induction m with
  | zero => exact ‹IsProbabilityMeasure initial›
  | succ m ih =>
    let := ih
    change IsProbabilityMeasure (native m ∘ₘ
      (channel m ∘ₘ interactiveLaw initial channel native m))
    infer_instance

/-- Equality is derived from the conditional received channels at every
accessible history, rather than assumed for the resulting complete record.
There is no independence assumption between opportunities or native events. -/
theorem interactive_laws_equal (initial : Measure R)
    (channel₀ channel₁ : ℕ → Kernel R U) (native : ℕ → Kernel U R)
    (hchannel : ∀ n, ∀ᵐ r ∂interactiveLaw initial channel₀ native n,
      channel₀ n r = channel₁ n r) :
    ∀ n, interactiveLaw initial channel₀ native n = interactiveLaw initial channel₁ native n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change native n ∘ₘ (channel₀ n ∘ₘ interactiveLaw initial channel₀ native n) =
      native n ∘ₘ (channel₁ n ∘ₘ interactiveLaw initial channel₁ native n)
    rw [Measure.comp_congr (hchannel n), ih]

theorem interactive_error_floor (initial : Measure R) [IsProbabilityMeasure initial]
    (channel₀ channel₁ : ℕ → Kernel R U) (native : ℕ → Kernel U R)
    [∀ n, IsMarkovKernel (channel₀ n)] [∀ n, IsMarkovKernel (channel₁ n)]
    [∀ n, IsMarkovKernel (native n)]
    (hchannel : ∀ n, ∀ᵐ r ∂interactiveLaw initial channel₀ native n,
      channel₀ n r = channel₁ n r)
    (m : ℕ) (A : Set R) (hA : MeasurableSet A) :
    1 ≤ (interactiveLaw initial channel₀ native m).real A +
      (interactiveLaw initial channel₁ native m).real Aᶜ := by
  rw [ ← interactive_laws_equal initial channel₀ channel₁ native hchannel m]
  exact (probReal_add_probReal_compl hA).ge

/-- The conditional interactive-channel obstruction for exclusive answers.
R is the entire available record and U can retain that record together with
the next received input. All refusals and third answers lie in both errors. -/
def InteractiveObstruction (R U : Type*) [MeasurableSpace R] [MeasurableSpace U] : Prop :=
  ∀ (initial : Measure R), IsProbabilityMeasure initial →
  ∀ (channel₀ channel₁ : ℕ → Kernel R U) (native : ℕ → Kernel U R),
  (∀ n, IsMarkovKernel (channel₀ n)) → (∀ n, IsMarkovKernel (channel₁ n)) →
  (∀ n, IsMarkovKernel (native n)) →
  (∀ n, ∀ᵐ r ∂interactiveLaw initial channel₀ native n, channel₀ n r = channel₁ n r) →
  ∀ m (A B : Set R), MeasurableSet A → MeasurableSet B → Disjoint A B →
    1 ≤ (interactiveLaw initial channel₀ native m).real Aᶜ +
      (interactiveLaw initial channel₁ native m).real Bᶜ

theorem interactive_obstruction : InteractiveObstruction R U := by
  intro initial hi channel₀ channel₁ native hc₀ hc₁ hn hchannel m A B hA hB hAB
  let := hi
  let := hc₀
  let := hc₁
  let := hn
  rw [ ← interactive_laws_equal initial channel₀ channel₁ native hchannel m]
  exact common_law_obstruction _ hA hB hAB

end
end MindFormal.A617PaperConsumers
