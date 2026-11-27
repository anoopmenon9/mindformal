import MindFormal.Run.ReceiptTiming.Accounting

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open MeasureTheory
open scoped BigOperators

variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype T] [Fintype Λ]

abbrev ValueIndex := C × Fin n × T

def values (s : ℝ → MindState C n T Λ) (t : ℝ) (i : ValueIndex (C := C) (T := T) (n := n)) : ℝ :=
  mindValue (s t) i.1 i.2.1 i.2.2

def valueDrift (d : MindDriftData C n T Λ) (u : ℝ → C → ℝ)
    (s : ℝ → MindState C n T Λ) (t : ℝ) (i : ValueIndex (C := C) (T := T) (n := n)) : ℝ :=
  d.presence (mindTrace (s t) i.1) * d.η i.2.1 *
    d.response (assembledResidual d (u t) (s t) i.2.2) i.2.1

/-- III is extracted from the complete assembled equation. Its residual still
contains all contents, rates, kinds, deliveries and actual trace velocities.
The driver is the original aggregate coordinate driver, with no restriction
on its Brownian representation or the cardinality of its original sources. -/
theorem actual_fixedRead (d : MindDriftData C n T Λ)
    (u q : ℝ → C → ℝ) (s ξ : ℝ → MindState C n T Λ)
    (ell : ValueIndex (C := C) (T := T) (n := n) → ℝ) (t₀ t₁ : ℝ)
    (hi : ∀ i : ValueIndex (C := C) (T := T) (n := n), IntervalIntegrable
      (fun t ↦ assembledDrift d (u t) (q t) (s t) (.inr (.inr (.inl i)))) volume t₀ t₁)
    (heq : ∀ i : ValueIndex (C := C) (T := T) (n := n),
      s t₁ (.inr (.inr (.inl i))) - s t₀ (.inr (.inr (.inl i))) =
        (∫ t in t₀..t₁, assembledDrift d (u t) (q t) (s t) (.inr (.inr (.inl i)))) +
          (ξ t₁ (.inr (.inr (.inl i))) - ξ t₀ (.inr (.inr (.inl i))))) :
    fixedRead ell (values s) t₁ - fixedRead ell (values s) t₀ =
      (∫ t in t₀..t₁, readDrift ell (valueDrift d u s) t) +
        (fixedRead ell (values ξ) t₁ - fixedRead ell (values ξ) t₀) :=
  fixedRead_accounting ell (values s) (valueDrift d u s) (values ξ) t₀ t₁ hi heq

/-- W2.1 for two complete actual III continuations. Each arm supplies its
own full input, focus history, state and original aggregate innovation.
No equality of entering banks, kernels, drifts or innovations is assumed. -/
theorem actual_two_history (d : MindDriftData C n T Λ)
    (u₁ q₁ u₂ q₂ : ℝ → C → ℝ) (s₁ ξ₁ s₂ ξ₂ : ℝ → MindState C n T Λ)
    (ell : ValueIndex (C := C) (T := T) (n := n) → ℝ) (t₀ t₁ : ℝ)
    (hi₁ : ∀ i : ValueIndex (C := C) (T := T) (n := n), IntervalIntegrable
      (fun t ↦ assembledDrift d (u₁ t) (q₁ t) (s₁ t) (.inr (.inr (.inl i)))) volume t₀ t₁)
    (hi₂ : ∀ i : ValueIndex (C := C) (T := T) (n := n), IntervalIntegrable
      (fun t ↦ assembledDrift d (u₂ t) (q₂ t) (s₂ t) (.inr (.inr (.inl i)))) volume t₀ t₁)
    (heq₁ : ∀ i : ValueIndex (C := C) (T := T) (n := n),
      s₁ t₁ (.inr (.inr (.inl i))) - s₁ t₀ (.inr (.inr (.inl i))) =
        (∫ t in t₀..t₁, assembledDrift d (u₁ t) (q₁ t) (s₁ t) (.inr (.inr (.inl i)))) +
          (ξ₁ t₁ (.inr (.inr (.inl i))) - ξ₁ t₀ (.inr (.inr (.inl i)))))
    (heq₂ : ∀ i : ValueIndex (C := C) (T := T) (n := n),
      s₂ t₁ (.inr (.inr (.inl i))) - s₂ t₀ (.inr (.inr (.inl i))) =
        (∫ t in t₀..t₁, assembledDrift d (u₂ t) (q₂ t) (s₂ t) (.inr (.inr (.inl i)))) +
          (ξ₂ t₁ (.inr (.inr (.inl i))) - ξ₂ t₀ (.inr (.inr (.inl i))))) :
    fixedRead ell (values s₂) t₁ - fixedRead ell (values s₁) t₁ =
      fixedRead ell (values s₂) t₀ - fixedRead ell (values s₁) t₀ +
      (∫ t in t₀..t₁,
        readDrift ell (valueDrift d u₂ s₂) t - readDrift ell (valueDrift d u₁ s₁) t) +
      (fixedRead ell (values ξ₂) t₁ - fixedRead ell (values ξ₂) t₀) -
      (fixedRead ell (values ξ₁) t₁ - fixedRead ell (values ξ₁) t₀) :=
  two_history_identity ell (values s₁) (valueDrift d u₁ s₁) (values ξ₁)
    (values s₂) (valueDrift d u₂ s₂) (values ξ₂) t₀ t₁ hi₁ hi₂ heq₁ heq₂

end
end MindFormal.ReceiptTiming
