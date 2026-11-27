import MindFormal.Run.A617Market.Marks
import MindFormal.Tools.A617Market.Information

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A617Market
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld A595Trade ItoFiltration
open scoped NNReal BigOperators ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N K : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {T : Type*} [MeasurableSpace T]

/-- A literal finite price input selects an actual complete continuation.
The same probability ground prepares the recipient independently of the
price class. The response reads its actual full future native record. -/
def recipientChannel (r : Fin K → ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (read : Histories M → T) : Kernel (Fin K) T where
  toFun p := μ.map (fun ω ↦ read (nativeHistories (r p) H ω))
  measurable' := measurable_of_countable _

theorem recipientChannel_markov
    (r : Fin K → ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (read : Histories M → T) (_hr : Measurable read) :
    IsMarkovKernel (recipientChannel r H read) where
  isProbabilityMeasure p := by
    change IsProbabilityMeasure (μ.map (fun ω ↦ read (nativeHistories (r p) H ω)))
    infer_instance

theorem recipient_mixture
    (r : Fin K → ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (read : Histories M → T) (hr : Measurable read)
    (P : Measure (Fin K)) [IsProbabilityMeasure P] {C : Set T} (hC : MeasurableSet C) :
    (recipientChannel r H read ∘ₘ P).real C=
      ∑ p, P.real {p}*μ.real {ω | read (nativeHistories (r p) H ω) ∈ C} := by
  have := recipientChannel_markov r H read hr
  rw [channel_event P (recipientChannel r H read) hC,integral_fintype (Integrable.of_finite)]
  apply Finset.sum_congr rfl
  intro p _
  rw [smul_eq_mul]
  congr 1
  exact map_measureReal_apply (hr.comp (nativeHistories_measurable (r p) H)) hC

theorem two_price_mixture_difference
    (r : Fin 2 → ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (read : Histories M → T) (hr : Measurable read)
    (P Q : Measure (Fin 2)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {C : Set T} (hC : MeasurableSet C) :
    (recipientChannel r H read ∘ₘ Q).real C-(recipientChannel r H read ∘ₘ P).real C=
      (Q.real {1}-P.real {1})*
        (μ.real {ω | read (nativeHistories (r 1) H ω) ∈ C}-
          μ.real {ω | read (nativeHistories (r 0) H ω) ∈ C}) := by
  rw [recipient_mixture r H read hr Q hC,recipient_mixture r H read hr P hC]
  have hp : P.real {0}+P.real {1}=1 := by
    have h := measureReal_union (μ := P)
      (by simp : Disjoint ({0}:Set (Fin 2)) {1}) (measurableSet_singleton 1)
    rw [show ({0}:Set (Fin 2)) ∪ {1}=univ by ext i; fin_cases i <;> simp] at h
    simpa using h.symm
  have hq : Q.real {0}+Q.real {1}=1 := by
    have h := measureReal_union (μ := Q)
      (by simp : Disjoint ({0}:Set (Fin 2)) {1}) (measurableSet_singleton 1)
    rw [show ({0}:Set (Fin 2)) ∪ {1}=univ by ext i; fin_cases i <;> simp] at h
    simpa using h.symm
  simp only [Fin.sum_univ_two]
  linear_combination -hp*μ.real {ω | read (nativeHistories (r 0) H ω) ∈ C}-
    -hq*μ.real {ω | read (nativeHistories (r 0) H ω) ∈ C}

end
end MindFormal.A617Market
