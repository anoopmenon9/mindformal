import MindTag
import MindFormal.Run.CompanionPrivatePrices.FiniteConclusions
import MindFormal.Example.CompanionPrivatePrices.ChannelControls

set_option linter.style.header false
set_option synthInstance.maxSize 256

namespace MindFormal.CompanionPrivatePrices
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld A617Market MarketComparisonMath
open scoped NNReal BigOperators

/-- 18.17.7, L873. Full finite native transfer: the same complete I--V
run, original finite Brownian sources, zero-only activity reflection, uncapped
signed W/v, D4, both clocks, causal signal/dividend packets and feasible PM1/IM1
book are retained. The conclusions include the positive native acceptance
denominator, conditional TV, price mean/variance, separation and high-frequency
ordering, pooled-law identification and IM4.6 with both signed fit transfers.
The original-row construction pays one common union bill, including all other
failures, and obtains the event and native acceptance from the printed energy
and complete guard/score/release/queue margins. The named affine reference
has allowances 32d/3 and 16d and strict failure/success thresholds 1/8 and 1/4.
Thin margins alone do not decide fit; finite empirical recovery needs its own
dependent-sampling certificate and stationary transfer its own occupation
certificate. No replication significance or unique B/C failure cause follows. -/
@[clause "18.17" 7]
theorem result_18_17_7
    {Ω Θ J : Type*} [mΩ : MeasurableSpace Ω] [Fintype Θ] [Fintype J]
    {N K : ℕ} {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (D : NativeComparison (Θ := Θ) (K := K) (M := M) (n := n)
      (V := V) (Λ := Λ) (hB := hB))
    (weight pooled rival : Θ → ℝ) (nonnegative : ∀ θ, 0 ≤ weight θ)
    (lo hi : ℝ) (ordered : lo ≤ hi) (range : ∀ k, lo ≤ D.price k ∧ D.price k ≤ hi) :
    D.FiniteConclusions weight pooled rival lo hi ∧
    (∀ A : OriginalMargins (Θ := Θ) (K := K) (M := M) (n := n)
      (V := V) (Λ := Λ) (hB := hB),
      (∀ θ, ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ A.enclosure θ ∧
        μ.real goodᶜ ≤ A.failure θ ∧
        ∀ ω ∈ good, (A.protocol θ).Certificate (A.experiment θ).observed A.horizon ω
          (A.reference θ ω)) ∧
      (∀ θ, 0 < ∑ k, A.comparison.channel.mass θ k ∧
        tv (A.comparison.channel.law θ) (A.comparison.referenceLaw θ) ≤
          min 1 (2 * A.failure θ /
            ((∑ k, A.comparison.referenceMass θ k) - A.failure θ)))) ∧
    (∀ (E : NativeComparison (Θ := Fin 3) (K := K) (M := M) (n := n)
      (V := V) (Λ := Λ) (hB := hB)),
      (∀ k, 1 ≤ E.price k ∧ E.price k ≤ 5) →
      ∀ contrast : ℝ,
      (∀ θ, priceMean (E.referenceLaw θ) E.price = affineQuote contrast θ) →
      ∀ error : ℝ, (∀ θ, E.error θ ≤ error) →
      (|fitGap (fun _ ↦ 1 / 3) E.channel.law E.price pooledBenchmark (fun _ ↦ 3) -
        fitGap (fun _ ↦ 1 / 3) E.referenceLaw E.price pooledBenchmark (fun _ ↦ 3)| ≤
          32 * error / 3 ∧
       |fitGap (fun _ ↦ 1 / 3) E.channel.law E.price pooledBenchmark (fun _ ↦ 1) -
        fitGap (fun _ ↦ 1 / 3) E.referenceLaw E.price pooledBenchmark (fun _ ↦ 1)| ≤
          16 * error) ∧
      (contrast = 1 / 4 → error < 1 / 8 →
        fitGap (fun _ ↦ 1 / 3) E.channel.law E.price pooledBenchmark (fun _ ↦ 3) < 0 ∧
        fitGap (fun _ ↦ 1 / 3) E.channel.law E.price pooledBenchmark (fun _ ↦ 1) < 0) ∧
      (contrast = 1 → error < 1 / 4 →
        0 < fitGap (fun _ ↦ 1 / 3) E.channel.law E.price pooledBenchmark (fun _ ↦ 3) ∧
        0 < fitGap (fun _ ↦ 1 / 3) E.channel.law E.price pooledBenchmark (fun _ ↦ 1))) := by
  refine ⟨D.finite_conclusions weight pooled rival nonnegative lo hi ordered range, ?_, ?_⟩
  · intro A
    exact ⟨A.event, A.accepted⟩
  · intro E prices contrast means error bounded
    exact ⟨affine_native_allowances E prices error bounded,
      affine_native_transfers E prices contrast means error bounded⟩

end
end MindFormal.CompanionPrivatePrices
