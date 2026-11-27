import MindFormal.Chapters.Ch13.Utility
import MindFormal.Tools.FiniteDecisionTests
set_option linter.style.header false

/-! RP1.11's structural and cardinal tests. The full routing residual,
subjective table test, and finite-dose local calibration remain the cited
chapter 13 results; these identities neither delete other valued contents
nor identify a native vector value with an arbitrary scalar utility. -/
namespace MindFormal.RevealedChoice
noncomputable section
open scoped BigOperators
variable {R S : Type*} [Fintype S]

/-- Positive row totals make the vanishing-minor test exactly equality
of all normalized state-weight rows, including zero entries. -/
theorem minors_iff_normalized (A : R → S → ℝ) (ht : ∀ r, 0 < ∑ s, A r s) :
    (∀ r q s t, A r s * A q t = A r t * A q s) ↔
      ∀ r q s, A r s / (∑ t, A r t) = A q s / (∑ t, A q t) := by
  constructor
  · intro h r q s
    apply (div_eq_div_iff (ht r).ne' (ht q).ne').mpr
    have he := congrArg (fun f : S → ℝ ↦ ∑ t, f t) (funext (h r q s))
    simpa only [← Finset.mul_sum, ← Finset.sum_mul, mul_comm (∑ t, A r t) (A q s)] using he
  · intro h r q s t
    have he (k : S) : A r k = (∑ t, A r t) * (A q k / (∑ t, A q t)) := by
      rw [← h r q k, mul_div_cancel₀ _ (ht r).ne']
    rw [he s, he t]
    ring

/-- A selected existing row supplies the common normalized probability
vector. With nonnegative weights and positive totals it has mass one, and
every row factors into its own total times this vector. -/
theorem weight_factorization (A : R → S → ℝ) (hA : ∀ r s, 0 ≤ A r s)
    (ht : ∀ r, 0 < ∑ s, A r s)
    (hm : ∀ r q s t, A r s * A q t = A r t * A q s) (r₀ : R) :
    FiniteDecision.Probability (fun s ↦ A r₀ s / (∑ t, A r₀ t)) ∧
      ∀ r s, A r s = (∑ t, A r t) * (A r₀ s / (∑ t, A r₀ t)) := by
  refine ⟨⟨fun s ↦ div_nonneg (hA r₀ s) (ht r₀).le, ?_⟩, ?_⟩
  · rw [← Finset.sum_div, div_self (ht r₀).ne']
  · intro r s
    rw [← (minors_iff_normalized A ht).mp hm r r₀ s, mul_div_cancel₀ _ (ht r).ne']

/-- Equal row totals turn that factorization into one common positive
mass and one common probability vector, exactly the structural RP1.11 hold. -/
theorem equal_total_factorization (A : R → S → ℝ) (hA : ∀ r s, 0 ≤ A r s)
    (ht : ∀ r, 0 < ∑ s, A r s)
    (hm : ∀ r q s t, A r s * A q t = A r t * A q s)
    (r₀ : R) (he : ∀ r, (∑ s, A r s) = ∑ s, A r₀ s) :
    ∃ mass : ℝ, ∃ π : S → ℝ, 0 < mass ∧ FiniteDecision.Probability π ∧
      ∀ r s, A r s = mass * π s := by
  obtain ⟨hp, hf⟩ := weight_factorization A hA ht hm r₀
  exact ⟨∑ s, A r₀ s, _, ht r₀, hp, fun r s ↦ by rw [hf r s, he r]⟩

/-- SV3's cardinal test is equivalent, in both directions, to an expected
utility forecast with positive common scale and common offset. The forward
construction is exactly π = d / Σd, not an independently fitted probability. -/
theorem cardinal_iff (Z : R → S → ℝ) (F : R → ℝ) :
    (∃ d : S → ℝ, ∃ γ : ℝ, (∀ s, 0 ≤ d s) ∧ 0 < ∑ s, d s ∧
      ∀ r, F r = (∑ s, Z r s * d s) + γ) ↔
    (∃ π : S → ℝ, ∃ mass γ : ℝ, FiniteDecision.Probability π ∧ 0 < mass ∧
      ∀ r, F r = mass * (∑ s, π s * Z r s) + γ) := by
  constructor
  · rintro ⟨d, γ, hd, ht, hF⟩
    refine ⟨fun s ↦ d s / (∑ t, d t), ∑ s, d s, γ,
      ⟨fun s ↦ div_nonneg (hd s) ht.le, ?_⟩, ht, ?_⟩
    · rw [← Finset.sum_div, div_self ht.ne']
    · intro r
      rw [hF r, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      field_simp [ht.ne']
  · rintro ⟨π, mass, γ, hπ, hm, hF⟩
    refine ⟨fun s ↦ mass * π s, γ, fun s ↦ mul_nonneg hm.le (hπ.1 s), ?_, ?_⟩
    · simpa only [← Finset.mul_sum, hπ.2, mul_one] using hm
    · intro r
      rw [hF r, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      ring
end
end MindFormal.RevealedChoice
