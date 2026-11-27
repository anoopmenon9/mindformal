import MindFormal.Run.A630GameLearning.Credit

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A630GameLearning
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def nativeSigned (a : A) (ell : V a → Fin (n a) → ℝ)
    (i j : Fin (N a)) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ v, ∑ b, ell v b * (mindValue (E.observed.path a t.toNNReal ω) i b v -
    mindValue (E.observed.path a t.toNNReal ω) j b v)

def nativeCreditResponse (a : A) (ell : V a → Fin (n a) → ℝ)
    (t : ℝ) (ω : Ω) : ℝ :=
  ∑ v, ∑ b, ell v b * (E.observed.member a).drift.η b *
    (E.observed.member a).drift.response
      (assembledResidual (E.observed.member a).drift
        (E.observed.input t.toNNReal ω a) (E.observed.path a t.toNNReal ω) v) b

def nativeCreditInnovation (a : A) (ell : V a → Fin (n a) → ℝ)
    (i j : Fin (N a)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ v, ∑ b, ell v b *
    (CountableScopeRepair.CompleteProjection.coordinateInnovation E a
      (.inr (.inr (.inl (i,b,v)))) t ω -
     CountableScopeRepair.CompleteProjection.coordinateInnovation E a
      (.inr (.inr (.inl (j,b,v)))) t ω)

def nativeCreditWriter (a : A) (ell : V a → Fin (n a) → ℝ)
    (i j : Fin (N a)) (t : ℝ) (ω : Ω) : ℝ :=
  ((E.observed.member a).drift.presence (mindTrace (E.observed.path a t.toNNReal ω) i) -
    (E.observed.member a).drift.presence (mindTrace (E.observed.path a t.toNNReal ω) j)) *
      nativeCreditResponse E a ell t ω

theorem native_credit_integrable (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (ell : V a → Fin (n a) → ℝ) (i j : Fin (N a)) :
    ∀ᵐ ω ∂μ, ∀ H : ℝ, 0 ≤ H →
      IntervalIntegrable (fun t ↦ nativeCreditWriter E a ell i j t ω) volume 0 H := by
  filter_upwards [A678NativeEncounter.sharp_path E a floor] with ω h
  obtain ⟨P, hd, hs, hu, _, _⟩ := h
  intro H hH
  have h := credit_writer_integrable P ell i j hH
  simpa only [creditResponse, hd, hs, hu,
    nativeCreditWriter, nativeCreditResponse] using h

/-- G2 on the original complete process. All finite horizons hold on one
full-measure set. The noise remainder is the original III innovation. -/
theorem native_credit_identity (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (ell : V a → Fin (n a) → ℝ) (i j : Fin (N a)) :
    ∀ᵐ ω ∂μ, ∀ H : ℝ, 0 ≤ H →
      nativeSigned E a ell i j H ω - nativeSigned E a ell i j 0 ω =
        (∫ t in (0 : ℝ)..H, nativeCreditWriter E a ell i j t ω) +
          nativeCreditInnovation E a ell i j H.toNNReal ω := by
  filter_upwards [A678NativeEncounter.sharp_path E a floor] with ω h
  obtain ⟨P, hd, hs, hu, _, hw⟩ := h
  intro H hH
  have h := credit_identity P ell i j hH
  simpa only [signedValue, creditResponse, creditInnovation, hd, hs, hu, hw,
    nativeSigned, nativeCreditWriter, nativeCreditResponse, nativeCreditInnovation] using h

/-- Evaluation at an arbitrary finite sample-dependent horizon needs no
optional-stopping or unjustified innovation-centering hypothesis. -/
theorem native_credit_finite_stop (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (ell : V a → Fin (n a) → ℝ) (i j : Fin (N a))
    (τ : Ω → ℝ≥0) :
    ∀ᵐ ω ∂μ,
      nativeSigned E a ell i j (τ ω) ω - nativeSigned E a ell i j 0 ω =
        (∫ t in (0 : ℝ)..(τ ω : ℝ), nativeCreditWriter E a ell i j t ω) +
          nativeCreditInnovation E a ell i j (τ ω) ω := by
  filter_upwards [native_credit_identity E floor a ell i j] with ω h
  simpa only [Real.toNNReal_coe] using h (τ ω) (τ ω).coe_nonneg

end
end MindFormal.A630GameLearning
