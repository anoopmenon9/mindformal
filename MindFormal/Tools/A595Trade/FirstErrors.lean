import MindFormal.Tools.A595Trade.Stages
set_option linter.style.header false

/-! Conditional errors are integrated only on the still-certified incoming
entering. The first erroneous decision is charged once. A whole-run enclosure
failure is a separate single event. -/

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem conditional_error_upper (past : MeasurableSpace Ω) (hsub : past ≤ mΩ)
    {entering error : Set Ω} (hp : MeasurableSet[past] entering)
    (he : MeasurableSet[mΩ] error) {ε : ℝ} (hε : 0 ≤ ε)
    (hl : ∀ᵐ ω ∂μ, ω ∈ entering →
      μ[error.indicator (1 : Ω → ℝ) | past] ω ≤ ε) :
    μ.real (entering ∩ error) ≤ ε := by
  have hi : Integrable (error.indicator (1 : Ω → ℝ)) μ := (integrable_const _).indicator he
  have hb : (∫ ω in entering, μ[error.indicator (1 : Ω → ℝ) | past] ω ∂μ) ≤
      ∫ _ in entering, ε ∂μ := by
    apply integral_mono_ae integrable_condExp.integrableOn (integrable_const _)
    exact (ae_restrict_iff' (hsub _ hp)).mpr hl
  rw [setIntegral_condExp hsub hi hp, setIntegral_indicator he] at hb
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one] at hb
  exact hb.trans (by nlinarith [measureReal_le_one (μ := μ) (s := entering)])

theorem first_error_bound {D : ℕ} (error entering : Fin D → Set Ω)
    (past : Fin D → MeasurableSpace Ω) (hsub : ∀ j, past j ≤ mΩ)
    (hp : ∀ j, MeasurableSet[past j] (entering j)) (he : ∀ j, MeasurableSet (error j))
    (ε : Fin D → ℝ) (hε : ∀ j, 0 ≤ ε j)
    (hl : ∀ j, ∀ᵐ ω ∂μ, ω ∈ entering j →
      μ[(error j).indicator (1 : Ω → ℝ) | past j] ω ≤ ε j)
    (survival : Set Ω) {εsurv : ℝ} (hsurv : μ.real survival ≤ εsurv)
    (hentering : ∀ ω, ω ∉ survival → ∀ j, (∀ k, k < j → ω ∉ error k) → ω ∈ entering j) :
    μ.real (survival ∪ ⋃ j, error j) ≤ εsurv + ∑ j, ε j := by
  have hsub' : survival ∪ ⋃ j, error j ⊆ survival ∪ ⋃ j, entering j ∩ error j := by
    intro ω hω
    rcases hω with hω | hω
    · exact Or.inl hω
    · by_cases hf : ω ∈ survival
      · exact Or.inl hf
      · right
        have hex : ∃ n : ℕ, ∃ hn : n < D, ω ∈ error ⟨n,hn⟩ := by
          obtain ⟨j,hj⟩ := mem_iUnion.mp hω
          exact ⟨j.val,j.isLt,hj⟩
        obtain ⟨hn, herr⟩ := Nat.find_spec hex
        let j : Fin D := ⟨Nat.find hex, hn⟩
        apply mem_iUnion.mpr ⟨j, ?_⟩
        refine ⟨hentering ω hf j ?_, herr⟩
        intro k hk he'
        exact Nat.find_min hex hk ⟨k.isLt,he'⟩
  calc
    _ ≤ μ.real (survival ∪ ⋃ j, entering j ∩ error j) := measureReal_mono hsub'
    _ ≤ μ.real survival + μ.real (⋃ j, entering j ∩ error j) := measureReal_union_le _ _
    _ ≤ εsurv + ∑ j, μ.real (entering j ∩ error j) := add_le_add hsurv
      (measureReal_iUnion_fintype_le _)
    _ ≤ _ := add_le_add_right (Finset.sum_le_sum (fun j _ ↦
      conditional_error_upper (mΩ := mΩ) (past j) (hsub j) (hp j) (he j) (hε j) (hl j))) _

end
end MindFormal.A595Trade
