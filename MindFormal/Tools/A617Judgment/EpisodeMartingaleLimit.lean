import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option linter.style.header false

/-! Passing finite compensated-clock martingales to their actual pathwise
limit under the integrable finite-window count bound. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open MeasureTheory Filter
open scoped Topology

variable {Ω T : Type*} [MeasurableSpace Ω] [Preorder T]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration T ‹MeasurableSpace Ω›}

theorem martingale_of_setIntegral_eq {M : T → Ω → ℝ}
    (hM : StronglyAdapted ℱ M) (hI : ∀ t, Integrable (M t) P)
    (hE : ∀ s t, s ≤ t → ∀ A, MeasurableSet[ℱ s] A →
      ∫ ω in A, M s ω ∂P = ∫ ω in A, M t ω ∂P) :
    Martingale M ℱ P := by
  have hp : Submartingale M ℱ P :=
    submartingale_of_setIntegral_le hM hI
      (fun s t hst A hA ↦ (hE s t hst A hA).le)
  have hn : Submartingale (-M) ℱ P := by
    apply submartingale_of_setIntegral_le hM.neg (fun t ↦ (hI t).neg)
    intro s t hst A hA
    simpa only [Pi.neg_apply,integral_neg] using neg_le_neg (hE s t hst A hA).ge
  exact martingale_iff.mpr ⟨by simpa using hn.neg,hp⟩

theorem martingale_dominated_limit (E : ℕ → T → Ω → ℝ) (M : T → Ω → ℝ)
    (hE : ∀ n, Martingale (E n) ℱ P) (hM : StronglyAdapted ℱ M)
    (D : T → Ω → ℝ) (hD : ∀ t, Integrable (D t) P)
    (hB : ∀ n t, ∀ᵐ ω ∂P, ‖E n t ω‖ ≤ D t ω)
    (hL : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n ↦ E n t ω) atTop (𝓝 (M t ω))) :
    Martingale M ℱ P := by
  have hb : ∀ t, ∀ᵐ ω ∂P, ‖M t ω‖ ≤ D t ω := by
    intro t
    filter_upwards [hL t,ae_all_iff.mpr (fun n ↦ hB n t)] with ω hω hbω
    exact le_of_tendsto hω.norm (Filter.Eventually.of_forall hbω)
  have hi : ∀ t, Integrable (M t) P := fun t ↦
    (hD t).mono' ((hM t).mono (ℱ.le t)).aestronglyMeasurable (hb t)
  apply martingale_of_setIntegral_eq hM hi
  intro s t hst A hA
  have hconv : ∀ t, Tendsto (fun n ↦ ∫ ω in A, E n t ω ∂P) atTop
      (𝓝 (∫ ω in A, M t ω ∂P)) := by
    intro t
    apply tendsto_integral_of_dominated_convergence (D t)
      (fun n ↦ ((hE n).integrable t).aestronglyMeasurable.restrict) (hD t).restrict
    · intro n
      exact ae_restrict_of_ae (hB n t)
    · exact ae_restrict_of_ae (hL t)
  apply tendsto_nhds_unique (hconv s)
  exact (hconv t).congr' (Filter.Eventually.of_forall
    (fun n ↦ ((hE n).setIntegral_eq hst hA).symm))

omit [IsProbabilityMeasure P] in
theorem square_moment_dominated_limit (E : ℕ → Ω → ℝ) (M : Ω → ℝ)
    (hE : ∀ n, AEStronglyMeasurable (E n) P)
    (D : Ω → ℝ) (hD : Integrable (fun ω ↦ (D ω) ^ 2) P)
    (hB : ∀ n, ∀ᵐ ω ∂P, ‖E n ω‖ ≤ D ω)
    (hL : ∀ᵐ ω ∂P, Tendsto (fun n ↦ E n ω) atTop (𝓝 (M ω)))
    {C : ℝ} (hC : ∀ n, ∫ ω, (E n ω) ^ 2 ∂P ≤ C) :
    ∫ ω, (M ω) ^ 2 ∂P ≤ C := by
  have hc : Tendsto (fun n ↦ ∫ ω, (E n ω) ^ 2 ∂P) atTop
      (𝓝 (∫ ω, (M ω) ^ 2 ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun ω ↦ (D ω) ^ 2)
      (fun n ↦ (hE n).pow 2) hD
    · intro n
      filter_upwards [hB n] with ω hω
      change |(E n ω) ^ 2| ≤ (D ω) ^ 2
      rw [abs_pow]
      have ha : |E n ω| ≤ D ω := hω
      exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    · filter_upwards [hL] with ω hω
      exact hω.pow 2
  exact le_of_tendsto hc (Filter.Eventually.of_forall hC)

end
end MindFormal.A617Judgment.Episodes
