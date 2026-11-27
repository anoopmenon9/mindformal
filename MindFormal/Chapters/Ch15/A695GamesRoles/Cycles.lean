import MindTag
import MindFormal.Run.A695GamesRoles.Cycles

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A678NativeRoles A595Trade
open CountableScopeRepair.CompleteProjection
open scoped NNReal BigOperators

variable {Ω A J X Bundle : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] [Finite J] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (p : Protocol (Ω := Ω) (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (X := X))
  (a : A) (ell : Bundle → Fin (N a) × Fin (n a) × V a → ℝ)
  (holdings : OfferRecord A N n V Λ Unit → ℕ → Bundle)
  (cuts : OfferRecord A N n V Λ Unit → ℕ → ℝ≥0) (H : ℝ≥0) (m : ℕ)


omit [Finite J] in
/-- L697 complete-cycle balance under the actual invariant encounter law; innovation centering requires the stated true stopped martingale. -/
@[clause "18.22" 4]
theorem result_18_22_4_L697
    (bounded : ∀ ω, ∀ j ≤ m, cuts (actualRecord E p ω) j ≤ H)
    (f : X → ℝ) (hf : Measurable f) (hint : Integrable f (μ.map p.enter))
    (invariant : p.transition E ∘ₘ μ.map p.enter = μ.map p.enter)
    (calibration : ∀ᵐ ω ∂μ,
      f (p.enter ω) = read E a
        (valueCoefficients (ell (holdings (actualRecord E p ω) 0)))
          (cuts (actualRecord E p ω) 0) ω ∧
      f (p.retain (p.enter ω, actualRecord E p ω)) = read E a
        (valueCoefficients (ell (holdings (actualRecord E p ω) m)))
          (cuts (actualRecord E p ω) m) ω)
    (ig : Integrable (cycleGains E p a ell holdings cuts m) μ)
    (id : Integrable (cycleDrift E p a ell holdings cuts H m) μ)
    (inno : Integrable (cycleInnovation E p a ell holdings cuts m) μ) :
    (∫ ω, cycleGains E p a ell holdings cuts m ω ∂μ) +
      (∫ ω, cycleDrift E p a ell holdings cuts H m ω ∂μ) +
      (∫ ω, cycleInnovation E p a ell holdings cuts m ω ∂μ) = 0 ∧
    (∀ (M : ℝ≥0 → Ω → ℝ), Martingale M ℱ μ →
      (cycleInnovation E p a ell holdings cuts m =ᵐ[μ] fun ω ↦ M 1 ω - M 0 ω) →
      (∫ ω, cycleDrift E p a ell holdings cuts H m ω ∂μ) =
        -(∫ ω, cycleGains E p a ell holdings cuts m ω ∂μ)) := by
  have hmap : μ.map (fun ω ↦ p.retain (p.enter ω, actualRecord E p ω)) = μ.map p.enter :=
    (unscored_transition_actual E p).symm.trans invariant
  have hret : Measurable (fun ω ↦ p.retain (p.enter ω, actualRecord E p ω)) :=
    p.retain_measurable.comp (p.enter_measurable.prodMk (actualRecord_measurable E p))
  have hi0 : Integrable (fun ω ↦ f (p.enter ω)) μ :=
    (integrable_map_measure hf.aestronglyMeasurable p.enter_measurable.aemeasurable).mp hint
  have hi1 : Integrable (fun ω ↦ f (p.retain (p.enter ω, actualRecord E p ω))) μ := by
    apply (integrable_map_measure hf.aestronglyMeasurable hret.aemeasurable).mp
    rwa [hmap]
  have hmean : (∫ ω, f (p.retain (p.enter ω, actualRecord E p ω)) - f (p.enter ω) ∂μ) = 0 := by
    rw [integral_sub hi1 hi0, ← integral_map hret.aemeasurable hf.aestronglyMeasurable,
      ← integral_map p.enter_measurable.aemeasurable hf.aestronglyMeasurable, hmap, sub_self]
  have hidentity : (fun ω ↦ f (p.retain (p.enter ω, actualRecord E p ω)) - f (p.enter ω)) =ᵐ[μ]
      fun ω ↦ cycleGains E p a ell holdings cuts m ω + cycleDrift E p a ell holdings cuts H m ω +
        cycleInnovation E p a ell holdings cuts m ω := by
    filter_upwards [calibration] with ω he
    rw [he.1, he.2]
    exact native_cycle_accounting E p a ell holdings cuts H m ω (bounded ω)
  rw [integral_congr_ae hidentity] at hmean
  have hsum := integral_add (ig.add id) inno
  have hsum2 := integral_add ig id
  dsimp only [Pi.add_apply] at hsum hsum2
  rw [hsum, hsum2] at hmean
  refine ⟨hmean, ?_⟩
  intro M hM he
  have hmart : (∫ ω, M 1 ω - M 0 ω ∂μ) = 0 := by
    have hm := hM.setIntegral_eq (i := 0) (j := 1) (by norm_num) MeasurableSet.univ
    simp only [setIntegral_univ] at hm
    rw [integral_sub (hM.integrable 1) (hM.integrable 0), ← hm, sub_self]
  have hn : (∫ ω, cycleInnovation E p a ell holdings cuts m ω ∂μ) = 0 :=
    (integral_congr_ae he).trans hmart
  linarith


end
end MindFormal.A695GamesRoles
