import MindFormal.Run.RangedIntegral
import MindFormal.Tools.ConstantIntegral
import MindFormal.Tools.BrownianTubeSupport
set_option linter.style.header false

/-! Native path support in the explicitly constant-loading corner. Declared floors and
caps remain those of the instance. These are events of the actual global innovation. -/
namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open ItoFiltration
namespace StateMindData
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (M : StateMindData Ω N n T Λ J)

/-- A constant native amplitude gives the constant predictable row in the constructed
global integral; the equality is derived from surviving levels. -/
theorem globalRow_constant {G Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖))
    (c : CoordinateIndex (Fin N) n T Λ) {C : ℝ}
    (hC : ∀ a, ∑ j, (M.amp a c j) ^ 2 ≤ C ^ 2)
    (σ : J → ℝ) (hσ : ∀ a j, M.amp a c j = σ j) (j : J) :
    M.globalRow hG hKa c hC j = constRow M.horizon (σ j) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := M.filtration.predictable
  have hn : M.globalRow hG hKa c hC j =ᵐ[predMeasure M.filtration M.μ M.horizon]
      fun _ ↦ σ j := by
    apply ae_predMeasure_of_ae_horizon M.horizon
      ((Lp.stronglyMeasurable _).measurableSet_eq_fun stronglyMeasurable_const)
    filter_upwards [M.globalRow_native hG hKa c hC j, M.level_exit_eventually hG hKa]
      with ω h ⟨k, hk⟩
    exact (h k hk).mono fun s hs ↦ hs.trans (hσ _ j)
  exact Lp.ext (hn.trans (coeFn_constRow M.horizon (σ j)).symm)

/-- **Constant-loading corner:** the actual untruncated innovation equals the linear
combination of its own Brownian sources, at every time up to the horizon. -/
theorem globalInnovation_constant {G Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖))
    (c : CoordinateIndex (Fin N) n T Λ) {C : ℝ}
    (hC : ∀ a, ∑ j, (M.amp a c j) ^ 2 ≤ C ^ 2)
    (σ : J → ℝ) (hσ : ∀ a j, M.amp a c j = σ j) :
    ∀ᵐ ω ∂M.μ, ∀ t ≤ M.horizon,
      M.globalInnovation t ω c = ∑ j, σ j * M.sources j t ω := by
  have hr : M.globalRow hG hKa c hC = fun j ↦ constRow M.horizon (σ j) :=
    funext (M.globalRow_constant hG hKa c hC σ hσ)
  have hi := M.globalInnovation_eq_integral hG hKa c hC
  rw [hr] at hi
  filter_upwards [hi, itoVecCont_constRow M.brownian M.horizon σ,
    ae_all_iff.mpr fun j ↦ (M.brownian.brownian j).eval_zero_ae_eq_zero]
      with ω h1 h2 h0 t ht
  rw [h1 t, h2 t, min_eq_left ht]
  simp only [h0, sub_zero]

/-- **Constant-loading corner, native translated tube:** every continuous control of
the original sources gives positive probability of the corresponding uniform tube for
the actual global innovation. Zero rows and shared sources are allowed. This is positivity,
not a numerical price or a support assertion for multiplicative noise. -/
theorem globalInnovation_translatedTube {G Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖))
    (c : CoordinateIndex (Fin N) n T Λ) {C : ℝ}
    (hC : ∀ a, ∑ j, (M.amp a c j) ^ 2 ≤ C ^ 2)
    (σ : J → ℝ) (hσ : ∀ a j, M.amp a c j = σ j)
    (y : J → ℝ≥0 → ℝ) (hy : ∀ j, Continuous (y j)) (hy0 : ∀ j, y j 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    0 < M.μ {ω | ∀ t ≤ M.horizon,
      |M.globalInnovation t ω c - ∑ j, σ j * y j t| < ε} := by
  let L : ℝ := ∑ j, |σ j|
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let δ : ℝ := ε / (1 + L)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hprice : L * δ < ε := by
    dsimp [δ]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 1 + L)]
    nlinarith
  have hp := BrownianTube.joint_brownian_translatedTube M.brownian.brownian
    M.brownian.joint_independent y hy hy0 M.horizon (fun _ ↦ δ) (fun _ ↦ hδ)
  apply hp.trans_le (measure_mono_ae ?_)
  filter_upwards [M.globalInnovation_constant hG hKa c hC σ hσ] with ω he hx t ht
  rw [he t ht, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, |σ j * M.sources j t ω - σ j * y j t| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |σ j| * |M.sources j t ω - y j t| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_sub, abs_mul]
    _ ≤ ∑ j, |σ j| * δ := Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hx j t ht).le (abs_nonneg _)
    _ = L * δ := (Finset.sum_mul ..).symm
    _ < ε := hprice

end StateMindData
end
end MindFormal
