import MindFormal.Tools.A699Shared.ReflectedKilledMoments
import MindFormal.Tools.A699Shared.MixedCosineSeries
import MindFormal.Tools.BrownianAbsorption.AbelKernel
import Mathlib.Analysis.Normed.Group.Tannery
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology BrownianAbsorption
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

theorem odd_cosine_boundary {l : ℝ} (hl : 0 < l) (j : ℕ) :
    cosineTest (((2 * j + 1 : ℕ) : ℝ) * Real.pi / (2 * l)) l = 0 := by
  unfold cosineTest
  have he : ((2 * j + 1 : ℕ) : ℝ) * Real.pi / (2 * l) * l =
      Real.pi / 2 + (j : ℝ) * Real.pi := by
    push_cast
    field_simp
    ring
  rw [he, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_nat_mul_pi]
  ring

/-- Abel-regularized cosine expansion integrated against the actual
reflected path killed at its first level hit. Every moment is derived
by stopped original-row Itô in `reflected_killed_cosine`. -/
theorem reflected_integral_abelKernel (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (H : ℝ≥0)
    {z l ρ : ℝ} (hz : 0 ≤ z) (hzl : z ≤ l) (hl : 0 < l)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (∫ ω in tube (fun t ω ↦ reflectedBrownianPath z (fun s ↦ B () s ω) (hc ω) t) H l,
      abelKernel ρ (Real.pi / (2 * l) *
        reflectedBrownianPath z (fun s ↦ B () s ω) (hc ω) H) ∂μ) =
      ∑' m : ℕ, ρ ^ (2 * m + 1) *
        mixedCosineTerm (ell (H : ℝ) l) (Real.pi / (2 * l) * z) m := by
  let R : ℝ≥0 → Ω → ℝ := fun t ω ↦ reflectedBrownianPath z (fun s ↦ B () s ω) (hc ω) t
  let A := tube R H l
  have hRa := reflectedBrownianPath_adapted ℱ z (B ()) hc (hB.adapted ())
  have hm : Measurable (R H) := ((hRa H).mono (ℱ.le H)).measurable
  let F : ℕ → Ω → ℝ := fun m ω ↦ (-1 : ℝ) ^ m * ρ ^ (2 * m + 1) /
    (2 * m + 1 : ℕ) * Real.cos ((2 * m + 1 : ℕ) * (Real.pi / (2 * l) * R H ω))
  have hs := hasSum_integral_of_dominated_convergence (μ := μ.restrict A)
    (F := F) (f := fun ω ↦ abelKernel ρ (Real.pi / (2 * l) * R H ω))
    (fun m _ ↦ ρ ^ m)
    (fun m ↦ (by fun_prop : Measurable (F m)).aestronglyMeasurable)
    (fun m ↦ Eventually.of_forall fun ω ↦ norm_abelTerm_le hρ₀ hρ₁ m _)
    (Eventually.of_forall fun _ ↦ summable_geometric_of_lt_one hρ₀ hρ₁)
    (integrable_const _) (Eventually.of_forall fun ω ↦ hasSum_abelKernel hρ₀ hρ₁ _)
  rw [← hs.tsum_eq]
  apply tsum_congr
  intro m
  dsimp only [F]
  rw [integral_const_mul]
  have hefun : (fun ω ↦ Real.cos ((2 * m + 1 : ℕ) * (Real.pi / (2 * l) * R H ω))) =
      fun ω ↦ cosineTest (((2 * m + 1 : ℕ) : ℝ) * Real.pi / (2 * l)) (R H ω) := by
    funext ω
    unfold cosineTest
    congr 1
    ring
  rw [hefun, reflected_killed_cosine hB hc H hz hzl _ (odd_cosine_boundary hl m)]
  have he : -( (((2 * m + 1 : ℕ) : ℝ) * Real.pi / (2 * l)) ^ 2 / 2) * (H : ℝ) =
      -((2 * (m : ℝ) + 1) ^ 2) * ell (H : ℝ) l := by
    unfold ell
    push_cast
    field_simp
    ring
  rw [he]
  unfold mixedCosineTerm magnitude cosineTest
  push_cast
  have hangle : (2 * (m : ℝ) + 1) * Real.pi / (2 * l) * z =
      (2 * (m : ℝ) + 1) * (Real.pi / (2 * l) * z) := by ring
  rw [hangle]
  ring

/-- RC7.6's full reflecting/absorbing survival formula on a constructed
path. Takes the original Brownian source, its continuous realization,
positive horizon and length, and any entering position in [0,l]. Provides
the actual strict survival mass as the absolutely convergent cosine series.
Floor reflection, first-hit contact and boundary exclusion are proved.
No endpoint distribution or desired passage formula is supplied. -/
theorem reflected_survival_series (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) {H : ℝ≥0} (hH : 0 < H)
    {z l : ℝ} (hz : 0 ≤ z) (hzl : z ≤ l) (hl : 0 < l) :
    μ.real (tube (fun t ω ↦ reflectedBrownianPath z (fun s ↦ B () s ω) (hc ω) t) H l) =
      mixedCosineSeries (ell (H : ℝ) l) (Real.pi / (2 * l) * z) := by
  let R : ℝ≥0 → Ω → ℝ := fun t ω ↦ reflectedBrownianPath z (fun s ↦ B () s ω) (hc ω) t
  let A := tube R H l
  have hRa := reflectedBrownianPath_adapted ℱ z (B ()) hc (hB.adapted ())
  have hm (t : ℝ≥0) : Measurable (R t) := ((hRa t).mono (ℱ.le t)).measurable
  have hA : MeasurableSet A := measurableSet_tube hm
    (fun ω ↦ reflectedBrownianPath_continuous hz _ (hc ω)) H l
  let ρ : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 1)
  have hρ₀ (n : ℕ) : 0 ≤ ρ n := by
    dsimp [ρ]
    rw [sub_nonneg]
    exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hρ₁ (n : ℕ) : ρ n < 1 := sub_lt_self _ (by positivity)
  have hρ : Tendsto ρ atTop (𝓝 1) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hcos : ∀ᵐ ω ∂μ.restrict A, 0 < Real.cos (Real.pi / (2 * l) * R H ω) := by
    filter_upwards [ae_restrict_mem hA] with ω hω
    have hx : |R H ω| < l := hω H le_rfl
    have hk : 0 < Real.pi / (2 * l) := by positivity
    have ht : |Real.pi / (2 * l) * R H ω| < Real.pi / 2 := by
      calc
        _ = Real.pi / (2 * l) * |R H ω| := by rw [abs_mul, abs_of_pos hk]
        _ < Real.pi / (2 * l) * l := mul_lt_mul_of_pos_left hx hk
        _ = _ := by field_simp
    exact Real.cos_pos_of_mem_Ioo (abs_lt.mp ht)
  have hi := tendsto_integral_of_dominated_convergence (μ := μ.restrict A)
    (F := fun n ω ↦ abelKernel (ρ n) (Real.pi / (2 * l) * R H ω))
    (f := fun _ ↦ Real.pi / 4) (fun _ ↦ Real.pi / 2)
    (fun n ↦ ((measurable_abelKernel (hρ₀ n) (hρ₁ n)).comp
      ((hm H).const_mul _)).aestronglyMeasurable)
    (integrable_const _)
    (fun n ↦ Eventually.of_forall fun ω ↦ norm_abelKernel_le _ _)
    (hcos.mono fun ω hω ↦ (tendsto_abelKernel hω).comp hρ)
  have ha : 0 < ell (H : ℝ) l := ell_pos (by exact_mod_cast hH) hl
  let θ := Real.pi / (2 * l) * z
  have hs := tendsto_tsum_of_dominated_convergence
    (f := fun n m ↦ (ρ n) ^ (2 * m + 1) * mixedCosineTerm (ell (H : ℝ) l) θ m)
    (g := mixedCosineTerm (ell (H : ℝ) l) θ)
    (summable_magnitude ha)
    (fun m ↦ by simpa only [one_pow, one_mul] using
      (hρ.pow (2 * m + 1)).mul_const (mixedCosineTerm (ell (H : ℝ) l) θ m))
    (Eventually.of_forall fun n m ↦ by
      rw [norm_mul, Real.norm_eq_abs, abs_pow, abs_of_nonneg (hρ₀ n)]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (hρ₀ n) (hρ₁ n).le)
        (norm_nonneg _)).trans (by
          simpa only [one_mul] using mixedCosineTerm_norm_le (ell (H : ℝ) l) θ m))
  have he : μ.real A * (Real.pi / 4) = ∑' m, mixedCosineTerm (ell (H : ℝ) l) θ m := by
    apply tendsto_nhds_unique _ hs
    simpa only [A, R, reflected_integral_abelKernel hB hc H hz hzl hl (hρ₀ _) (hρ₁ _),
      integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, θ] using hi
  unfold mixedCosineSeries
  rw [← he]
  dsimp [A, R]
  field_simp

end
end MindFormal.A699Shared
