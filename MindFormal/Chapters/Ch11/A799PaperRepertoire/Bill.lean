import MindFormal.Chapters.Ch11.A630PaperPrograms.NoiseFamily
import MindFormal.Run.RestartedExcursion

set_option linter.style.header false

/-! CR0.5 on the installed CR0 member at any chosen positive amplitude: the
ordinary block price, its conditional bound at every actual native act cut,
and the product prefix event of the original Brownian past. The product is
derived from the ground's own increments at the unit cuts; no independence
of operation errors is assumed. Values stay live and unbounded. -/
namespace MindFormal.A799PaperRepertoire
noncomputable section
open Set MeasureTheory ProbabilityTheory Logic.L82.Paper A595Paper
open A630PaperPrograms.NoiseChoice
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

/-- CR0.5's ordinary block price `p_o`, with `b_x = 𝔪/32`, `b_W = K𝔡/128`,
`𝔪 = 1/(256N)` and `𝔡 = 𝔪/4`, at constant amplitude `σ`. -/
def blockPrice (N : ℕ) (K σ : ℝ) : ℝ :=
  min 1 (2 * N * Real.exp (-((1 / (256 * (N : ℝ)) / 32) ^ 2 / (2 * σ ^ 2))) +
    2 * (N : ℝ) ^ 2 * Real.exp (-((K * (1 / (256 * (N : ℝ)) / 4) / 128) ^ 2 / (2 * σ ^ 2))))

theorem blockPrice_eq (N : ℕ) (K σ : ℝ) :
    blockPrice N K σ = min 1 (ordinarySumPrice N K σ) := rfl

theorem blockPrice_mem (N : ℕ) (K σ : ℝ) : blockPrice N K σ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min (by norm_num) (by positivity), min_le_left _ _⟩

/-- CR0.5 at an actual native act cut: conditional on any event known at
that stopping time, the selected activity and relation excursion of the
next unit block has chance at most `p_o`. -/
theorem block_conditional (σ : ℝ) (hσ : 0 < σ) (n : ℕ)
    (E : StateExperiment Ω (n + 4) 2 Unit Unit (PageFamily.Coord (n + 4)))
    (hmind : E.mind = (chosenParameters n σ hσ).mind)
    (k : ℕ) (D : ℝ≥0) (hD : D + 1 ≤ E.horizon)
    {A : Set Ω} (hA : MeasurableSet[(actCut_stopping E k D).measurableSpace] A) :
    E.ground.μ.real (A ∩ E.ownExcursion ordinaryCoordinate
      (ordinaryAllowance (preparedRowRadius n)) (actCut E k D) 1) / E.ground.μ.real A ≤
        blockPrice (n + 4) (preparedRowRadius n) σ := by
  have := E.ground.probability
  have h := E.ownExcursion_conditional (ordinaryConstant (chosenParameters n σ hσ) E hmind)
    ordinaryCoordinate (ordinaryAllowance (preparedRowRadius n))
    (ordinary_allowance_positive (chosenParameters n σ hσ) (prepared_radius_positive n))
    (actCut_stopping E k D) 1 (by norm_num)
    (Filter.Eventually.of_forall fun ω ↦ (add_le_add (actCut_le E k D ω) le_rfl).trans hD) hA
  simp only [NNReal.coe_one, ordinary_stopped_bill] at h
  rw [blockPrice_eq]
  refine le_min ?_ h
  rcases (measureReal_nonneg (μ := E.ground.μ) (s := A)).eq_or_lt with hz | hp
  · rw [← hz, div_zero]
    norm_num
  · exact (div_le_one hp).mpr (measureReal_mono inter_subset_left)

/-- One amplitude and the same selected original innovation rows serve
every finite length. Earlier certificates are known at the next start;
their product probability is derived from the original Brownian past. -/
theorem prefix_noise (σ : ℝ) (hσ : 0 < σ) (n : ℕ)
    (E : StateExperiment Ω (n + 4) 2 Unit Unit (PageFamily.Coord (n + 4)))
    (hmind : E.mind = (chosenParameters n σ hσ).mind)
    (count : ℕ) (hH : (count : ℝ≥0) + 1 ≤ E.horizon) :
    ∃ good : Set Ω, MeasurableSet good ∧
      (1 - blockPrice (n + 4) (preparedRowRadius n) σ) ^ count ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ k < count, ω ∉ E.ownExcursion ordinaryCoordinate
          (ordinaryAllowance (preparedRowRadius n)) (fun _ ↦ (k : ℝ≥0)) 1 := by
  let := E.ground.probability
  let K := preparedRowRadius n
  let p := blockPrice (n + 4) K σ
  let C := ordinaryConstant (chosenParameters n σ hσ) E hmind
  let τ : ℕ → Ω → ℝ≥0 := fun k _ ↦ k
  let bad := fun k ↦ E.ownExcursion ordinaryCoordinate (ordinaryAllowance K) (τ k) 1
  have hτ (k : ℕ) : IsStoppingTime E.ground.filtration
      (fun ω ↦ (τ k ω : WithTop ℝ≥0)) := isStoppingTime_const _ _
  have hhor (k : ℕ) (hk : k < count) :
      ∀ᵐ ω ∂E.ground.μ, τ k ω + 1 ≤ E.horizon :=
    Filter.Eventually.of_forall fun _ ↦ by
      have hk' : (k : ℝ≥0) + 1 ≤ (count : ℝ≥0) + 1 := by
        exact_mod_cast Nat.add_le_add_right hk.le 1
      exact hk'.trans hH
  have hm (k : ℕ) (hk : k < count) : MeasurableSet (bad k) :=
    E.ownExcursion_measurable C ordinaryCoordinate (ordinaryAllowance K) (hτ k) 1 (hhor k hk)
  have hb (k : ℕ) (hk : k < count) : E.ground.μ.real (bad k) ≤ p := by
    rw [show p = min 1 (ordinarySumPrice (n + 4) K σ) from blockPrice_eq _ _ _]
    exact le_min (by simp)
      (ordinary_stopped_probability (chosenParameters n σ hσ) E hmind
        (prepared_radius_positive n) (hτ k) (hhor k hk))
  have hp := E.ownExcursion_prefix C (fun _ ↦ ordinaryCoordinate)
    (fun _ ↦ ordinaryAllowance K) τ hτ 1 count
    (fun k _ _ ↦ by simp [τ]) hhor univ MeasurableSet.univ count le_rfl
  let goodPrefix := prefixEvent (fun k ↦ (bad k)ᶜ) count
  have hpm : MeasurableSet goodPrefix := by
    simpa only [goodPrefix, bad, univ_inter] using (hτ count).measurableSpace_le _ hp.1
  have hprod : (1 - p) ^ count ≤ E.ground.μ.real goodPrefix := by
    have hp' : E.ground.μ.real goodPrefix =
        ∏ k ∈ Finset.range count, E.ground.μ.real (bad k)ᶜ := by
      simpa only [goodPrefix, bad, univ_inter, probReal_univ, one_mul] using hp.2
    have hconst : (1 - p) ^ count = ∏ _k ∈ Finset.range count, (1 - p) := by simp
    rw [hp', hconst]
    apply Finset.prod_le_prod₀
    · intro k _
      linarith [(blockPrice_mem (n + 4) K σ).2]
    · intro k hk
      have hc := probReal_add_probReal_compl (μ := E.ground.μ)
        (hm k (Finset.mem_range.mp hk))
      linarith [hb k (Finset.mem_range.mp hk)]
  let S := E.own.data.toPhysicalNoiseData
  let good := goodPrefix ∩ S.Good
  have hgm : MeasurableSet good :=
    hpm.inter ((S.filtration.le 0) _ (physicalBrownian_good_measurable S))
  have heq : good =ᵐ[E.ground.μ] goodPrefix := by
    filter_upwards [physicalBrownian_good_ae S] with ω hω
    exact propext ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω⟩⟩
  refine ⟨good, hgm, ?_, ?_⟩
  · rw [measureReal_congr heq]
    exact hprod
  · intro ω hω
    refine ⟨hω.2, ?_⟩
    have hall (k : ℕ) : ω ∈ prefixEvent (fun j ↦ (bad j)ᶜ) k →
        ∀ j < k, ω ∉ bad j := by
      induction k with
      | zero => intro _ j hj; omega
      | succ k ih =>
        intro hk j hj
        by_cases h : j < k
        · exact ih hk.1 j h
        · have he : j = k := by omega
          subst j
          exact hk.2
    exact hall count hω.1

end
end MindFormal.A799PaperRepertoire
