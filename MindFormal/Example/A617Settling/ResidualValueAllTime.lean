import MindFormal.Example.A617Settling.ResidualValueMoments
import MindFormal.Tools.A617Settling.Remainder
import MindFormal.Tools.A617Settling.AffineMoment
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Uniform all-time moments of both unbounded native values, using
ST8's bounded inverse after the conditional block estimate. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

local instance (G : EquationGround Ω (A × UnconfinedLearning.Coord)) :
    IsProbabilityMeasure G.μ := G.probability

theorem native_value_between_blocks (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (b : Fin 2) (t : ℝ≥0) :
    ∀ᵐ ω ∂G.μ, ∀ u ≤ (4 : ℝ≥0),
      valueMagnitude ε hε G complete s a b (t + u) ω ≤
        valueMagnitude ε hε G complete s a b t ω +
          (12 * valueEta b + 2 * valueNoiseMaximum ε hε G complete s a b t ω) := by
  filter_upwards [(value_noise_maximum ε hε G complete s a b t).2.2] with ω hn u hu
  let R := native ε hε G complete s a ω
  let K := valueNoiseMaximum ε hε G complete s a b t ω
  let d := fun v ↦ valueDamping (valueEta b) (R.state (t + v))
  have hinput v : R.input v 0 ∈ Icc (0 : ℝ) 3 := by
    have hh := native_input_bounds ε hε G complete s a ω v
    exact ⟨hh.1, hh.2.trans (by norm_num)⟩
  have hb := value_block_bound ε R rfl b t t.coe_nonneg u hinput
    (K := K) (noiseMaximum_nonneg _ _ _) (by
      intro v hv
      have hh := hn v.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hv.2).trans hu)
      simpa only [Real.coe_toNNReal v hv.1] using hh)
  have hD : 0 ≤ ∫ v in (0 : ℝ)..(u : ℝ), d v := by
    apply intervalIntegral.integral_nonneg_of_forall u.coe_nonneg
    intro v
    exact (valueDamping_bounds (valueEta_pos b).le (R.realPath (t + v))).1
  have hF : 1 ≤ forwardFactor d u := Real.one_le_exp_iff.mpr hD
  have hz : |transformedValue R b t| / forwardFactor d u ≤ |transformedValue R b t| :=
    div_le_self (abs_nonneg _) hF
  have hη := valueEta_pos b
  have hu' : (u : ℝ) ≤ 4 := hu
  change |transformedValue R b (t + u)| ≤
    |transformedValue R b t| + (12 * valueEta b + 2 * K)
  change |transformedValue R b (t + u)| ≤
    |transformedValue R b t| / forwardFactor d u + 3 * valueEta b * u + 2 * K at hb
  nlinarith only [hb, hz, hη, hu']

theorem native_valueMagnitude_uniform_l2 (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (b : Fin 2) :
    ∃ C : ℝ, ∀ t : ℝ≥0,
      MemLp (valueMagnitude ε hε G complete s a b t) 2 G.μ ∧
      lpNorm (valueMagnitude ε hε G complete s a b t) 2 G.μ ≤ C := by
  let C := max (lpNorm (valueMagnitude ε hε G complete s a b 0) 2 G.μ)
    ((12 * valueEta b + 8 * ε) / (1 - Real.sqrt
      (contraction (blockProbability ε) (2 * valueEta b * presenceLevel ^ 2))))
  refine ⟨C + (12 * valueEta b + 8 * ε), fun t ↦ ?_⟩
  obtain ⟨n, u, hu, ht⟩ := block_remainder t
  have hZ := native_value_block_moments ε hε G complete s a b n
  let K := valueNoiseMaximum ε hε G complete s a b (blockStart n)
  have hK := forcing_allowance K
    (value_noise_maximum ε hε G complete s a b (blockStart n)).1
    (b := 3 * valueEta b) (mul_nonneg (by norm_num) (valueEta_pos b).le)
    (value_noise_maximum ε hε G complete s a b (blockStart n)).2.1
  have hs : 4 * (3 * valueEta b) = 12 * valueEta b := by ring
  rw [hs] at hK
  have hm := (valueMagnitude_adapted ε hε G complete s a b t).mono
    (G.filtration.le _) le_rfl
  have hb : ∀ᵐ ω ∂G.μ, |valueMagnitude ε hε G complete s a b t ω| ≤
      1 * valueMagnitude ε hε G complete s a b (blockStart n) ω +
        (12 * valueEta b + 2 * K ω) := by
    filter_upwards [native_value_between_blocks ε hε G complete s a b (blockStart n)]
      with ω hω
    simpa only [ht, K, valueMagnitude, abs_abs, one_mul] using hω u hu
  have hh := affine_lpNorm_step (by norm_num : (0 : ℝ) ≤ 1) hZ.1 hK.1 hm hb
  refine ⟨hh.1, ?_⟩
  have hblock : lpNorm (valueMagnitude ε hε G complete s a b (blockStart n)) 2 G.μ ≤ C := hZ.2
  nlinarith only [hh.2, hblock, hK.2]

theorem native_value_uniform_l2 (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (b : Fin 2) :
    ∃ C : ℝ, ∀ t : ℝ≥0,
      MemLp (fun ω ↦ value ((native ε hε G complete s a ω).state t) b) 2 G.μ ∧
      lpNorm (fun ω ↦ value ((native ε hε G complete s a ω).state t) b) 2 G.μ ≤ C := by
  obtain ⟨C, hC⟩ := native_valueMagnitude_uniform_l2 ε hε G complete s a b
  refine ⟨Real.exp (valueEta b / 2) * C, fun t ↦ ?_⟩
  have hm := (native_coordinate_adapted ε hε G complete s a t
    (.inr (.inr (.inl (0, b, ()))))).mono (G.filtration.le _) le_rfl
  have hb : ∀ᵐ ω ∂G.μ, |value ((native ε hε G complete s a ω).state t) b| ≤
      Real.exp (valueEta b / 2) * valueMagnitude ε hε G complete s a b t ω + 0 :=
    ae_of_all _ fun ω ↦ by simpa only [add_zero, valueMagnitude] using
      transformed_value_control (native ε hε G complete s a ω) b t
  have hh := affine_lpNorm_step (Real.exp_pos _).le (hC t).1 (memLp_const (0 : ℝ)) hm hb
  refine ⟨hh.1, ?_⟩
  have hi := mul_le_mul_of_nonneg_left (hC t).2 (Real.exp_pos (valueEta b / 2)).le
  have hz : lpNorm (fun _ : Ω ↦ (0 : ℝ)) 2 G.μ = 0 := by simp
  rw [hz, add_zero] at hh
  exact hh.2.trans hi

end
end MindFormal.A617Settling.Residual
