import MindFormal.Example.A617Settling.ResidualRelationMoments
import MindFormal.Tools.A617Settling.Remainder
import MindFormal.Tools.A617Settling.AffineMoment
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Uniform relation moments at all times, including every incomplete
four-unit block and every fixed finite preparation. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

local instance (G : EquationGround Ω (A × UnconfinedLearning.Coord)) :
    IsProbabilityMeasure G.μ := G.probability

theorem native_relation_between_blocks (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (t : ℝ≥0) :
    ∀ᵐ ω ∂G.μ, ∀ u ≤ (4 : ℝ≥0),
      |relation ((native ε hε G complete s a ω).state (t + u))| ≤
        relationExcess ε hε G complete s a t ω +
          (14 + 2 * rawNoiseMaximum ε G (a, .inl (0, 0)) t ω) := by
  filter_upwards [(raw_noise_maximum ε G (a, .inl (0, 0)) t).2.2,
    native_relation_innovation ε hε G complete s a] with ω hn hi u hu
  let R := native ε hε G complete s a ω
  let K := rawNoiseMaximum ε G (a, .inl (0, 0)) t ω
  let d := fun v ↦ relationDamping ε (R.input (t + v)) (R.state (t + v))
  have hK : 0 ≤ K := noiseMaximum_nonneg _ _ _
  have hb := relation_block_bound ε R rfl t t.coe_nonneg u hK (by
    intro v hv
    dsimp only [R]
    rw [hi, hi, Real.toNNReal_add t.coe_nonneg hv.1, Real.toNNReal_coe]
    simpa only [mul_sub] using hn v.toNNReal
      ((Real.toNNReal_le_iff_le_coe.mpr hv.2).trans hu))
  have hD : 0 ≤ ∫ v in (0 : ℝ)..(u : ℝ), d v := by
    apply intervalIntegral.integral_nonneg_of_forall u.coe_nonneg
    intro v
    exact (relationDamping_envelope ε _ (R.realPath (t + v))).1
  have hF : 1 ≤ forwardFactor d u := Real.one_le_exp_iff.mpr hD
  have hFpos : 0 < forwardFactor d u := Real.exp_pos _
  have hA : 0 ≤ 1 / forwardFactor d u := by positivity
  have hz : |relation (R.state t)| / forwardFactor d u ≤ |relation (R.state t)| :=
    div_le_self (abs_nonneg _) hF
  have hstart : |relation (R.state t)| ≤
      relationExcess ε hε G complete s a t ω + 1 := by
    have hm := le_max_left (|relation (R.state t)| - 1) 0
    change |relation (R.state t)| ≤ excess 1 (relation (R.state t)) + 1
    unfold excess
    linarith only [hm]
  have hu' : (u : ℝ) ≤ 4 := hu
  change |relation (R.state (t + u))| ≤ _
  change |relation (R.state (t + u))| ≤
    |relation (R.state t)| / forwardFactor d u + 3 * u +
      (1 - 1 / forwardFactor d u) + 2 * K at hb
  change _ ≤ relationExcess ε hε G complete s a t ω + (14 + 2 * K)
  linarith only [hb, hz, hA, hstart, hu']

theorem native_relation_uniform_l2 (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) :
    ∃ C : ℝ, ∀ t : ℝ≥0,
      MemLp (fun ω ↦ relation ((native ε hε G complete s a ω).state t)) 2 G.μ ∧
      lpNorm (fun ω ↦ relation ((native ε hε G complete s a ω).state t)) 2 G.μ ≤ C := by
  let C := max (lpNorm (relationExcess ε hε G complete s a 0) 2 G.μ)
    ((12 + 8 * ε) / (1 - Real.sqrt (contraction (blockProbability ε) (3 / 2))))
  refine ⟨C + (14 + 8 * ε), fun t ↦ ?_⟩
  obtain ⟨n, u, hu, ht⟩ := block_remainder t
  have hZ := native_relation_block_moments ε hε G complete s a n
  let K := rawNoiseMaximum ε G (a, .inl (0, 0)) (blockStart n)
  have hK := forcing_allowance K (raw_noise_maximum ε G _ (blockStart n)).1
    (b := 7 / 2) (by norm_num) (by
      simpa only [K, abs_of_pos hε] using (raw_noise_maximum ε G _ (blockStart n)).2.1)
  norm_num only [show (4 : ℝ) * (7 / 2) = 14 by norm_num] at hK
  have hm := (native_coordinate_adapted ε hε G complete s a t (.inl (0, 0))).mono
    (G.filtration.le _) le_rfl
  have hb : ∀ᵐ ω ∂G.μ, |relation ((native ε hε G complete s a ω).state t)| ≤
      1 * relationExcess ε hε G complete s a (blockStart n) ω + (14 + 2 * K ω) := by
    filter_upwards [native_relation_between_blocks ε hε G complete s a (blockStart n)]
      with ω hω
    simpa only [ht, K, one_mul, NNReal.coe_add] using hω u hu
  have hh := affine_lpNorm_step (by norm_num : (0 : ℝ) ≤ 1) hZ.1 hK.1 hm hb
  refine ⟨hh.1, ?_⟩
  have hblock : lpNorm (relationExcess ε hε G complete s a (blockStart n)) 2 G.μ ≤ C := hZ.2
  have hnorm : lpNorm (fun ω ↦ relation ((native ε hε G complete s a ω).state t)) 2 G.μ ≤
      1 * lpNorm (relationExcess ε hε G complete s a (blockStart n)) 2 G.μ +
        lpNorm (fun ω ↦ 14 + 2 * K ω) 2 G.μ := hh.2
  nlinarith only [hnorm, hblock, hK.2]

end
end MindFormal.A617Settling.Residual
