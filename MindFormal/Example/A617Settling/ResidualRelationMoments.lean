import MindFormal.Example.A617Settling.ResidualContraction
import MindFormal.Example.A617Settling.ResidualNoiseBounds
import MindFormal.Tools.A617Settling.UniformMoment
import MindFormal.Tools.A617Settling.Forcing
import MindFormal.Tools.A617Settling.TubeRecurrence
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Conditional ST11 contraction for the actual uncapped relation,
with its full endogenous gain and both native writers. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

local instance (G : EquationGround Ω (A × UnconfinedLearning.Coord)) :
    IsProbabilityMeasure G.μ := G.probability

def relationExcess (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (t : ℝ≥0) (ω : Ω) : ℝ :=
  excess 1 (relation ((native ε hε G complete s a ω).state t))

theorem relationExcess_adapted (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (t : ℝ≥0) :
    Measurable[G.filtration t] (relationExcess ε hε G complete s a t) := by
  have hx := native_coordinate_adapted ε hε G complete s a t (.inl (0, 0))
  let : MeasurableSpace Ω := G.filtration t
  exact (hx.abs.sub measurable_const).max measurable_const

theorem native_relation_excess_step (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (t : ℝ≥0) :
    ∀ᵐ ω ∂G.μ,
      relationExcess ε hε G complete s a (t + 4) ω ≤
        Real.exp (-relationBlockDose ε hε G complete s a t ω) *
          relationExcess ε hε G complete s a t ω +
        (12 + 2 * rawNoiseMaximum ε G (a, .inl (0, 0)) t ω) := by
  have hn := raw_noise_maximum ε G (a, .inl (0, 0)) t
  filter_upwards [hn.2.2, native_relation_innovation ε hε G complete s a]
    with ω hn hi
  let R := native ε hε G complete s a ω
  let K := rawNoiseMaximum ε G (a, .inl (0, 0)) t ω
  have hK : 0 ≤ K := noiseMaximum_nonneg _ _ _
  have hb := relation_block_bound ε R rfl t t.coe_nonneg 4 hK (by
    intro u hu
    dsimp only [R]
    rw [hi, hi, Real.toNNReal_add t.coe_nonneg hu.1, Real.toNNReal_coe]
    have hh := hn u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hu.2)
    simpa only [mul_sub] using hh)
  have hf : (forwardFactor (fun u ↦ relationDamping ε (R.input (t + u))
      (R.state (t + u))) 4)⁻¹ =
      Real.exp (-relationBlockDose ε hε G complete s a t ω) := by
    simp only [forwardFactor, relationBlockDose, Real.exp_neg]
    rfl
  simp only [div_eq_mul_inv, one_mul, NNReal.coe_ofNat, hf] at hb
  have he := excess_step (b := 1) (z := relation (R.state t))
    (z' := relation (R.state (t + 4))) (Real.exp_pos _).le
    (show 0 ≤ 12 + 2 * K by positivity) (by nlinarith only [hb])
  simpa only [relationExcess, R, K, NNReal.coe_add, NNReal.coe_ofNat] using he

theorem native_relation_block_moments (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) :
    ∀ n, MemLp (relationExcess ε hε G complete s a (blockStart n)) 2 G.μ ∧
      lpNorm (relationExcess ε hε G complete s a (blockStart n)) 2 G.μ ≤
        max (lpNorm (relationExcess ε hε G complete s a 0) 2 G.μ)
          ((12 + 8 * ε) / (1 - Real.sqrt (contraction (blockProbability ε) (3 / 2)))) := by
  let Z := fun n ↦ relationExcess ε hε G complete s a (blockStart n)
  let D := fun n ↦ relationBlockDose ε hε G complete s a (blockStart n)
  let K := fun n ↦ rawNoiseMaximum ε G (a, .inl (0, 0)) (blockStart n)
  let hB : BrownianFiltration G.μ G.filtration G.brownian :=
    ⟨G.isBrownian, G.adapted, G.joint_independent, G.future_independent⟩
  have hZ0 : MemLp (Z 0) 2 G.μ := by
    have he : Z 0 = fun _ ↦ excess 1 (relation (s.1 a).1.val) := by
      funext ω
      simp only [Z, blockStart, Nat.cast_zero, mul_zero, relationExcess, NNReal.coe_zero,
        native_state_zero]
    rw [he]
    exact memLp_const _
  have hS n := forcing_allowance (K n) (raw_noise_maximum ε G _ (blockStart n)).1
    (b := 3) (by norm_num) (by
      simpa only [K, abs_of_pos hε] using (raw_noise_maximum ε G _ (blockStart n)).2.1)
  have hD0 n ω : 0 ≤ D n ω := by
    apply intervalIntegral.integral_nonneg_of_forall (by norm_num : (0 : ℝ) ≤ 4)
    intro u
    exact (relationDamping_envelope ε _
      ((native ε hε G complete s a ω).realPath (blockStart n + u))).1
  have hc n : G.μ[fun ω ↦ Real.exp (-D n ω) ^ 2 | G.filtration (blockStart n)] ≤ᵐ[G.μ]
      fun _ ↦ contraction (blockProbability ε) (3 / 2) := by
    have he : (fun ω ↦ Real.exp (-D n ω) ^ 2) = fun ω ↦ Real.exp (-2 * D n ω) := by
      funext ω
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [he]
    exact (native_block_contractions ε hε G complete s a (blockStart n)
      (η := 1) (by norm_num)).1
  have hb n := native_relation_excess_step ε hε G complete s a (blockStart n)
  have htime n : blockStart (n + 1) = blockStart n + 4 := by
    simp only [blockStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hh := uniform_block_moments (fun n ↦ G.filtration (blockStart n))
    (fun n ↦ G.filtration.le _) Z (fun n ω ↦ Real.exp (-D n ω))
    (fun n ω ↦ 12 + 2 * K n ω)
    (fun n ↦ relationExcess_adapted ε hε G complete s a _)
    hZ0 (fun n ↦ Real.continuous_exp.measurable.comp
      (relationBlockDose_measurable ε hε G complete s a _).neg)
    (fun n ↦ by simpa only [show (4 : ℝ) * 3 = 12 by norm_num] using (hS n).1)
    (fun n ↦ ae_of_all _ fun ω ↦ ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hD0 n ω))⟩)
    (contraction_mem (blockProbability_mem hB (a, .inr (.inl 0)) hε)
      (by norm_num : (0 : ℝ) < 3 / 2))
    hc (fun n ↦ by
      filter_upwards [hb n] with ω hω
      simpa only [Z, K, D, htime, relationExcess, abs_of_nonneg (excess_nonneg _ _)] using hω)
    (fun n ↦ by simpa only [show (4 : ℝ) * 3 = 12 by norm_num] using (hS n).2)
  simpa only [Z, blockStart, Nat.cast_zero, mul_zero] using hh

end
end MindFormal.A617Settling.Residual
