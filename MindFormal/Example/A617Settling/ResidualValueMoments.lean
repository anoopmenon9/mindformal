import MindFormal.Example.A617Settling.ResidualContraction
import MindFormal.Example.A617Settling.ResidualNoiseBounds
import MindFormal.Tools.A617Settling.UniformMoment
import MindFormal.Tools.A617Settling.Forcing
import MindFormal.Tools.A617Settling.TubeRecurrence
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Conditional ST11 contraction for both actual learned value kinds. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

local instance (G : EquationGround Ω (A × UnconfinedLearning.Coord)) :
    IsProbabilityMeasure G.μ := G.probability

def valueMagnitude (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (b : Fin 2) (t : ℝ≥0) (ω : Ω) : ℝ :=
  |transformedValue (native ε hε G complete s a ω) b t|

theorem valueMagnitude_adapted (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (b : Fin 2) (t : ℝ≥0) :
    Measurable[G.filtration t] (valueMagnitude ε hε G complete s a b t) := by
  have hf : Continuous (fun z : Physical ↦
      |multiplier (valueEta b) (presence z.val) * value z.val b|) := by
    unfold multiplier
    exact ((Real.continuous_exp.comp
      (((presence_continuous.pow 2).const_mul (-valueEta b)).div_const 2)).mul
      (value_continuous b)).abs
  have hm := hf.measurable.comp (native_path_adapted ε hε G complete s a t)
  convert hm using 1
  funext ω
  simp only [valueMagnitude, transformedValue, valueFactor, Evolution.state,
    Evolution.realPath, ContinuousMap.coe_mk, Real.toNNReal_coe]
  rfl

theorem native_value_magnitude_step (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (b : Fin 2) (t : ℝ≥0) :
    ∀ᵐ ω ∂G.μ,
      valueMagnitude ε hε G complete s a b (t + 4) ω ≤
        Real.exp (-valueBlockDose ε hε G complete s a t (valueEta b) ω) *
          valueMagnitude ε hε G complete s a b t ω +
        (12 * valueEta b + 2 * valueNoiseMaximum ε hε G complete s a b t ω) := by
  filter_upwards [(value_noise_maximum ε hε G complete s a b t).2.2] with ω hn
  let R := native ε hε G complete s a ω
  let K := valueNoiseMaximum ε hε G complete s a b t ω
  have hu u : R.input u 0 ∈ Icc (0 : ℝ) 3 := by
    have hh := native_input_bounds ε hε G complete s a ω u
    exact ⟨hh.1, hh.2.trans (by norm_num)⟩
  have hb := value_block_bound ε R rfl b t t.coe_nonneg 4 hu
    (K := K) (noiseMaximum_nonneg _ _ _) (by
      intro u hu
      have hh := hn u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hu.2)
      simpa only [Real.coe_toNNReal u hu.1] using hh)
  have hf : (forwardFactor (fun u ↦ valueDamping (valueEta b) (R.state (t + u))) 4)⁻¹ =
      Real.exp (-valueBlockDose ε hε G complete s a t (valueEta b) ω) := by
    simp only [forwardFactor, valueBlockDose, Real.exp_neg]
    rfl
  simp only [div_eq_mul_inv, hf, NNReal.coe_ofNat] at hb
  change |transformedValue R b (t + 4)| ≤ _
  dsimp only [valueMagnitude]
  nlinarith only [hb]

theorem native_value_block_moments (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (b : Fin 2) :
    ∀ n, MemLp (valueMagnitude ε hε G complete s a b (blockStart n)) 2 G.μ ∧
      lpNorm (valueMagnitude ε hε G complete s a b (blockStart n)) 2 G.μ ≤
        max (lpNorm (valueMagnitude ε hε G complete s a b 0) 2 G.μ)
          ((12 * valueEta b + 8 * ε) / (1 - Real.sqrt
            (contraction (blockProbability ε) (2 * valueEta b * presenceLevel ^ 2)))) := by
  let Z := fun n ↦ valueMagnitude ε hε G complete s a b (blockStart n)
  let D := fun n ↦ valueBlockDose ε hε G complete s a (blockStart n) (valueEta b)
  let K := fun n ↦ valueNoiseMaximum ε hε G complete s a b (blockStart n)
  let hB : BrownianFiltration G.μ G.filtration G.brownian :=
    ⟨G.isBrownian, G.adapted, G.joint_independent, G.future_independent⟩
  have hZ0 : MemLp (Z 0) 2 G.μ := by
    have he : Z 0 = fun _ ↦
        |multiplier (valueEta b) (presence (s.1 a).1.val) * value (s.1 a).1.val b| := by
      funext ω
      simp only [Z, blockStart, Nat.cast_zero, mul_zero, valueMagnitude, transformedValue,
        valueFactor, NNReal.coe_zero, native_state_zero]
    rw [he]
    exact memLp_const _
  have hS n := forcing_allowance (K n)
    (value_noise_maximum ε hε G complete s a b (blockStart n)).1
    (b := 3 * valueEta b) (mul_nonneg (by norm_num) (valueEta_pos b).le)
    (value_noise_maximum ε hε G complete s a b (blockStart n)).2.1
  have hD0 n ω : 0 ≤ D n ω := by
    apply intervalIntegral.integral_nonneg_of_forall (by norm_num : (0 : ℝ) ≤ 4)
    intro u
    exact (valueDamping_bounds (valueEta_pos b).le
      ((native ε hε G complete s a ω).realPath (blockStart n + u))).1
  have hc n : G.μ[fun ω ↦ Real.exp (-D n ω) ^ 2 | G.filtration (blockStart n)] ≤ᵐ[G.μ]
      fun _ ↦ contraction (blockProbability ε) (2 * valueEta b * presenceLevel ^ 2) := by
    have he : (fun ω ↦ Real.exp (-D n ω) ^ 2) = fun ω ↦ Real.exp (-2 * D n ω) := by
      funext ω
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [he]
    exact (native_block_contractions ε hε G complete s a (blockStart n) (valueEta_pos b)).2
  have hb n := native_value_magnitude_step ε hε G complete s a b (blockStart n)
  have htime n : blockStart (n + 1) = blockStart n + 4 := by
    simp only [blockStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hγ := contraction_mem (blockProbability_mem hB (a, .inr (.inl 0)) hε)
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (valueEta_pos b))
      (sq_pos_of_pos presenceLevel_pos))
  have hh := uniform_block_moments (fun n ↦ G.filtration (blockStart n))
    (fun n ↦ G.filtration.le _) Z (fun n ω ↦ Real.exp (-D n ω))
    (fun n ω ↦ 12 * valueEta b + 2 * K n ω)
    (fun n ↦ valueMagnitude_adapted ε hε G complete s a b _)
    hZ0 (fun n ↦ Real.continuous_exp.measurable.comp
      (valueBlockDose_measurable ε hε G complete s a _ (valueEta b)).neg)
    (fun n ↦ by simpa only [← mul_assoc, show (4 : ℝ) * 3 = 12 by norm_num] using (hS n).1)
    (fun n ↦ ae_of_all _ fun ω ↦ ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hD0 n ω))⟩) hγ hc
    (fun n ↦ by
      filter_upwards [hb n] with ω hω
      simpa only [Z, K, D, htime, valueMagnitude, abs_abs] using hω)
    (fun n ↦ by simpa only [← mul_assoc, show (4 : ℝ) * 3 = 12 by norm_num] using (hS n).2)
  simpa only [Z, blockStart, Nat.cast_zero, mul_zero] using hh

end
end MindFormal.A617Settling.Residual
