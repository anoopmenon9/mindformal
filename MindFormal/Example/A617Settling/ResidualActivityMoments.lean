import MindFormal.Example.A617Settling.ResidualContraction
import MindFormal.Example.A617Settling.ResidualNoiseBounds
import MindFormal.Tools.A617Settling.AffineMoment
import MindFormal.Tools.A617Settling.Forcing
import MindFormal.Tools.A617Settling.Remainder
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Uniform all-time activity moments on the original native population. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

local instance (G : EquationGround Ω (A × UnconfinedLearning.Coord)) :
    IsProbabilityMeasure G.μ := G.probability

def activitySample (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (t : ℝ≥0) (ω : Ω) : ℝ :=
  activity ((native ε hε G complete s a ω).state t)

theorem native_activity_block_upper (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (t : ℝ≥0) :
    ∀ᵐ ω ∂G.μ, ∀ u ≤ (4 : ℝ≥0),
      activitySample ε hε G complete s a (t + u) ω ≤
        Real.exp (-(u : ℝ)) * activitySample ε hε G complete s a t ω +
          1 + 2 * rawNoiseMaximum ε G (a, .inr (.inl 0)) t ω := by
  filter_upwards [(raw_noise_maximum ε G (a, .inr (.inl 0)) t).2.2,
    native_activity_innovation ε hε G complete s a] with ω hn hi u hu
  let R := native ε hε G complete s a ω
  have htarget v : R.target 0 v ≤ 1 := by
    have ht := (R.target_bounds 0 v).2
    change R.target 0 v < 1 - (1 / 4 : ℝ) at ht
    linarith only [ht]
  have hh := native_activity_upper R 0 rfl htarget t.coe_nonneg
    (by norm_num : (0 : ℝ) ≤ 4)
    (K := rawNoiseMaximum ε G (a, .inr (.inl 0)) t ω)
    (noiseMaximum_nonneg _ _ _) (by
      intro v hv
      dsimp only [R]
      rw [hi, hi, Real.toNNReal_add t.coe_nonneg hv.1, Real.toNNReal_coe]
      simpa only [mul_sub] using hn v.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hv.2))
    ⟨u, u.coe_nonneg, hu⟩
  exact hh

theorem native_activity_block_moments (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) :
    ∀ n, MemLp (activitySample ε hε G complete s a (blockStart n)) 2 G.μ ∧
      lpNorm (activitySample ε hε G complete s a (blockStart n)) 2 G.μ ≤
        max (lpNorm (activitySample ε hε G complete s a 0) 2 G.μ)
          ((1 + 8 * ε) / (1 - Real.exp (-4))) := by
  let Z := fun n ↦ activitySample ε hε G complete s a (blockStart n)
  let K := fun n ↦ rawNoiseMaximum ε G (a, .inr (.inl 0)) (blockStart n)
  have hZ n : Measurable (Z n) :=
    (native_coordinate_adapted ε hε G complete s a _ (.inr (.inl 0))).mono
      (G.filtration.le _) le_rfl
  have hZ0 : MemLp (Z 0) 2 G.μ := by
    have he : Z 0 = fun _ ↦ activity (s.1 a).1.val := by
      funext ω
      simp only [Z, blockStart, Nat.cast_zero, mul_zero, activitySample, NNReal.coe_zero,
        native_state_zero]
    rw [he]
    exact memLp_const _
  have hS n := forcing_allowance (K n) (raw_noise_maximum ε G _ (blockStart n)).1
    (b := 1 / 4) (by norm_num) (by
      simpa only [K, abs_of_pos hε] using (raw_noise_maximum ε G _ (blockStart n)).2.1)
  have hb n : ∀ᵐ ω ∂G.μ, |Z (n + 1) ω| ≤ Real.exp (-4) * Z n ω + (1 + 2 * K n ω) := by
    filter_upwards [native_activity_block_upper ε hε G complete s a (blockStart n)]
      with ω hω
    have ht : blockStart (n + 1) = blockStart n + 4 := by
      simp only [blockStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    have hnn : 0 ≤ Z (n + 1) ω :=
      ((native ε hε G complete s a ω).realPath _).property.1 0
    rw [abs_of_nonneg hnn]
    simpa only [Z, K, ht, NNReal.coe_ofNat, add_assoc] using hω 4 le_rfl
  have hq : Real.exp (-4) ∈ Ico (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hh := affine_uniform_blocks Z (fun n ω ↦ 1 + 2 * K n ω) hq hZ hZ0
    (fun n ↦ by norm_num only [show (4 : ℝ) * (1 / 4) = 1 by norm_num] at hS; exact (hS n).1)
    (fun n ↦ by simpa only [show (4 : ℝ) * (1 / 4) = 1 by norm_num] using (hS n).2) hb
  simpa only [Z, blockStart, Nat.cast_zero, mul_zero] using hh

end
end MindFormal.A617Settling.Residual
