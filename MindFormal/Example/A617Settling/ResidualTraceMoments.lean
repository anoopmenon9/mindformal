import MindFormal.Example.A617Settling.ResidualActivityAllTime
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Uniform D4 second moments from the original trace filter. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

local instance (G : EquationGround Ω (A × UnconfinedLearning.Coord)) :
    IsProbabilityMeasure G.μ := G.probability

def traceSample (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (t : ℝ≥0) (ω : Ω) : ℝ :=
  trace ((native ε hε G complete s a ω).state t)

theorem native_trace_block_upper (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (t : ℝ≥0) :
    ∀ᵐ ω ∂G.μ, ∀ u ≤ (4 : ℝ≥0),
      traceSample ε hε G complete s a (t + u) ω ≤
        Real.exp (-(u : ℝ)) * traceSample ε hε G complete s a t ω +
          (1 - Real.exp (-(u : ℝ))) *
            (activitySample ε hε G complete s a t ω +
              (1 + 2 * rawNoiseMaximum ε G (a, .inr (.inl 0)) t ω)) := by
  filter_upwards [native_activity_block_upper ε hε G complete s a t] with ω hx u hu
  let R := native ε hε G complete s a ω
  have hx0 : 0 ≤ activitySample ε hε G complete s a t ω := (R.realPath t).property.1 0
  have hh := trace_block_upper R 0 ()
    (B := activitySample ε hε G complete s a t ω +
      (1 + 2 * rawNoiseMaximum ε G (a, .inr (.inl 0)) t ω))
    rfl t.coe_nonneg u.coe_nonneg (by
    intro v hv
    have hb := hx v.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hv.2).trans hu)
    simp only [activitySample, NNReal.coe_add, Real.coe_toNNReal v hv.1] at hb
    have he := mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv.1)) hx0
    change activity (R.state (t + v)) ≤ _
    change activity (R.state (t + v)) ≤
      Real.exp (-v) * activitySample ε hε G complete s a t ω + 1 +
        2 * rawNoiseMaximum ε G (a, .inr (.inl 0)) t ω at hb
    linarith only [hb, he])
  exact hh

theorem native_trace_uniform_l2 (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) :
    ∃ C : ℝ, ∀ t : ℝ≥0,
      MemLp (traceSample ε hε G complete s a t) 2 G.μ ∧
      lpNorm (traceSample ε hε G complete s a t) 2 G.μ ≤ C := by
  obtain ⟨CX, hCX⟩ := native_activity_uniform_l2 ε hε G complete s a
  let Z := fun n ↦ traceSample ε hε G complete s a (blockStart n)
  let K := fun n ↦ rawNoiseMaximum ε G (a, .inr (.inl 0)) (blockStart n)
  let S := fun n ω ↦ activitySample ε hε G complete s a (blockStart n) ω + (1 + 2 * K n ω)
  have hS n : MemLp (S n) 2 G.μ ∧ lpNorm (S n) 2 G.μ ≤ CX + (1 + 8 * ε) := by
    have hK := forcing_allowance (K n) (raw_noise_maximum ε G _ (blockStart n)).1
      (b := 1 / 4) (by norm_num) (by
        simpa only [K, abs_of_pos hε] using (raw_noise_maximum ε G _ (blockStart n)).2.1)
    norm_num only [show (4 : ℝ) * (1 / 4) = 1 by norm_num] at hK
    refine ⟨(hCX _).1.add hK.1, ?_⟩
    have hn := lpNorm_add_le (hCX (blockStart n)).1
      (g := fun ω ↦ 1 + 2 * K n ω) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    change lpNorm (S n) 2 G.μ ≤ _ at hn
    exact hn.trans (add_le_add (hCX _).2 hK.2)
  have hZ n : Measurable (Z n) :=
    (native_coordinate_adapted ε hε G complete s a _ (.inr (.inr (.inr (0, ()))))).mono
      (G.filtration.le _) le_rfl
  have hZ0 : MemLp (Z 0) 2 G.μ := by
    have he : Z 0 = fun _ ↦ trace (s.1 a).1.val := by
      funext ω
      simp only [Z, blockStart, Nat.cast_zero, mul_zero, traceSample, NNReal.coe_zero,
        native_state_zero]
    rw [he]
    exact memLp_const _
  have hb n : ∀ᵐ ω ∂G.μ, |Z (n + 1) ω| ≤ Real.exp (-4) * Z n ω + S n ω := by
    filter_upwards [native_trace_block_upper ε hε G complete s a (blockStart n)]
      with ω hω
    have ht : blockStart (n + 1) = blockStart n + 4 := by
      simp only [blockStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    have hz : 0 ≤ Z (n + 1) ω :=
      ((native ε hε G complete s a ω).realPath _).property.2 0 ()
    have hS0 : 0 ≤ S n ω := by
      change 0 ≤ activitySample ε hε G complete s a (blockStart n) ω +
        (1 + 2 * K n ω)
      exact add_nonneg
        (((native ε hε G complete s a ω).realPath _).property.1 0)
        (add_nonneg (by norm_num)
          (mul_nonneg (by norm_num) (noiseMaximum_nonneg _ _ _)))
    have hh := hω 4 le_rfl
    rw [abs_of_nonneg hz]
    change Z (n + 1) ω ≤ _
    have hqS := mul_nonneg (Real.exp_pos (-4)).le hS0
    change traceSample ε hε G complete s a (blockStart n + 4) ω ≤
      Real.exp (-4) * Z n ω + (1 - Real.exp (-4)) * S n ω at hh
    rw [← ht] at hh
    change Z (n + 1) ω ≤ _ at hh
    nlinarith only [hh, hqS]
  have hq : Real.exp (-4) ∈ Ico (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hblocks := affine_uniform_blocks Z S hq hZ hZ0 (fun n ↦ (hS n).1)
    (fun n ↦ (hS n).2) hb
  let C := max (lpNorm (Z 0) 2 G.μ) ((CX + (1 + 8 * ε)) / (1 - Real.exp (-4)))
  refine ⟨C + (CX + (1 + 8 * ε)), fun t ↦ ?_⟩
  obtain ⟨n, u, hu, ht⟩ := block_remainder t
  have hm : Measurable (traceSample ε hε G complete s a t) :=
    (native_coordinate_adapted ε hε G complete s a t (.inr (.inr (.inr (0, ()))))).mono
      (G.filtration.le _) le_rfl
  have hb' : ∀ᵐ ω ∂G.μ, |traceSample ε hε G complete s a t ω| ≤ 1 * Z n ω + S n ω := by
    filter_upwards [native_trace_block_upper ε hε G complete s a (blockStart n)]
      with ω hω
    have hz : 0 ≤ traceSample ε hε G complete s a t ω :=
      ((native ε hε G complete s a ω).realPath _).property.2 0 ()
    have hz0 : 0 ≤ Z n ω :=
      ((native ε hε G complete s a ω).realPath _).property.2 0 ()
    have hs0 : 0 ≤ S n ω := by
      change 0 ≤ activitySample ε hε G complete s a (blockStart n) ω +
        (1 + 2 * K n ω)
      exact add_nonneg
        (((native ε hε G complete s a ω).realPath _).property.1 0)
        (add_nonneg (by norm_num)
          (mul_nonneg (by norm_num) (noiseMaximum_nonneg _ _ _)))
    have he := mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr u.coe_nonneg)) hz0
    have heS := mul_nonneg (Real.exp_pos (-(u : ℝ))).le hs0
    have hh := hω u hu
    rw [← ht] at hh
    rw [abs_of_nonneg hz]
    change traceSample ε hε G complete s a t ω ≤
      Real.exp (-(u : ℝ)) * Z n ω + (1 - Real.exp (-(u : ℝ))) * S n ω at hh
    nlinarith only [hh, he, heS]
  have hh := affine_lpNorm_step (by norm_num : (0 : ℝ) ≤ 1) (hblocks n).1 (hS n).1 hm hb'
  refine ⟨hh.1, ?_⟩
  have hc : lpNorm (Z n) 2 G.μ ≤ C := (hblocks n).2
  nlinarith only [hh.2, hc, (hS n).2]

end
end MindFormal.A617Settling.Residual
