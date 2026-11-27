import MindFormal.Example.A617Settling.ResidualActivityMoments
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

local instance (G : EquationGround Ω (A × UnconfinedLearning.Coord)) :
    IsProbabilityMeasure G.μ := G.probability

theorem native_activity_uniform_l2 (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) :
    ∃ C : ℝ, ∀ t : ℝ≥0,
      MemLp (activitySample ε hε G complete s a t) 2 G.μ ∧
      lpNorm (activitySample ε hε G complete s a t) 2 G.μ ≤ C := by
  let C := max (lpNorm (activitySample ε hε G complete s a 0) 2 G.μ)
    ((1 + 8 * ε) / (1 - Real.exp (-4)))
  refine ⟨C + (1 + 8 * ε), fun t ↦ ?_⟩
  obtain ⟨n, u, hu, ht⟩ := block_remainder t
  have hZ := native_activity_block_moments ε hε G complete s a n
  let K := rawNoiseMaximum ε G (a, .inr (.inl 0)) (blockStart n)
  have hK := forcing_allowance K (raw_noise_maximum ε G _ (blockStart n)).1
    (b := 1 / 4) (by norm_num) (by
      simpa only [K, abs_of_pos hε] using (raw_noise_maximum ε G _ (blockStart n)).2.1)
  norm_num only [show (4 : ℝ) * (1 / 4) = 1 by norm_num] at hK
  have hm := (native_coordinate_adapted ε hε G complete s a t (.inr (.inl 0))).mono
    (G.filtration.le _) le_rfl
  have hb : ∀ᵐ ω ∂G.μ, |activitySample ε hε G complete s a t ω| ≤
      1 * activitySample ε hε G complete s a (blockStart n) ω + (1 + 2 * K ω) := by
    filter_upwards [native_activity_block_upper ε hε G complete s a (blockStart n)]
      with ω hω
    have hx0 : 0 ≤ activitySample ε hε G complete s a (blockStart n) ω :=
      ((native ε hε G complete s a ω).realPath _).property.1 0
    have hx : 0 ≤ activitySample ε hε G complete s a t ω :=
      ((native ε hε G complete s a ω).realPath _).property.1 0
    have he := mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr u.coe_nonneg)) hx0
    have hh := hω u hu
    rw [← ht] at hh
    rw [abs_of_nonneg hx]
    dsimp only [K]
    linarith only [hh, he]
  have hh := affine_lpNorm_step (by norm_num : (0 : ℝ) ≤ 1) hZ.1 hK.1 hm hb
  refine ⟨hh.1, ?_⟩
  have hblock : lpNorm (activitySample ε hε G complete s a (blockStart n)) 2 G.μ ≤ C := hZ.2
  have hnorm : lpNorm (activitySample ε hε G complete s a t) 2 G.μ ≤
      1 * lpNorm (activitySample ε hε G complete s a (blockStart n)) 2 G.μ +
        lpNorm (fun ω ↦ 1 + 2 * K ω) 2 G.μ := hh.2
  nlinarith only [hnorm, hblock, hK.2]

end
end MindFormal.A617Settling.Residual
