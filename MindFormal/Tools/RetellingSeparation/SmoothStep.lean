import Mathlib
set_option linter.style.header false

/-! The finite C1 plateau function in S2. Its corner derivatives agree;
the derivative is globally Lipschitz. -/
namespace MindFormal.RetellingSeparation
noncomputable section
open Set Filter
open scoped Topology NNReal

def clip (x : ℝ) : ℝ := max 0 (min 1 x)

def cubic (x : ℝ) : ℝ := 3*x^2-2*x^3

def step (x : ℝ) : ℝ := cubic (clip x)

def stepSlope (x : ℝ) : ℝ := 6*clip x*(1-clip x)

theorem clip_bounds (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem clip_of_nonpos {x : ℝ} (hx : x ≤ 0) : clip x = 0 := by
  exact max_eq_left ((min_le_right _ _).trans hx)

theorem clip_of_one_le {x : ℝ} (hx : 1 ≤ x) : clip x = 1 := by
  simp [clip, min_eq_left hx]

theorem clip_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clip x = x := by
  simp [clip, min_eq_right hx.2, max_eq_right hx.1]

theorem step_of_nonpos {x : ℝ} (hx : x ≤ 0) : step x = 0 := by
  simp [step, clip_of_nonpos hx, cubic]

theorem step_of_one_le {x : ℝ} (hx : 1 ≤ x) : step x = 1 := by
  norm_num [step, clip_of_one_le hx, cubic]

theorem cubic_deriv (x : ℝ) : HasDerivAt cubic (6*x*(1-x)) x := by
  convert (((hasDerivAt_id x).pow 2).const_mul 3).sub
    (((hasDerivAt_id x).pow 3).const_mul 2) using 1
  · ext y
    simp only [cubic, Pi.sub_apply, Pi.pow_apply, id_eq]
  · simp only [id_eq]
    ring

theorem step_deriv (x : ℝ) : HasDerivAt step (stepSlope x) x := by
  have inner (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt step (6*x*(1-x)) (Icc 0 1) x := by
    apply (cubic_deriv x).hasDerivWithinAt.congr
    · intro y hy
      simp only [step, clip_of_mem hy]
    · simp only [step, clip_of_mem hx]
  by_cases hx0 : x ≤ 0
  · have hl : HasDerivWithinAt step 0 (Iic 0) x := by
      apply (hasDerivWithinAt_const x (Iic 0) (0 : ℝ)).congr
      · intro y hy
        exact step_of_nonpos hy
      · exact step_of_nonpos hx0
    by_cases hlt : x < 0
    · simpa [stepSlope, clip_of_nonpos hx0] using
        hl.hasDerivAt (Iic_mem_nhds hlt)
    · have hx : x = 0 := by linarith
      subst x
      have hr := inner 0 (by norm_num)
      norm_num at hr
      have hu := hl.union hr
      have hn : Iic (0 : ℝ) ∪ Icc 0 1 ∈ 𝓝 (0 : ℝ) := by
        apply mem_of_superset (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
        intro y hy
        by_cases hy0 : y ≤ 0
        · exact Or.inl hy0
        · exact Or.inr ⟨by linarith, hy.le⟩
      simpa [stepSlope, clip] using hu.hasDerivAt hn
  · have hxpos : 0 < x := by linarith
    by_cases hx1 : 1 ≤ x
    · have hr : HasDerivWithinAt step 0 (Ici 1) x := by
        apply (hasDerivWithinAt_const x (Ici 1) (1 : ℝ)).congr
        · intro y hy
          exact step_of_one_le hy
        · exact step_of_one_le hx1
      by_cases hlt : 1 < x
      · simpa [stepSlope, clip_of_one_le hx1] using
          hr.hasDerivAt (Ici_mem_nhds hlt)
      · have hx : x = 1 := by linarith
        subst x
        have hl := inner 1 (by norm_num)
        norm_num at hl
        have hu := hl.union hr
        have hn : Icc (0 : ℝ) 1 ∪ Ici 1 ∈ 𝓝 (1 : ℝ) := by
          apply mem_of_superset (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
          intro y hy
          by_cases hy1 : 1 ≤ y
          · exact Or.inr hy1
          · exact Or.inl ⟨hy.le, by linarith⟩
        simpa [stepSlope, clip] using hu.hasDerivAt hn
    · have hi := inner x ⟨hxpos.le, by linarith⟩
      have hn : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hxpos (by linarith)
      simpa [stepSlope, clip_of_mem (show x ∈ Icc (0 : ℝ) 1 from
        ⟨hxpos.le, by linarith⟩)] using hi.hasDerivAt hn

theorem stepSlope_nonneg (x : ℝ) : 0 ≤ stepSlope x := by
  have h := clip_bounds x
  exact mul_nonneg (mul_nonneg (by norm_num) h.1) (by linarith)

theorem step_monotone : Monotone step := by
  apply monotone_of_deriv_nonneg (fun x ↦ (step_deriv x).differentiableAt)
  intro x
  rw [(step_deriv x).deriv]
  exact stepSlope_nonneg x

theorem step_bounds (x : ℝ) : 0 ≤ step x ∧ step x ≤ 1 := by
  have h := clip_bounds x
  have hc : step x = step (clip x) := by rw [step, step, clip_of_mem h]
  rw [hc]
  constructor
  · have hh := step_monotone h.1
    simpa only [step_of_nonpos (le_refl 0)] using hh
  · have hh := step_monotone h.2
    simpa only [step_of_one_le (le_refl 1)] using hh

theorem clip_lipschitz : LipschitzWith 1 clip := by
  unfold clip
  simpa only [max_eq_right (show (0 : ℝ≥0) ≤ 1 by norm_num), id_eq, min_comm] using
    (LipschitzWith.const 0).max (LipschitzWith.min_const LipschitzWith.id 1)

theorem stepSlope_lipschitz : LipschitzWith 6 stepSlope := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hx := clip_bounds x
  have hy := clip_bounds y
  have hf : |1-clip x-clip y| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have he : stepSlope x-stepSlope y =
      6*(clip x-clip y)*(1-clip x-clip y) := by unfold stepSlope; ring
  calc
    dist (stepSlope x) (stepSlope y) =
        6 * |clip x-clip y| * |1-clip x-clip y| := by
          rw [Real.dist_eq, he, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<6)]
    _ ≤ 6*|clip x-clip y| := by nlinarith [abs_nonneg (clip x-clip y)]
    _ ≤ 6*dist x y := by
      have h := clip_lipschitz.dist_le_mul x y
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
        mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 6 by norm_num)

theorem step_lipschitz : LipschitzWith 2 step := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x ↦ (step_deriv x).differentiableAt)
  intro x
  rw [(step_deriv x).deriv]
  change |stepSlope x| ≤ 2
  rw [abs_of_nonneg (stepSlope_nonneg x)]
  unfold stepSlope
  nlinarith [sq_nonneg (clip x-1/2)]

end
end MindFormal.RetellingSeparation
