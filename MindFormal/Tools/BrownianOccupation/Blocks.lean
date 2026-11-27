import MindFormal.Tools.BrownianFiltration
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
set_option linter.style.header false

/-! Independence of entire Brownian increment paths on ordered disjoint
deterministic blocks. Shared endpoints cause no problem because each
block subtracts its own entering Brownian value. -/

namespace MindFormal.BrownianOccupation
noncomputable section
open Set MeasureTheory ProbabilityTheory
open Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Whole within-block increment paths are mutually independent, even
with arbitrary finite-dimensional reads inside each block. This is
proved from their joint Gaussian law and zero cross-block covariance;
independence of fresh blocks is not an additional hypothesis. -/
theorem independent_blocks {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    (s e : ℕ → ℝ≥0) (hse : ∀ n, s n ≤ e n)
    (hsep : ∀ n m, n < m → e n ≤ s m) :
    iIndepFun (fun n ω (t : Icc (s n) (e n)) ↦ B t ω - B (s n) ω) μ := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  have hg : IsGaussianProcess (fun p : (n : ℕ) × Icc (s n) (e n) ↦
      fun ω ↦ B p.2 ω - B (s p.1) ω) μ := by
    apply hB.isGaussianProcess.of_isGaussianProcess
    intro p
    refine ⟨{(p.2 : ℝ≥0), s p.1},
      { toFun := fun x ↦ x ⟨p.2, by simp⟩ - x ⟨s p.1, by simp⟩
        map_add' := fun x y ↦ by simp; ring
        map_smul' := fun c x ↦ by simp; ring }, ?_⟩
    simp
  apply hg.iIndepFun_of_covariance_eq_zero
  · intro n t
    exact (hB.toIsPreBrownianReal.aemeasurable t).sub
      (hB.toIsPreBrownianReal.aemeasurable (s n))
  · intro n m hnm t u
    wlog h : n < m generalizing n m
    · rw [covariance_comm]
      exact this m n hnm.symm u t (by omega)
    have hts : (t : ℝ≥0) ≤ s m := t.property.2.trans (hsep n m h)
    have hss : s n ≤ s m := (hse n).trans (hsep n m h)
    have htu : (t : ℝ≥0) ≤ u := hts.trans u.property.1
    have hsu : s n ≤ (u : ℝ≥0) := hss.trans u.property.1
    rw [covariance_fun_sub_fun_sub]
    · simp only [hB.covariance_fun_eval, min_eq_left htu, min_eq_left hts,
        min_eq_left hsu, min_eq_left hss]
      ring
    all_goals exact (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two

/-- The full rescaled future after a block's entering time. Only its
restriction to `[0,1]` is used for independence across different blocks. -/
def scaledBlock (B : ℝ≥0 → Ω → ℝ) (s : ℕ → ℝ≥0) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (Real.sqrt (s (n + 1) - s n : ℝ≥0))⁻¹ *
    (B (s n + (s (n + 1) - s n) * t) ω - B (s n) ω)

/-- Each normalized future is standard Brownian by the proved shift
and scaling laws. No new independent innovation is introduced. -/
theorem scaledBlock_brownian {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    {s : ℕ → ℝ≥0} (hs : StrictMono s) (n : ℕ) :
    IsBrownianReal (scaledBlock B s n) μ := by
  have hlen : s (n + 1) - s n ≠ 0 := (tsub_pos_iff_lt.mpr (hs (Nat.lt_succ_self n))).ne'
  exact (hB.shift (s n)).smul hlen

/-- The unit-window restrictions of all rescaled disjoint blocks are
mutually independent. Their full futures would overlap, so independence
is stated only for the correctly restricted paths. -/
theorem independent_scaledBlocks {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    {s : ℕ → ℝ≥0} (hs : StrictMono s) :
    iIndepFun (fun n ω (t : Icc (0 : ℝ≥0) 1) ↦ scaledBlock B s n t ω) μ := by
  have hi := independent_blocks hB s (fun n ↦ s (n + 1))
    (fun n ↦ hs.monotone (Nat.le_succ n))
    (fun n m hnm ↦ hs.monotone (Nat.succ_le_iff.mpr hnm))
  let g (n : ℕ) (t : Icc (0 : ℝ≥0) 1) : Icc (s n) (s (n + 1)) :=
    ⟨s n + (s (n + 1) - s n) * t, by
      constructor
      · exact le_self_add
      · calc
          s n + (s (n + 1) - s n) * (t : ℝ≥0) ≤ s n + (s (n + 1) - s n) * 1 := by
            gcongr; exact t.property.2
          _ = s (n + 1) := by
            rw [mul_one, add_tsub_cancel_of_le (hs.monotone (Nat.le_succ n))]⟩
  have hmap (n : ℕ) : Measurable (fun f : Icc (s n) (s (n + 1)) → ℝ ↦
      fun t : Icc (0 : ℝ≥0) 1 ↦
        (Real.sqrt (s (n + 1) - s n : ℝ≥0))⁻¹ * f (g n t)) := by
    exact Measurable.of_eval fun t ↦ measurable_const.mul (measurable_pi_apply _)
  exact hi.comp _ hmap

end
end MindFormal.BrownianOccupation
