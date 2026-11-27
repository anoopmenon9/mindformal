import MindFormal.Example.SharedNoiseOptimizer.ConvolutionComparison
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.SharedNoiseOptimizer
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 03.19 OC19: the same positive variance on every disjoint unit
interval, with the source's positive activity amplitude. -/
def trialVariance (P : Parameters) : ℝ≥0 :=
  ⟨P.Gx ^ 2 * (1 - Real.exp (-2)) / 2, by
    have he := (Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)).le
    positivity⟩

/-- 03.19 OC19: nondegeneracy follows from Gx>0 and unit interval length. -/
theorem trialVariance_pos (P : Parameters) : 0 < trialVariance P := by
  change 0 < P.Gx ^ 2 * (1 - Real.exp (-2)) / 2
  exact div_pos (mul_pos (sq_pos_of_pos P.Gx_pos)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))) (by norm_num)

/-- 03.19 OC19: exponential discount cancels the absolute location of
the unit interval in its deterministic quadratic-variation clock. -/
theorem scaled_clock_increment (P : Parameters) (m : ℕ) :
    Real.exp (-((m : ℝ) + 1)) ^ 2 *
      (ReflectedOU.clock 1 P.Gx ((m : ℝ) + 1) - ReflectedOU.clock 1 P.Gx m) =
        (trialVariance P : ℝ) := by
  have h₁ : Real.exp (-((m : ℝ) + 1)) ^ 2 * Real.exp (2 * ((m : ℝ) + 1)) = 1 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    convert Real.exp_zero using 1
    congr 1
    ring
  have h₂ : Real.exp (-((m : ℝ) + 1)) ^ 2 * Real.exp (2 * (m : ℝ)) =
      Real.exp (-2) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  change _ = P.Gx ^ 2 * (1 - Real.exp (-2)) / 2
  unfold ReflectedOU.clock
  simp only [mul_one]
  calc
    _ = P.Gx ^ 2 *
        (Real.exp (-((m : ℝ) + 1)) ^ 2 * Real.exp (2 * ((m : ℝ) + 1)) -
          Real.exp (-((m : ℝ) + 1)) ^ 2 * Real.exp (2 * (m : ℝ))) / 2 := by ring
    _ = _ := by rw [h₁, h₂]

/-- 03.19 OC19: the original scalar activity source, on its own natural
filtration, has the Brownian-filtration structure needed for deterministic
integrals. This changes no source or probability measure. -/
theorem sourceFiltration (G : EquationGround Ω Coord) :
    BrownianFiltration G.μ
      (Filtration.natural (G.brownian (.inr (.inl 0)))
        (fun t ↦ ((G.adapted (.inr (.inl 0)) t).measurable.mono
          (G.filtration.le t) le_rfl).stronglyMeasurable))
      (fun _ : Unit ↦ G.brownian (.inr (.inl 0))) := by
  let := G.probability
  exact BrownianAbsorption.scalarBrownianFiltration (G.isBrownian _)
    (fun t ↦ (G.adapted _ t).measurable.mono (G.filtration.le t) le_rfl)

/-- 03.19 OC19: all original disjoint-unit convolutions are independent.
The clock Brownian motion is derived from that same source on that same
ground; deterministic discounting preserves independence. -/
theorem convolution_independent (P : Parameters) (G : EquationGround Ω Coord) :
    iIndepFun (convolution P G) G.μ := by
  let := G.probability
  have hB := ReflectedOU.clockBrownian_isBrownian (sourceFiltration G)
    (by norm_num : (0 : ℝ) < 1) P.Gx_pos
  have hmono : Monotone (fun m : ℕ ↦
      ReflectedOU.clockNN (by norm_num : (0 : ℝ) < 1) P.Gx (m : ℝ≥0)) := by
    intro a b hab
    apply (ReflectedOU.clockNN_strictMono (by norm_num) P.Gx_pos).monotone
    exact_mod_cast hab
  have hi := hB.toIsPreBrownianReal.hasIndepIncrements.nat hmono
  convert hi.comp (fun m x ↦ Real.exp (-((m : ℝ) + 1)) * x) (by fun_prop) using 1
  ext m ω
  simp only [convolution, Function.comp_apply, Nat.cast_add, Nat.cast_one,
    ReflectedOU.integralProcess_clock (by norm_num : (0 : ℝ) < 1) P.Gx_pos]

/-- 03.19 OC19: each original convolution is centered Gaussian with
exact common positive variance Gx²(1-exp(-2))/2, rather than an endpoint
marginal of a substituted source. -/
theorem convolution_hasLaw (P : Parameters) (G : EquationGround Ω Coord) (m : ℕ) :
    HasLaw (convolution P G m) (gaussianReal 0 (trialVariance P)) G.μ := by
  let := G.probability
  have hB := ReflectedOU.clockBrownian_isBrownian (sourceFiltration G)
    (by norm_num : (0 : ℝ) < 1) P.Gx_pos
  let τ := ReflectedOU.clockNN (by norm_num : (0 : ℝ) < 1) P.Gx
  have hτ : τ (m : ℝ≥0) ≤ τ (m + 1) :=
    (ReflectedOU.clockNN_strictMono (by norm_num) P.Gx_pos).monotone (by simp)
  have hv : NNReal.mk (Real.exp (-((m : ℝ) + 1)) ^ 2) (sq_nonneg _) *
      nndist (τ (m + 1) : ℝ) (τ m : ℝ) = trialVariance P := by
    apply NNReal.eq
    rw [NNReal.coe_mul, coe_nndist, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (show (τ m : ℝ) ≤ τ (m + 1) from hτ))]
    change Real.exp (-((m : ℝ) + 1)) ^ 2 *
      (ReflectedOU.clock 1 P.Gx ((m + 1 : ℝ≥0) : ℝ) -
        ReflectedOU.clock 1 P.Gx ((m : ℝ≥0) : ℝ)) = _
    simpa only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
      scaled_clock_increment P m
  have hl := gaussianReal_const_mul (hB.toIsPreBrownianReal.hasLaw_sub (τ (m + 1)) (τ m))
    (Real.exp (-((m : ℝ) + 1)))
  rw [mul_zero] at hl
  erw [hv] at hl
  convert hl using 1
  ext ω
  simp only [convolution,
    ReflectedOU.integralProcess_clock (by norm_num : (0 : ℝ) < 1) P.Gx_pos, τ]
  rfl

end
end MindFormal.SharedNoiseOptimizer
