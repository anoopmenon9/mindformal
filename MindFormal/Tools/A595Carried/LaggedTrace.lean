import MindFormal.Tools.A595Carried.StationaryTrace

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : ℕ} (S : StationaryTrace N μ)

omit [IsProbabilityMeasure μ] in
theorem StationaryTrace.x_law (t : ℝ) (j : Fin N) :
    IdentDistrib (fun ω ↦ S.x t ω j) (fun ω ↦ S.x 0 ω j) μ μ :=
  (S.stationary t).comp ((measurable_pi_apply j).comp measurable_fst)

omit [IsProbabilityMeasure μ] in
theorem StationaryTrace.r_law (t : ℝ) (j : Fin N) :
    IdentDistrib (fun ω ↦ S.r t ω j) (fun ω ↦ S.r 0 ω j) μ μ :=
  (S.stationary t).comp ((measurable_pi_apply j).comp measurable_snd)

theorem StationaryTrace.past_integrable {T : ℝ} (_hT : 0 ≤ T) (j l : Fin N) :
    Integrable (fun p : ℝ × Ω ↦ Real.exp (S.rate*p.1)*
      (S.x p.1 p.2 j*S.x 0 p.2 l)) ((volume.restrict (Ioc (-T) 0)).prod μ) := by
  have hY : Measurable (fun ω ↦ S.x 0 ω l) :=
    ((measurable_pi_apply l).comp S.joint.fst).comp (measurable_const.prodMk measurable_id)
  have hi := stationary_mixed_integrable_on (-T) 0
    (fun p : ℝ × Ω ↦ S.x p.1 p.2 j) ((measurable_pi_apply j).comp S.joint.fst)
    (fun t ↦ S.x_law t j) (S.x_second j) _ hY (S.x_second l)
  apply hi.bdd_mul (by fun_prop)
  apply (Measure.ae_prod_iff_ae_ae (show MeasurableSet
    {p : ℝ × Ω | ‖Real.exp (S.rate*p.1)‖ ≤ (1 : ℝ)} by measurability)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact Eventually.of_forall fun _ ↦ by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos S.rate_pos.le ht.2)

/-- Finite-past D4, before any improper integral or reciprocity premise.
All expectation/interchange steps are paid by stationary second moments. -/
theorem StationaryTrace.finite_past {T : ℝ} (hT : 0 ≤ T) (j l : Fin N) :
    S.cross j l = Real.exp (-S.rate*T)*(∫ ω,S.r (-T) ω j*S.x 0 ω l ∂μ)+
      S.rate*(∫ t in (-T)..0,Real.exp (S.rate*t)*(∫ ω,S.x t ω j*S.x 0 ω l ∂μ)) := by
  let f : ℝ × Ω → ℝ := fun p ↦ Real.exp (S.rate*p.1)*(S.x p.1 p.2 j*S.x 0 p.2 l)
  have hi : Integrable f ((volume.restrict (Ioc (-T) 0)).prod μ) := S.past_integrable hT j l
  have hp : ∀ᵐ ω ∂μ, S.rate*(∫ t in (-T)..0,f (t,ω)) =
      S.r 0 ω j*S.x 0 ω l-Real.exp (-S.rate*T)*(S.r (-T) ω j*S.x 0 ω l) := by
    filter_upwards [S.d4,hi.prod_left_ae] with ω hd hint
    have hdi t : HasDerivAt (fun s ↦ Real.exp (S.rate*s)*S.r s ω j*S.x 0 ω l)
        (S.rate*f (t,ω)) t := by
      convert ((((hasDerivAt_id t).const_mul S.rate).exp).mul (hd t j)).mul_const
        (S.x 0 ω l) using 1
      · funext s
        dsimp
      · dsimp only [f,id_eq]
        ring
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hdi t)
      (show IntervalIntegrable (fun t ↦ S.rate*f (t,ω)) volume (-T) 0 from
        ⟨hint.const_mul S.rate,by simp [Ioc_eq_empty_of_le (neg_nonpos.mpr hT)]⟩)
    rw [intervalIntegral.integral_const_mul] at he
    simpa only [mul_zero,Real.exp_zero,one_mul,neg_mul,mul_neg,mul_assoc] using he
  have hpast : Integrable (fun ω ↦ S.r (-T) ω j*S.x 0 ω l) μ :=
    ((S.r_law (-T) j).symm.memLp_snd (S.r_second j)).integrable_mul (S.x_second l)
  have hnow : Integrable (fun ω ↦ S.r 0 ω j*S.x 0 ω l) μ :=
    (S.r_second j).integrable_mul (S.x_second l)
  have hmean := integral_congr_ae hp
  rw [integral_const_mul,integral_sub hnow (hpast.const_mul _),integral_const_mul] at hmean
  have hswap : (∫ ω,(∫ t in (-T)..0,f (t,ω)) ∂μ) =
      ∫ t in (-T)..0,∫ ω,f (t,ω) ∂μ := by
    simp only [intervalIntegral.integral_of_le (neg_nonpos.mpr hT)]
    exact (integral_integral_swap (f := fun t ω ↦ f (t,ω)) hi).symm
  rw [hswap] at hmean
  have hav t : (∫ ω,f (t,ω) ∂μ) = Real.exp (S.rate*t)*(∫ ω,S.x t ω j*S.x 0 ω l ∂μ) :=
    by simpa only [f] using integral_const_mul (Real.exp (S.rate*t)) (fun ω ↦ S.x t ω j*S.x 0 ω l)
  simp only [hav] at hmean
  dsimp only [StationaryTrace.cross]
  linarith

omit [IsProbabilityMeasure μ] in
theorem StationaryTrace.past_cross_bound (t : ℝ) (j l : Fin N) :
    |∫ ω,S.r t ω j*S.x 0 ω l ∂μ| ≤
      (∫ ω,(S.r 0 ω j)^2 ∂μ)+(∫ ω,(S.x 0 ω l)^2 ∂μ) := by
  have hr := (S.r_law t j).symm.memLp_snd (S.r_second j)
  have hm : Integrable (fun ω ↦ S.r t ω j*S.x 0 ω l) μ := hr.integrable_mul (S.x_second l)
  calc
    _ ≤ ∫ ω,|S.r t ω j*S.x 0 ω l| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω,(S.r t ω j)^2+(S.x 0 ω l)^2 ∂μ := by
      apply integral_mono hm.abs (hr.integrable_sq.add (S.x_second l).integrable_sq)
      intro ω
      change |S.r t ω j*S.x 0 ω l| ≤ (S.r t ω j)^2+(S.x 0 ω l)^2
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg (S.r t ω j+S.x 0 ω l),sq_nonneg (S.r t ω j-S.x 0 ω l)]
    _ = _ := by rw [integral_add hr.integrable_sq (S.x_second l).integrable_sq,(S.r_law t j).sq.integral_eq]

omit [IsProbabilityMeasure μ] in
theorem StationaryTrace.past_term_vanishes (j l : Fin N) :
    Tendsto (fun T : ℝ ↦ Real.exp (-S.rate*T)*(∫ ω,S.r (-T) ω j*S.x 0 ω l ∂μ)) atTop (𝓝 0) := by
  have he : Tendsto (fun T : ℝ ↦ Real.exp (-S.rate*T)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos S.rate_pos))
  apply squeeze_zero_norm' (Eventually.of_forall fun T ↦ ?_)
    (by simpa only [zero_mul] using
      (he.mul_const ((∫ ω,(S.r 0 ω j)^2 ∂μ)+(∫ ω,(S.x 0 ω l)^2 ∂μ))))
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (S.past_cross_bound (-T) j l) (Real.exp_pos _).le

def StationaryTrace.lagPartial (T : ℝ) (j l : Fin N) : ℝ :=
  S.rate*(∫ t in (-T)..0,Real.exp (S.rate*t)*(∫ ω,S.x t ω j*S.x 0 ω l ∂μ))

theorem StationaryTrace.lag_limit (j l : Fin N) :
    Tendsto (fun T ↦ S.lagPartial T j l) atTop (𝓝 (S.cross j l)) := by
  have h := (tendsto_const_nhds (x := S.cross j l) (f := atTop)).sub
    (S.past_term_vanishes j l)
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  dsimp only [StationaryTrace.lagPartial]
  linarith [S.finite_past hT j l]

variable {Λ : Type*} [Fintype Λ]

/-- RC6.6 expressed as its convergent, exponentially weighted improper
lag integral. This condition concerns two-time activity laws, not an
assumed symmetry of the already averaged relation matrix. -/
def ReciprocalLags (S : Λ → StationaryTrace N μ) (γ : Λ → ℝ) : Prop :=
  ∀ j l, Tendsto (fun T ↦ ∑ k, γ k*((S k).lagPartial T j l-(S k).lagPartial T l j))
    atTop (𝓝 0)

end
end MindFormal.A595Carried
