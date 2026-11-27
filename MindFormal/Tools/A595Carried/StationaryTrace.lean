import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Stationarity turns a finite one-time moment into product integrability
on a finite time interval. In particular differentiation under expectation
is not a hypothesis of the stationary trace calculation. -/
theorem stationary_product_integrable_on (a b : ℝ) (f : ℝ × Ω → ℝ) (hm : Measurable f)
    (hl : ∀ t, IdentDistrib (fun ω ↦ f (t,ω)) (fun ω ↦ f (0,ω)) μ μ)
    (hi : Integrable (fun ω ↦ f (0,ω)) μ) :
    Integrable f ((volume.restrict (Ioc a b)).prod μ) := by
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · exact Eventually.of_forall fun t ↦ (hl t).symm.integrable_snd hi
  · have he : (fun t ↦ ∫ ω, ‖f (t,ω)‖ ∂μ) =
        fun _ : ℝ ↦ ∫ ω, ‖f (0,ω)‖ ∂μ := by
      funext t
      exact (hl t).norm.integral_eq
    rw [he]
    exact integrable_const _

theorem stationary_product_integrable (f : ℝ × Ω → ℝ) (hm : Measurable f)
    (hl : ∀ t, IdentDistrib (fun ω ↦ f (t,ω)) (fun ω ↦ f (0,ω)) μ μ)
    (hi : Integrable (fun ω ↦ f (0,ω)) μ) :
    Integrable f ((volume.restrict (Ioc (0 : ℝ) 1)).prod μ) :=
  stationary_product_integrable_on 0 1 f hm hl hi

theorem stationary_mixed_integrable_on (a b : ℝ) (f : ℝ × Ω → ℝ) (hm : Measurable f)
    (hl : ∀ t, IdentDistrib (fun ω ↦ f (t,ω)) (fun ω ↦ f (0,ω)) μ μ)
    (hi : MemLp (fun ω ↦ f (0,ω)) 2 μ) (Y : Ω → ℝ) (hY : Measurable Y)
    (hY2 : MemLp Y 2 μ) :
    Integrable (fun p : ℝ × Ω ↦ f p*Y p.2) ((volume.restrict (Ioc a b)).prod μ) := by
  have hf2 := stationary_product_integrable_on a b (fun p ↦ (f p)^2) (hm.pow_const 2)
    (fun t ↦ (hl t).sq) hi.integrable_sq
  have hg2 := stationary_product_integrable_on a b (fun p : ℝ × Ω ↦ (Y p.2)^2)
    ((hY.comp measurable_snd).pow_const 2)
    (fun _ ↦ IdentDistrib.refl hY2.integrable_sq.aemeasurable) hY2.integrable_sq
  apply (hf2.add hg2).mono' ((hm.mul (hY.comp measurable_snd)).aestronglyMeasurable)
  exact Eventually.of_forall fun p ↦ by
    rw [Real.norm_eq_abs]
    change |f p*Y p.2| ≤ (f p)^2+(Y p.2)^2
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (f p+Y p.2),sq_nonneg (f p-Y p.2)]

/-- A stationary joint activity/trace history at a single positive D4
rate. The moment assumptions are finite second moments at one time. -/
structure StationaryTrace (N : ℕ) (μ : Measure Ω) where
  x : ℝ → Ω → Fin N → ℝ
  r : ℝ → Ω → Fin N → ℝ
  rate : ℝ
  rate_pos : 0 < rate
  joint : Measurable (fun p : ℝ × Ω ↦ (x p.1 p.2,r p.1 p.2))
  stationary : ∀ t, IdentDistrib (fun ω ↦ (x t ω,r t ω))
    (fun ω ↦ (x 0 ω,r 0 ω)) μ μ
  x_second : ∀ j, MemLp (fun ω ↦ x 0 ω j) 2 μ
  r_second : ∀ j, MemLp (fun ω ↦ r 0 ω j) 2 μ
  d4 : ∀ᵐ ω ∂μ, ∀ t j,
    HasDerivAt (fun s ↦ r s ω j) (rate*(x t ω j-r t ω j)) t

variable {N : ℕ} (S : StationaryTrace N μ)

def StationaryTrace.cross (j l : Fin N) : ℝ := ∫ ω, S.r 0 ω j*S.x 0 ω l ∂μ
def StationaryTrace.gram (j l : Fin N) : ℝ := ∫ ω, S.r 0 ω j*S.r 0 ω l ∂μ

theorem StationaryTrace.cross_integrable (j l : Fin N) :
    Integrable (fun p : ℝ × Ω ↦ S.r p.1 p.2 j*S.x p.1 p.2 l)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod μ) := by
  apply stationary_product_integrable
  · exact ((measurable_pi_apply j).comp S.joint.snd).mul
      ((measurable_pi_apply l).comp S.joint.fst)
  · intro t
    exact (S.stationary t).comp
      (((measurable_pi_apply j).comp measurable_snd).mul
        ((measurable_pi_apply l).comp measurable_fst))
  · exact (S.r_second j).integrable_mul (S.x_second l)

theorem StationaryTrace.gram_integrable (j l : Fin N) :
    Integrable (fun p : ℝ × Ω ↦ S.r p.1 p.2 j*S.r p.1 p.2 l)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod μ) := by
  apply stationary_product_integrable
  · exact ((measurable_pi_apply j).comp S.joint.snd).mul
      ((measurable_pi_apply l).comp S.joint.snd)
  · intro t
    exact (S.stationary t).comp
      (((measurable_pi_apply j).comp measurable_snd).mul
        ((measurable_pi_apply l).comp measurable_snd))
  · exact (S.r_second j).integrable_mul (S.r_second l)

/-- Integrated product rule on the actual D4 histories, followed by Fubini
and stationarity. No Itô correction occurs for these finite-variation traces. -/
theorem StationaryTrace.moment_identity (j l : Fin N) :
    S.cross j l+S.cross l j = 2*S.gram j l := by
  let f : ℝ × Ω → ℝ := fun p ↦ S.rate*
    (S.r p.1 p.2 j*S.x p.1 p.2 l+S.r p.1 p.2 l*S.x p.1 p.2 j-
      2*(S.r p.1 p.2 j*S.r p.1 p.2 l))
  have hi : Integrable f ((volume.restrict (Ioc (0 : ℝ) 1)).prod μ) :=
    (((S.cross_integrable j l).add (S.cross_integrable l j)).sub
      ((S.gram_integrable j l).const_mul 2)).const_mul S.rate
  have hp : ∀ᵐ ω ∂μ, (∫ t in (0 : ℝ)..1, f (t,ω)) =
      S.r 1 ω j*S.r 1 ω l-S.r 0 ω j*S.r 0 ω l := by
    filter_upwards [S.d4,hi.prod_left_ae] with ω hd hint
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ S.r t ω j*S.r t ω l)
      (fun t _ ↦ ?_) ⟨hint,by simp⟩
    convert (hd t j).mul (hd t l) using 1
    dsimp [f]
    ring
  have hswap : (∫ ω, (∫ t in (0 : ℝ)..1, f (t,ω)) ∂μ) =
      ∫ t in (0 : ℝ)..1, ∫ ω, f (t,ω) ∂μ := by
    simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (integral_integral_swap (f := fun t ω ↦ f (t,ω)) hi).symm
  have hzero : (∫ ω, (∫ t in (0 : ℝ)..1, f (t,ω)) ∂μ) = 0 := by
    rw [integral_congr_ae hp]
    have h0 := (S.r_second j).integrable_mul (S.r_second l)
    have hl := (S.stationary 1).comp
      (((measurable_pi_apply j).comp measurable_snd).mul
        ((measurable_pi_apply l).comp measurable_snd))
    have h1 : Integrable (fun ω ↦ S.r 1 ω j*S.r 1 ω l) μ :=
      hl.symm.integrable_snd h0
    have h0' : Integrable (fun ω ↦ S.r 0 ω j*S.r 0 ω l) μ := h0
    rw [integral_sub h1 h0']
    exact sub_eq_zero.mpr hl.integral_eq
  have hav (t : ℝ) : (∫ ω, f (t,ω) ∂μ) =
      S.rate*(S.cross j l+S.cross l j-2*S.gram j l) := by
    have hl := (S.stationary t).comp (show Measurable
      (fun z : (Fin N → ℝ) × (Fin N → ℝ) ↦ S.rate*
        (z.2 j*z.1 l+z.2 l*z.1 j-2*(z.2 j*z.2 l))) by fun_prop)
    have he : (∫ ω, f (t,ω) ∂μ) = ∫ ω, f (0,ω) ∂μ := by
      simpa only [Function.comp_apply] using hl.integral_eq
    rw [he]
    dsimp [f,StationaryTrace.cross,StationaryTrace.gram]
    rw [integral_const_mul,integral_sub,integral_add,integral_const_mul]
    · exact (S.r_second j).integrable_mul (S.x_second l)
    · exact (S.r_second l).integrable_mul (S.x_second j)
    · exact ((S.r_second j).integrable_mul (S.x_second l)).add
        ((S.r_second l).integrable_mul (S.x_second j))
    · exact ((S.r_second j).integrable_mul (S.r_second l)).const_mul 2
  rw [hswap] at hzero
  simp only [hav,intervalIntegral.integral_const,sub_zero,one_smul] at hzero
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left S.rate_pos.ne')

omit [IsProbabilityMeasure μ] in
theorem StationaryTrace.gram_nonneg (z : Fin N → ℝ) :
    0 ≤ ∑ j, ∑ l, z j*S.gram j l*z l := by
  have hi (j l : Fin N) : Integrable
      (fun ω ↦ z j*(S.r 0 ω j*S.r 0 ω l)*z l) μ :=
    (((S.r_second j).integrable_mul (S.r_second l)).const_mul (z j)).mul_const (z l)
  have he : (∫ ω, (∑ j, z j*S.r 0 ω j)^2 ∂μ) =
      ∑ j, ∑ l, z j*S.gram j l*z l := by
    simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro l _
        rw [show (fun ω ↦ z j*S.r 0 ω j*(z l*S.r 0 ω l)) =
          fun ω ↦ z j*(S.r 0 ω j*S.r 0 ω l)*z l by funext ω; ring]
        rw [integral_mul_const,integral_const_mul]
        rfl
      · intro l _
        convert hi j l using 1
        funext ω
        ring
    · intro j _
      apply integrable_finsetSum
      intro l _
      convert hi j l using 1
      funext ω
      ring
  rw [← he]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- The antisymmetric cross-moment part drops out of its quadratic
contraction, even when the matrix itself is not reciprocal. -/
theorem StationaryTrace.cross_nonneg (z : Fin N → ℝ) :
    0 ≤ ∑ j, ∑ l, z j*S.cross j l*z l := by
  have hswap : (∑ j, ∑ l, z j*S.cross l j*z l) =
      ∑ j, ∑ l, z j*S.cross j l*z l := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have he : (∑ j, ∑ l, z j*(S.cross j l+S.cross l j)*z l) =
      2*(∑ j, ∑ l, z j*S.gram j l*z l) := by
    simp_rw [S.moment_identity]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hex : (∑ j, ∑ l, z j*(S.cross j l+S.cross l j)*z l) =
      (∑ j, ∑ l, z j*S.cross j l*z l)+(∑ j, ∑ l, z j*S.cross l j*z l) := by
    simp_rw [mul_add,add_mul,Finset.sum_add_distrib]
  rw [hex,hswap] at he
  linarith [S.gram_nonneg z]

end
end MindFormal.A595Carried
