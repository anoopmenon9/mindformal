import MindFormal.Tools.ReflectedOU.WienerFamily
import MindFormal.Tools.ReflectedOU.Exponential
import MindFormal.Tools.ItoPartsStopped
import MindFormal.Tools.ScalarExit.PrefixRiemann
import MindFormal.Tools.BrownianTimeReversal
set_option linter.style.header false

namespace MindFormal.ReflectedOU
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal InnerProductSpace
open ItoFiltration MathFin.WienerIntegralL2
variable {Ω : Type*}

def expCut (ν G : ℝ) (t : ℝ≥0) : ℝ → ℝ :=
  (Ioc (0 : ℝ) (t : ℝ)).indicator (fun s ↦ G * Real.exp (ν*s))

theorem memLp_expCut {ν : ℝ} (hν : 0 ≤ ν) (G : ℝ) (T t : ℝ≥0) :
    MemLp (expCut ν G t) 2 (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) := by
  apply MemLp.of_bound
    (((by fun_prop : Continuous (fun s : ℝ ↦ G*Real.exp (ν*s))).measurable.indicator
      measurableSet_Ioc).aestronglyMeasurable) (|G| * Real.exp (ν*T))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  by_cases ht : s ∈ Ioc (0 : ℝ) (t : ℝ)
  · rw [Set.indicator_of_mem ht,Real.norm_eq_abs,abs_mul,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hs.2 hν)) (abs_nonneg G)
  · rw [Set.indicator_of_notMem ht, norm_zero]
    positivity

def expCutLp {ν : ℝ} (hν : 0 ≤ ν) (G : ℝ) (T t : ℝ≥0) :
    Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) :=
  (memLp_expCut hν G T t).toLp _

theorem exp_energy {ν : ℝ} (hν : 0 < ν) (G : ℝ) (t : ℝ≥0) :
    (∫ s in Ioc (0 : ℝ) (t : ℝ), (G * Real.exp (ν*s))^2) = clock ν G t := by
  rw [← intervalIntegral.integral_of_le t.coe_nonneg]
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ ↦ G^2*Real.exp (2*ν*r)/(2*ν))
      ((G*Real.exp (ν*s))^2) s := by
    have hd := ((((hasDerivAt_id s).const_mul (2*ν)).exp).const_mul (G^2)).div_const (2*ν)
    change HasDerivAt (fun r : ℝ ↦ G^2*Real.exp (2*ν*r)/(2*ν)) _ s at hd
    apply hd.congr_deriv
    simp only [mul_one,id_eq]
    have he : Real.exp (ν*s)^2 = Real.exp (2*ν*s) := by
      rw [pow_two,← Real.exp_add]
      congr 1
      ring
    rw [mul_pow,he]
    field_simp
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((by fun_prop : Continuous (fun s : ℝ ↦ (G*Real.exp (ν*s))^2)).intervalIntegrable 0 (t : ℝ))
  rw [hi]
  simp only [mul_zero,Real.exp_zero,mul_one,clock]
  ring

theorem expCut_inner {ν : ℝ} (hν : 0 < ν) (G : ℝ) {T s t : ℝ≥0}
    (hs : s ≤ T) :
    ⟪expCutLp hν.le G T s, expCutLp hν.le G T t⟫_ℝ = clock ν G (min s t) := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply,conj_trivial]
  calc
    _ = ∫ r in Ioc (0 : ℝ) (T : ℝ),
        (Ioc (0 : ℝ) ((min s t : ℝ≥0) : ℝ)).indicator
          (fun r ↦ (G*Real.exp (ν*r))^2) r := by
      apply integral_congr_ae
      filter_upwards [(memLp_expCut hν.le G T s).coeFn_toLp,
        (memLp_expCut hν.le G T t).coeFn_toLp] with r hr hr'
      change expCutLp hν.le G T s r = expCut ν G s r at hr
      change expCutLp hν.le G T t r = expCut ν G t r at hr'
      change expCutLp hν.le G T t r * expCutLp hν.le G T s r = _
      rw [hr',hr]
      simp only [expCut,Set.indicator_apply,Set.mem_Ioc,NNReal.coe_min]
      by_cases h0 : 0 < r <;> by_cases h1 : r ≤ (s : ℝ) <;>
        by_cases h2 : r ≤ (t : ℝ) <;> simp [h0,h1,h2,pow_two]
    _ = ∫ r in Ioc (0 : ℝ) ((min s t : ℝ≥0) : ℝ), (G*Real.exp (ν*r))^2 := by
      rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_right (show ((min s t : ℝ≥0) : ℝ) ≤ T from
          (min_le_left s t).trans hs))]
    _ = _ := exp_energy hν G _

/-- The transformed continuous source, with the source's entering value centered.
This formula defines the representative at all times and on every sample. -/
def integralProcess (ν G : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (ν*t) * (G*(B t ω-B 0 ω)) -
    ∫ s in (0 : ℝ)..(t : ℝ), ν*Real.exp (ν*s)*(G*(B s.toNNReal ω-B 0 ω))

end
end MindFormal.ReflectedOU
