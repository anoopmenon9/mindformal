import MindFormal.Tools.A641Awareness.Averages
import MindFormal.Tools.A641Awareness.Covariance

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory Set
open scoped BigOperators

/-- The probability occupation of the declared finite interval, before
any distributional or stationary limit. -/
def timeOccupation (H : ℝ) : Measure ℝ := ENNReal.ofReal H⁻¹ • volume.restrict (Ioc 0 H)

theorem integral_timeOccupation {H : ℝ} (hH : 0 < H) (f : ℝ → ℝ) :
    (∫ t,f t ∂timeOccupation H)=timeMean H f := by
  rw [timeOccupation,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr hH.le)]
  rw [timeMean,intervalIntegral.integral_of_le hH.le]
  simp only [smul_eq_mul,div_eq_inv_mul]

theorem integrable_timeOccupation {H : ℝ} (hH : 0 < H) {V : Type*}
    [NormedAddCommGroup V] {f : ℝ → V} (hf : IntervalIntegrable f volume 0 H) :
    Integrable f (timeOccupation H) :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le hH.le).mp hf).smul_measure
    ENNReal.ofReal_ne_top

theorem vector_time_mean {C : Type*} [Fintype C] {H : ℝ} (hH : 0 < H)
    (g : ℝ → EuclideanSpace ℝ C)
    (hg : ∀ j,IntervalIntegrable (fun t ↦ g t j) volume 0 H) (j : C) :
    (∫ t,g t ∂timeOccupation H) j=timeMean H (fun t ↦ g t j) := by
  rw [eval_integral_piLp (fun j ↦ integrable_timeOccupation hH (hg j)),
    integral_timeOccupation hH]

theorem vector_time_cov {C : Type*} [Fintype C] {H : ℝ} (hH : 0 < H)
    (f : ℝ → ℝ) (g : ℝ → EuclideanSpace ℝ C)
    (hf : IntervalIntegrable f volume 0 H)
    (hg : ∀ j,IntervalIntegrable (fun t ↦ g t j) volume 0 H)
    (hfg : ∀ j,IntervalIntegrable (fun t ↦ f t*g t j) volume 0 H) (j : C) :
    (centeredCovariance (timeOccupation H) f g) j=timeCov H f (fun t ↦ g t j) := by
  have hint (k : C) : Integrable
      (fun t ↦ ((f t-(∫ z,f z ∂timeOccupation H)) •
        (g t-(∫ z,g z ∂timeOccupation H))) k) (timeOccupation H) := by
    simp only [PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,
      integral_timeOccupation hH,vector_time_mean hH g hg]
    apply integrable_timeOccupation hH
    have he : (fun t ↦ (f t-timeMean H f)*(g t k-timeMean H (fun s ↦ g s k)))=
        fun t ↦ f t*g t k-f t*timeMean H (fun s ↦ g s k)-timeMean H f*g t k+
          timeMean H f*timeMean H (fun s ↦ g s k) := by funext t;ring
    rw [he]
    exact ((hfg k).sub (hf.mul_const _)).sub ((hg k).const_mul _) |>.add intervalIntegrable_const
  rw [centeredCovariance,eval_integral_piLp hint]
  simp only [PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,
    integral_timeOccupation hH,vector_time_mean hH g hg]
  exact (timeCov_centered hH.ne' f (fun t ↦ g t j) hf (hg j) (hfg j)).symm

end
end MindFormal.A641Awareness
