import MindFormal.Tools.DescriptionWeightsAlgebra.Core
set_option linter.style.header false

namespace MindFormal.DescriptionWeightsAlgebra
noncomputable section
open Filter Topology

def firstSlope (χ : ℝ) (z P dz dP : ℝ → ℝ) (x : ℝ) : ℝ :=
  (dz x * P x - z x * dP x) / (χ * P x ^ 2)

def secondSlope (χ : ℝ) (z P dz dP : ℝ → ℝ) (ddz ddP x : ℝ) : ℝ :=
  (ddz * P x ^ 2 - z x * ddP * P x - 2 * dz x * P x * dP x +
    2 * z x * dP x ^ 2) / (χ * P x ^ 3)

theorem read_derivative {χ g x a b : ℝ} {z P : ℝ → ℝ}
    (hz : HasDerivAt z a x) (hP : HasDerivAt P b x)
    (hpool : 0 < P x) (hactive : g < z x / P x) :
    HasDerivAt (fun t ↦ read χ g (z t) (P t))
      ((a * P x - z x * b) / (χ * P x ^ 2)) x := by
  have hd := ((hz.div hP hpool.ne').sub_const g).div_const χ
  have he : (fun t ↦ read χ g (z t) (P t)) =ᶠ[𝓝 x]
      (fun t ↦ (z t / P t - g) / χ) := by
    have hc := hz.continuousAt.div hP.continuousAt hpool.ne'
    filter_upwards [hc.eventually (lt_mem_nhds hactive)] with t ht
    change g < z t / P t at ht
    exact read_active (by linarith)
  convert hd.congr_of_eventuallyEq he using 1
  ring

theorem slope_derivative {χ x ddz ddP : ℝ} {z P dz dP : ℝ → ℝ}
    (hχ : χ ≠ 0) (hz : HasDerivAt z (dz x) x) (hP : HasDerivAt P (dP x) x)
    (hdz : HasDerivAt dz ddz x) (hdP : HasDerivAt dP ddP x)
    (hpool : P x ≠ 0) :
    HasDerivAt (firstSlope χ z P dz dP) (secondSlope χ z P dz dP ddz ddP x) x := by
  have hn := (hdz.mul hP).sub (hz.mul hdP)
  have hd := hn.div ((hP.pow 2).const_mul χ) (mul_ne_zero hχ (pow_ne_zero 2 hpool))
  convert hd using 1
  · rfl
  · unfold secondSlope
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub,
      pow_one]
    field_simp
    ring

/-- Second differentiation needs derivatives of the first-derivative fields
and a neighborhood on which they really are the first derivatives. -/
theorem read_second_derivative {χ g x ddz ddP : ℝ} {z P dz dP : ℝ → ℝ}
    (hχ : χ ≠ 0)
    (hfirst : ∀ᶠ t in 𝓝 x, HasDerivAt z (dz t) t ∧ HasDerivAt P (dP t) t)
    (hdz : HasDerivAt dz ddz x) (hdP : HasDerivAt dP ddP x)
    (hpool : 0 < P x) (hactive : g < z x / P x) :
    HasDerivAt (fun t ↦ read χ g (z t) (P t)) (firstSlope χ z P dz dP x) x ∧
    HasDerivAt (deriv (fun t ↦ read χ g (z t) (P t)))
      (secondSlope χ z P dz dP ddz ddP x) x := by
  have hx := hfirst.self_of_nhds
  have hcont := hx.1.continuousAt.div hx.2.continuousAt hpool.ne'
  have hpcont := hx.2.continuousAt
  have he : deriv (fun t ↦ read χ g (z t) (P t)) =ᶠ[𝓝 x] firstSlope χ z P dz dP := by
    filter_upwards [hfirst, hcont.eventually (lt_mem_nhds hactive),
      hpcont.eventually (lt_mem_nhds hpool)] with t ht ha hp
    exact (read_derivative ht.1 ht.2 hp ha).deriv
  exact ⟨read_derivative hx.1 hx.2 hpool hactive,
    (slope_derivative hχ hx.1 hx.2 hdz hdP hpool.ne').congr_of_eventuallyEq he⟩

end
end MindFormal.DescriptionWeightsAlgebra
