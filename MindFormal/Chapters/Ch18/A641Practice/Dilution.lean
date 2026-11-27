import MindFormal.Run.A641Practice.TeachingFamily
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set Filter
open scoped Topology
variable {C : ℕ → Type*} [∀ k, Fintype (C k)] {T Λ E : Type*}
  [Fintype Λ] [MeasurableSpace E] {n : ℕ}

/-- AS6.5, including the full comparison trajectory, strict count
monotonicity, positive asymptotic coefficient, successive ratio and
uniform bound. Gain means may be ordered either way. -/
@[clause "23.9" 5]
theorem result_23_9_5_L646 {β Ccue xcue eteach xteach w₀ μ₀ μ₁ p : ℝ}
    (F : AveragedTeachingFamily C n T Λ E β Ccue xcue eteach xteach w₀
      (independentMoment₁ μ₀ μ₁ p) (independentMoment₂ μ₀ μ₁ p) (fun k ↦ μ₁*p^(k+1)))
    (hβ : β ∈ Ioo (0:ℝ) 1) (hC : 0 < Ccue) (hx : 0 < xcue)
    (he : 0 < eteach) (hi : 0 < xteach) (h₀ : 0 < μ₀) (h₁ : 0 < μ₁)
    (hp : p ∈ Ioo (0:ℝ) 1) :
    let d := (1-β)*Ccue*xcue
    let binding := β*xteach
    let b := Ccue*((1-β)*eteach+β*xteach)
    (∀ k, (∀ t, 0 ≤ t → ∀ j, F.W k t j=teachingCurve
      (teachingAverage (k+1) d binding (independentMoment₁ μ₀ μ₁ p k)
        (independentMoment₂ μ₀ μ₁ p k) (μ₁*p^(k+1))) (b*(μ₁*p^(k+1))) w₀ t) ∧
      ∀ j, Tendsto (fun t ↦ F.W k t j) atTop (𝓝 (independentLink b d binding μ₀ μ₁ p k))) ∧
    (∀ k, independentLink b d binding μ₀ μ₁ p (k+1) < independentLink b d binding μ₀ μ₁ p k) ∧
    (Tendsto (fun k : ℕ ↦ (k+1)*independentLink b d binding μ₀ μ₁ p k/p^k)
      atTop (𝓝 (b*μ₁/(d*μ₀*p)))) ∧
    (Tendsto (fun k : ℕ ↦ independentLink b d binding μ₀ μ₁ p (k+1)/
      independentLink b d binding μ₀ μ₁ p k) atTop (𝓝 p)) ∧
    ∀ k, independentLink b d binding μ₀ μ₁ p k ≤
      (b*μ₁/(d*min μ₀ μ₁))*p^k/(1+k*p) := by
  have hd : 0 < (1-β)*Ccue*xcue := mul_pos (mul_pos (sub_pos.mpr hβ.2) hC) hx
  have hb : 0 < β*xteach := mul_pos hβ.1 hi
  have hB : 0 < Ccue*((1-β)*eteach+β*xteach) :=
    mul_pos hC (add_pos (mul_pos (sub_pos.mpr hβ.2) he) hb)
  dsimp only
  refine ⟨?_,independent_link_decreasing hB hd hb h₀ h₁ hp,
    independent_link_asymptotic hd hb h₀ h₁ hp,
    independent_link_ratio hB hd hb h₀ h₁ hp,
    independent_link_upper hB hd hb h₀ h₁ hp⟩
  intro k
  have ht := F.trajectory hβ hC hx hi k
  refine ⟨ht.1,?_⟩
  simpa only [independent_average_formula hp.1.ne'] using ht.2

/-- AS6's same-marginal mixture has a positive inverse-count limit.
The trajectory is still the full named averaged teaching comparison. -/
@[clause "23.9" 6]
theorem result_23_9_6_L646 {β Ccue xcue eteach xteach w₀ μ₀ μ₁ ζ p : ℝ}
    (F : AveragedTeachingFamily C n T Λ E β Ccue xcue eteach xteach w₀
      (dependentMoment₁ μ₀ μ₁ ζ p) (dependentMoment₂ μ₀ μ₁ ζ p)
      (fun k ↦ μ₁*mixtureJoint ζ p k))
    (hβ : β ∈ Ioo (0:ℝ) 1) (hC : 0 < Ccue) (hx : 0 < xcue)
    (he : 0 < eteach) (hi : 0 < xteach) (h₀ : 0 < μ₀) (h₁ : 0 < μ₁)
    (hζ : ζ ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1) :
    let d := (1-β)*Ccue*xcue
    let binding := β*xteach
    let b := Ccue*((1-β)*eteach+β*xteach)
    (∀ k, (∀ t, 0 ≤ t → ∀ j, F.W k t j=teachingCurve
      (dependentDenominator d binding μ₀ μ₁ ζ p k) (b*(μ₁*mixtureJoint ζ p k)) w₀ t) ∧
      ∀ j, Tendsto (fun t ↦ F.W k t j) atTop (𝓝 (dependentLink b d binding μ₀ μ₁ ζ p k))) ∧
    0 < b*μ₁*ζ*p/(d*(μ₁*ζ*p+μ₀*(1-ζ)*p^2)) ∧
    Tendsto (fun k : ℕ ↦ (k+1)*dependentLink b d binding μ₀ μ₁ ζ p k) atTop
      (𝓝 (b*μ₁*ζ*p/(d*(μ₁*ζ*p+μ₀*(1-ζ)*p^2)))) := by
  have hd : 0 < (1-β)*Ccue*xcue := mul_pos (mul_pos (sub_pos.mpr hβ.2) hC) hx
  have hb : 0 < β*xteach := mul_pos hβ.1 hi
  have hB : 0 < Ccue*((1-β)*eteach+β*xteach) :=
    mul_pos hC (add_pos (mul_pos (sub_pos.mpr hβ.2) he) hb)
  dsimp only
  refine ⟨?_,dependent_link_asymptotic hB hd h₀ h₁ hζ hp⟩
  intro k
  simpa only [dependentDenominator,dependentLink,mul_assoc] using F.trajectory hβ hC hx hi k

end
end MindFormal.A641Practice
