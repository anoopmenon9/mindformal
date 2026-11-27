import MindFormal.Tools.A699Shared.ZeroBrownian
import MindFormal.Tools.BrownianFiltration
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Finite I]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : I → ℝ≥0 → Ω → ℝ}

def jointSourceVersion (hB : BrownianFiltration μ ℱ B) (i : I) : ℝ≥0 → Ω → ℝ :=
  zeroBrownian (hB.brownian i)

omit [Finite I] in
theorem jointSourceVersion_measurable (hB : BrownianFiltration μ ℱ B) (t : ℝ≥0) :
    Measurable (fun ω i ↦ jointSourceVersion hB i t ω) :=
  Measurable.of_eval fun i ↦ zeroBrownian_measurable (hB.brownian i) t

def jointSourceVersionFiltration (hB : BrownianFiltration μ ℱ B) : Filtration ℝ≥0 mΩ :=
  Filtration.natural (fun t ω i ↦ jointSourceVersion hB i t ω)
    (fun t ↦ (jointSourceVersion_measurable hB t).stronglyMeasurable)

theorem jointSourceVersion_original (hB : BrownianFiltration μ ℱ B) :
    ∀ᵐ ω ∂μ, ∀ i t, jointSourceVersion hB i t ω = B i t ω :=
  ae_all_iff.mpr fun i ↦ zeroBrownian_original (hB.brownian i)

/-- The simultaneous continuous zero-origin source versions form a
joint Brownian filtration on their natural past. Both cross-source and
past/future independence are transferred from the original ground on one
common full-measure event. No completion assumption is needed for laws
intrinsic to the comparison paths. -/
theorem jointSourceVersion_ground (hB : BrownianFiltration μ ℱ B) :
    BrownianFiltration μ (jointSourceVersionFiltration hB) (jointSourceVersion hB) := by
  refine ⟨fun i ↦ zeroBrownian_law (hB.brownian i), ?_, ?_, ?_⟩
  · intro i t
    exact (continuous_apply i).comp_stronglyMeasurable
      (Filtration.stronglyAdapted_natural
        (fun t ↦ (jointSourceVersion_measurable hB t).stronglyMeasurable) t)
  · apply hB.joint_independent.congr
    intro i
    filter_upwards [jointSourceVersion_original hB] with ω hω
    exact funext fun t ↦ (hω i t).symm
  · intro s
    rw [jointSourceVersionFiltration, Filtration.natural_eq_comap]
    let P := fun ω (u : Iic s) (i : I) ↦ B i u ω
    let F := fun ω (p : I × ℝ≥0) ↦ B p.1 (s + p.2) ω - B p.1 s ω
    have he (u : Iic s) (i : I) : Measurable[ℱ s] (fun ω ↦ B i u ω) :=
      (hB.adapted i u).measurable.mono (ℱ.mono u.property) le_rfl
    have hp : Measurable[ℱ s] P := by
      let : MeasurableSpace Ω := ℱ s
      exact Measurable.of_eval fun u ↦ Measurable.of_eval fun i ↦ he u i
    have hi : IndepFun P F μ :=
      indep_of_indep_of_le_left (hB.future_independent s) hp.comap_le
    apply hi.congr
    · filter_upwards [jointSourceVersion_original hB] with ω hω
      funext u i
      exact (hω i u).symm
    · filter_upwards [jointSourceVersion_original hB] with ω hω
      funext p
      dsimp only [F]
      rw [hω, hω]

end
end MindFormal.A699Shared
