import MindFormal.Tools.BrownianRestart
import MindFormal.Tools.DeterministicBrownianShift.TubePrice

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory
open DeterministicBrownianShift.Joint
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

def windowFiltration (ℱ : Filtration ℝ≥0 mΩ) (s : ℝ≥0) : Filtration ℝ≥0 mΩ :=
  ⟨fun t ↦ ℱ (s+t),fun _ _ h ↦ ℱ.mono (add_le_add le_rfl h),fun t ↦ ℱ.le (s+t)⟩

def windowBrownian (B : J → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) : J → ℝ≥0 → Ω → ℝ :=
  fun j t ω ↦ B j (s+t) ω-B j s ω

/-- The original finite source basis restarted at a deterministic cut,
with the entire entering filtration preserved. -/
theorem window_brownian_filtration (hB : BrownianFiltration μ ℱ B) (s : ℝ≥0) :
    BrownianFiltration μ (windowFiltration ℱ s) (windowBrownian B s) := by
  refine ⟨fun j ↦ (hB.brownian j).shift s,?_,?_,?_⟩
  · intro j t
    exact (hB.adapted j (s+t)).sub ((hB.adapted j s).mono
      (ℱ.mono (le_add_of_nonneg_right t.coe_nonneg)))
  · exact hB.joint_independent.comp
      (fun _ (x : ℝ≥0 → ℝ) t ↦ x (s+t)-x s) (fun _ ↦ by fun_prop)
  · intro r
    have he : (fun ω (p : J × ℝ≥0) ↦
        windowBrownian B s p.1 (r+p.2) ω-windowBrownian B s p.1 r ω)=
        (fun ω (p : J × ℝ≥0) ↦ B p.1 ((s+r)+p.2) ω-B p.1 (s+r) ω) := by
      funext ω p
      dsimp only [windowBrownian]
      rw [add_assoc]
      ring
    change Indep (ℱ (s+r)) (MeasurableSpace.comap _ inferInstance) μ
    rw [he]
    exact hB.future_independent (s+r)

def sourceWindow (hB : BrownianFiltration μ ℱ B) (s H : ℝ≥0) :
    Ω → J → C(Icc (0 : ℝ≥0) H, ℝ) :=
  sourcePaths (window_brownian_filtration hB s) H

theorem sourceWindow_measurable (hB : BrownianFiltration μ ℱ B) (s H : ℝ≥0) :
    Measurable (sourceWindow hB s H) :=
  sourcePaths_measurable (window_brownian_filtration hB s) H

theorem sourceWindow_original [Countable J] (hB : BrownianFiltration μ ℱ B) (s H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ j (t : Icc (0 : ℝ≥0) H),
      sourceWindow hB s H ω j t=B j (s+t) ω-B j s ω := by
  filter_upwards [common_source_version (window_brownian_filtration hB s)] with ω hω j t
  exact hω j t

end
end MindFormal.A695LearningValue
