import MindFormal.Run.OwnNoiseToolkit.NativeAdaptation
import Mathlib.MeasureTheory.Integral.Prod

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Absolute primary-flow bill on the original native run. -/
def primaryMagnitude (E : StateExperiment Ω N n T Λ J)
    (κ : (Fin N → ℝ) → Fin 2 → ℝ) (ω : Ω) : ℝ :=
  ∫ t in Icc (0 : ℝ) E.horizon,
    |κ ((E.supportHistory ω).input t) 1-κ ((E.supportHistory ω).input t) 0|

/-- Progressiveness of the actual history-dependent input makes its finite
primary bill measurable, including erroneous native branches. -/
theorem primaryMagnitude_measurable (E : StateExperiment Ω N n T Λ J)
    (κ : (Fin N → ℝ) → Fin 2 → ℝ) (hκ : Continuous κ) :
    Measurable (primaryMagnitude E κ) := by
  have hu : Measurable (fun p : Iic E.horizon × Ω ↦
      (E.supportHistory p.2).input (p.1.val : ℝ)) :=
    ((constructed_input_progressive E.own.data.toPhysicalNoiseData E.horizon).measurable).mono
      (by
        apply sup_le
        · exact le_sup_left
        · exact le_sup_of_le_right (MeasurableSpace.comap_mono (E.ground.filtration.le _)))
      le_rfl
  have hm : Measurable (fun p : Ω × ℝ ↦
      ((⟨min p.2.toNNReal E.horizon,by
        change min p.2.toNNReal E.horizon≤E.horizon
        exact min_le_right _ _⟩ : Iic E.horizon),p.1)) := by
    fun_prop
  have hi := hu.comp hm
  have hf : Measurable (fun p : Ω × ℝ ↦
      |κ ((E.supportHistory p.1).input (min p.2.toNNReal E.horizon)) 1-
        κ ((E.supportHistory p.1).input (min p.2.toNNReal E.horizon)) 0|) :=
    (((continuous_apply (1 : Fin 2)).measurable.comp (hκ.measurable.comp hi)).sub
      ((continuous_apply (0 : Fin 2)).measurable.comp (hκ.measurable.comp hi))).abs
  have hg := (hf.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Icc (0 : ℝ) E.horizon))).measurable
  convert hg using 1
  funext ω
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have he : min (t.toNNReal : ℝ) (E.horizon : ℝ)=t := by
    rw [Real.toNNReal_of_nonneg ht.1]
    exact min_eq_left ht.2
  rw [he]

end
end MindFormal.A695LogicPaper
