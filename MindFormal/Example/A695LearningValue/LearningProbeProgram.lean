import MindFormal.Example.A695LearningValue.LearningOrderPhases

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried.Omission

/-- Append a cue-only probe at a deterministic cut. The original
training display, including every gap, is retained before the cut. -/
def probeDisplay (D : Display 2) (c : ℝ) : Display 2 where
  input t := if t ≤ c then D.input t else oneInput 0
  measurable := D.measurable.piecewise measurableSet_Iic measurable_const
  bounds := by
    intro t i
    split_ifs
    · exact D.bounds t i
    · simp only [oneInput]
      split_ifs <;> norm_num

theorem probe_before (D : Display 2) {c t : ℝ} (ht : t < c) :
    (probeDisplay D c).input t=D.input t := ite_eq_left ht.le

theorem probe_before_le (D : Display 2) {c t : ℝ} (ht : t ≤ c) :
    (probeDisplay D c).input t=D.input t := ite_eq_left ht

theorem probe_after (D : Display 2) {c t : ℝ} (ht : c < t) :
    (probeDisplay D c).input t=oneInput 0 := ite_eq_right (not_le.mpr ht)

variable {N : ℕ}

theorem baseX_prefix (D E : Display N) {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ s ∈ Ioo 0 t, D.input s = E.input s) (i : Fin N) :
    baseX D i t=baseX E i t := by
  apply conv_congr_Ioo ht
  intro s hs
  unfold baseTarget
  rw [hu s hs]

theorem baseR_prefix (D E : Display N) {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ s ∈ Ioo 0 t, D.input s = E.input s) (i : Fin N) :
    baseR D i t=baseR E i t := by
  apply conv_congr_Ioo ht
  intro s hs
  exact baseX_prefix D E hs.1.le (fun v hv ↦ hu v ⟨hv.1,hv.2.trans hs.2⟩) i

theorem coefficient_prefix (P : Parameters) (D E : Display N) {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ s ∈ Ioo 0 t, D.input s = E.input s) (i j : Fin N) :
    coefficient P D i j t=coefficient P E i j t := by
  apply intervalIntegral.integral_congr_Ioo_of_le ht
  intro s hs
  have hp : ∀ v ∈ Ioo 0 s,D.input v=E.input v :=
    fun v hv ↦ hu v ⟨hv.1,hv.2.trans hs.2⟩
  dsimp only
  rw [baseX_prefix D E hs.1.le hp,baseR_prefix D E hs.1.le hp,hu s hs]

theorem fullCoefficient_prefix (P : Parameters) (D E : Display N) {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ s ∈ Ioo 0 t, D.input s = E.input s) (i j : Fin N) :
    fullCoefficient P D i j t=fullCoefficient P E i j t := by
  unfold fullCoefficient
  rw [coefficient_prefix P D E ht hu,baseX_prefix D E ht hu,
    baseX_prefix D E ht hu,baseR_prefix D E ht hu]

end
end MindFormal.A695LearningValue.LearningLeading
