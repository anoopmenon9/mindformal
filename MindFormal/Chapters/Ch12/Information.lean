import MindFormal.Chapters.Ch10.Information
import MindFormal.Run.SupportRecords
set_option linter.style.header false

namespace MindFormal.Judgment
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- J6's fixed-unit activity instrument on the complete own-noise run is
measurable. The scale is a declared instrument, not a fitted posterior. -/
theorem activity_read_measurable (E : StateExperiment Ω N n T Λ J)
    (t : ℝ≥0) (i : Fin N) (χ : ℝ) :
    Measurable (fun ω ↦ (E.supportHistory ω).x t i / χ) := by
  have hm := ((physicalBrownian_adapted_stopping
    E.own.data.toPhysicalNoiseData).1 t).mono (E.own.data.filtration.le t) le_rfl
  have hx := (measurable_pi_apply (.inr (.inl i))).comp
    (measurable_subtype_coe.comp hm)
  convert hx.div_const χ using 1
  funext ω
  simp [PhysicalGlobalData.x, PhysicalGlobalData.state, PhysicalGlobalData.realPath, mindActivity]

/-- J6: two posterior annotations on the same presented physical experiment
have the same actual activity read. If the target posteriors are zero and one,
accuracy within epsilon < 1/2 has probability at most 1/2 in at least one.
The equality of physical experiments is the indistinguishable-information
hold; it includes the responsive world and every innovation. No quiet writer,
fixed value, or negligible noise is assumed. This is the information
obstruction, not the separate fair-bit construction. -/
theorem bayes_information_own
    (E F : StateExperiment Ω N n T Λ J) (samePhysical : E = F)
    (t : ℝ≥0) (i : Fin N) (χ ε : ℝ) (hε : ε < 1 / 2) :
    E.ground.μ.real {ω | |(E.supportHistory ω).x t i / χ - 1| ≤ ε} +
      F.ground.μ.real {ω | |(F.supportHistory ω).x t i / χ| ≤ ε} ≤ 1 ∧
    (E.ground.μ.real {ω | |(E.supportHistory ω).x t i / χ - 1| ≤ ε} ≤ 1 / 2 ∨
      F.ground.μ.real {ω | |(F.supportHistory ω).x t i / χ| ≤ ε} ≤ 1 / 2) := by
  subst F
  let : IsProbabilityMeasure E.ground.μ := E.ground.probability
  have hread := activity_read_measurable E t i χ
  have hA : MeasurableSet {ω | |(E.supportHistory ω).x t i / χ - 1| ≤ ε} :=
    measurableSet_le ((hread.sub_const 1).abs) measurable_const
  have hB : MeasurableSet {ω | |(E.supportHistory ω).x t i / χ| ≤ ε} :=
    measurableSet_le hread.abs measurable_const
  have hd : Disjoint {ω | |(E.supportHistory ω).x t i / χ - 1| ≤ ε}
      {ω | |(E.supportHistory ω).x t i / χ| ≤ ε} := by
    rw [Set.disjoint_left]
    intro ω ha hb
    change |(E.supportHistory ω).x t i / χ - 1| ≤ ε at ha
    change |(E.supportHistory ω).x t i / χ| ≤ ε at hb
    have ha' := (abs_le.mp ha).1
    have hb' := (abs_le.mp hb).2
    linarith
  have he := Logic.indistinguishable_errors E.ground.μ hA hB hd
  have ha := probReal_add_probReal_compl (μ := E.ground.μ) hA
  have hb := probReal_add_probReal_compl (μ := E.ground.μ) hB
  constructor
  · linarith
  · by_contra hn
    push Not at hn
    linarith [hn.1, hn.2]

end
end MindFormal.Judgment
