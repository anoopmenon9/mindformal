import MindFormal.Run.AdmittedGroup
import MindFormal.Tools.BrownianStrongMarkov
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]

/-- A native group encounter, censored at a finite declared deadline.
Permanent absence therefore reaches the deadline instead of a fake hit. -/
def AdmittedGroup.encounterTime (E : AdmittedGroup Ω A N n T Λ J)
    (c : A × Bool) (j : ℕ) (H : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  min (((E.data.globalData ω).hitTime c j).untopD H) H

theorem admittedGroup_encounterTime_coe (E : AdmittedGroup Ω A N n T Λ J)
    (c : A × Bool) (j : ℕ) (H : ℝ≥0) (ω : Ω) :
    (E.encounterTime c j H ω : WithTop ℝ≥0) =
      min ((E.data.globalData ω).hitTime c j) H := by
  unfold AdmittedGroup.encounterTime
  cases (E.data.globalData ω).hitTime c j with
  | top =>
    change (min H H : ℝ≥0) = (min (⊤ : WithTop ℝ≥0) H)
    rw [min_self]
    exact (min_eq_right le_top).symm
  | coe s =>
    change ((min s H : ℝ≥0) : WithTop ℝ≥0) = min (s : WithTop ℝ≥0) H
    exact WithTop.coe_min _ _

/-- Actual native group encounters, including their finite deadline
alternative, are stopping times of the original common ground. -/
theorem admittedGroup_encounterTime_stopping (E : AdmittedGroup Ω A N n T Λ J)
    (c : A × Bool) (j : ℕ) (H : ℝ≥0) :
    IsStoppingTime E.ground.filtration
      (fun ω ↦ (E.encounterTime c j H ω : WithTop ℝ≥0)) := by
  simp_rw [admittedGroup_encounterTime_coe]
  exact ((physicalGroup_adapted_stopping E.data).2.2.2.2.1 c j).min_const H

/-- Every member's entire physical state is known at any finite stopping
time of the ground, in particular at the group's actual encounters. -/
theorem admittedGroup_stopped_state (E : AdmittedGroup Ω A N n T Λ J)
    {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace]
      (fun ω a ↦ (E.data.globalData ω).path a (τ ω)) := by
  have hm a : Measurable[hτ.measurableSpace]
      (fun ω ↦ (E.data.globalData ω).path a (τ ω)) := by
    have hp := ((physicalGroup_adapted_stopping E.data).1 a).stronglyAdapted
      |>.isStronglyProgressive_of_continuous (fun ω ↦ (E.data.globalData ω).path a |>.continuous)
    exact measurable_stoppedValue hp hτ
  let X (ω : Ω) (a : A) := (E.data.globalData ω).path a (τ ω)
  change Measurable[hτ.measurableSpace] X
  let : MeasurableSpace Ω := hτ.measurableSpace
  exact Measurable.of_eval hm

omit [Fintype A] [Nonempty A] in
/-- The common sources restart together with their product Wiener law,
independently of all information available at a finite group encounter.
This does not assert reconstruction of the world's or clocks' continuation. -/
theorem admittedGroup_encounter_sources (E : AdmittedGroup Ω A N n T Λ J)
    {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Indep (MeasurableSpace.comap
      (BrownianFiltration.futureAt E.ground.brownian τ) inferInstance)
      hτ.measurableSpace E.ground.μ ∧
    E.ground.μ.map (BrownianFiltration.futureAt E.ground.brownian τ) =
      Measure.pi (fun _ : J ↦ gaussianLimit) := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    ⟨E.ground.isBrownian, E.ground.adapted, E.ground.joint_independent,
      E.ground.future_independent⟩
  exact ⟨hB.futureAt_indep hτ, hB.map_futureAt hτ⟩

end
end MindFormal
