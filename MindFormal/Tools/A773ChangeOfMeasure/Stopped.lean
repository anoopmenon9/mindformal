import MindFormal.Tools.PredictableVersion
import Mathlib.Probability.Process.Stopping

set_option linter.style.header false

/-! Stopping a progressive process: the process cut to `[0, τ]` of a stopping
time is progressive, and a progressive process is adapted. -/

namespace MindFormal.A773ChangeOfMeasure
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
  [NormedAddCommGroup E]

theorem progressive_adapted {X : ℝ≥0 → Ω → E} (hX : Progressive ℱ X) :
    StronglyAdapted ℱ X := fun t ↦ by
  let _ : MeasurableSpace Ω := ℱ t
  exact (hX t).comp_measurable
    ((measurable_const (a := (⟨t, Set.mem_Iic.mpr le_rfl⟩ : Iic t))).prodMk measurable_id)

/-- A progressive process cut to `[0, τ]` of a stopping time is progressive. -/
theorem progressive_stopped {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {X : ℝ≥0 → Ω → E} (hX : Progressive ℱ X) :
    Progressive ℱ (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then X t ω else 0) := by
  intro H
  let mP : MeasurableSpace (Iic H × Ω) := (inferInstance : MeasurableSpace (Iic H)).prod (ℱ H)
  have hm : Measurable[ℱ H] (fun ω ↦ min (τ ω) (H : WithTop ℝ≥0)) :=
    (hτ.min_const H).measurable_of_le fun _ ↦ min_le_right _ _
  have h1 : Measurable[mP] (fun p : Iic H × Ω ↦ min (τ p.2) (H : WithTop ℝ≥0)) :=
    hm.comp measurable_snd
  have h2 : Measurable[mP] (fun p : Iic H × Ω ↦ ((p.1 : ℝ≥0) : WithTop ℝ≥0)) :=
    WithTop.measurable_coe.comp (measurable_subtype_coe.comp measurable_fst)
  have hS : MeasurableSet[mP] {p : Iic H × Ω | ((p.1 : ℝ≥0) : WithTop ℝ≥0) ≤ τ p.2} := by
    have hlt : MeasurableSet[mP]
        {p : Iic H × Ω | min (τ p.2) (H : WithTop ℝ≥0) < ((p.1 : ℝ≥0) : WithTop ℝ≥0)} :=
      @measurableSet_lt _ _ _ _ _ mP _ _ _ _ _ h1 h2
    convert hlt.compl using 1
    ext p
    simp only [mem_ofPred_eq, mem_compl_iff, not_lt]
    have hp : ((p.1 : ℝ≥0) : WithTop ℝ≥0) ≤ H := WithTop.coe_le_coe.mpr p.1.property
    constructor
    · intro h
      exact le_min h hp
    · intro h
      exact h.trans (min_le_left _ _)
  exact StronglyMeasurable.ite hS (hX H) stronglyMeasurable_const

end
end MindFormal.A773ChangeOfMeasure
