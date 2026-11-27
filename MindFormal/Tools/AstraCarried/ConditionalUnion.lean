import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- Finite conditional union bound on one common paid entrance. The
individual failures may be arbitrarily dependent. -/
theorem conditional_finite_inter {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : Set Ω) (E : V → Set Ω)
    (hE : ∀ v, MeasurableSet (E v)) {δ : ℝ} (hA : 0 < μ.real A)
    (hprob : ∀ v, 1 - δ ≤ μ.real (A ∩ E v) / μ.real A) :
    1-Fintype.card V*δ ≤ μ.real (A ∩ ⋂ v, E v) / μ.real A := by
  have hb (v : V) : μ.real (A \ E v) ≤ δ*μ.real A := by
    have hh := (le_div_iff₀ hA).mp (hprob v)
    have hi := measureReal_inter_add_sdiff (μ := μ) (s := A) (hE v)
    linarith
  have he : A \ (⋂ v, E v) = ⋃ v, A \ E v := by
    ext ω
    simp only [mem_sdiff,mem_iInter,not_forall,mem_iUnion]
    tauto
  have hu : μ.real (A \ (⋂ v, E v)) ≤ (Fintype.card V:ℝ)*δ*μ.real A := by
    rw [he]
    apply (measureReal_iUnion_fintype_le _).trans
    calc
      _ ≤ ∑ _ : V, δ*μ.real A := Finset.sum_le_sum fun v _ ↦ hb v
      _ = _ := by simp [mul_assoc]
  have hi := measureReal_inter_add_sdiff (μ := μ) (s := A) (MeasurableSet.iInter hE)
  apply (le_div_iff₀ hA).mpr
  nlinarith

end
end MindFormal.AstraCarried
