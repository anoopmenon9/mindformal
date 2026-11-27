import MindFormal.Run.A617Settling.ClosedRecord
import MindFormal.Tools.BrownianStrongMarkov
set_option linter.style.header false

/-! Finite censoring of a slot in an adapted consistent record is an
original stopping time. Absence reaches the deadline, never a fake hit. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def historyCut (h : FiniteActionHistory (Fin 1)) (j : ℕ) (H : ℝ≥0) : ℝ≥0 :=
  if SlotFull (h.val j) then min (h.val j).1.toNNReal H else H

theorem historyCut_le (h : FiniteActionHistory (Fin 1)) (j : ℕ) (H : ℝ≥0) :
    historyCut h j H ≤ H := by
  unfold historyCut
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

theorem historyCut_stopping {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 mΩ) (h : ℝ≥0 → Ω → FiniteActionHistory (Fin 1))
    (hm : ∀ H, Measurable[ℱ H] (h H))
    (hp : ∀ S H, S ≤ H → ∀ ω, h S ω = censorHistory S (h H ω))
    (H : ℝ≥0) (j : ℕ) :
    IsStoppingTime ℱ (fun ω ↦ (historyCut (h H ω) j H : WithTop ℝ≥0)) := by
  intro t
  by_cases hHt : H ≤ t
  · have he : {ω | (historyCut (h H ω) j H : WithTop ℝ≥0) ≤ t} = univ := by
      ext ω
      simp only [mem_ofPred_eq,mem_univ,iff_true]
      exact WithTop.coe_le_coe.mpr ((historyCut_le _ _ _).trans hHt)
    rw [he]
    exact MeasurableSet.univ
  · have htH : t ≤ H := (lt_of_not_ge hHt).le
    have he : {ω | (historyCut (h H ω) j H : WithTop ℝ≥0) ≤ t} =
        {ω | SlotFull ((h t ω).val j)} := by
      ext ω
      change (historyCut (h H ω) j H : WithTop ℝ≥0) ≤ t ↔ SlotFull ((h t ω).val j)
      rw [hp t H htH ω]
      rw [GroupsWorld.full_censorHistory_iff]
      simp only [historyCut,slotTime,WithTop.coe_le_coe]
      by_cases hf : SlotFull ((h H ω).val j)
      · simp only [hf,ite_true,true_and,min_le_iff]
        exact or_iff_left hHt
      · simp only [hf,ite_false,false_and]
        exact iff_false_intro hHt
    rw [he]
    exact measurableSet_slotFull ((measurable_pi_apply j).comp
      (measurable_subtype_coe.comp (hm t)))

end
end MindFormal.A617Settling
