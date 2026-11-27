import MindFormal.Example.A695LearningValue.NeutralFocusRecords
import MindFormal.Example.A695LearningValue.NeutralCredit
import MindFormal.Run.RetellingSeparation.PhysicalPermutation

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Neutral
noncomputable section
open Set MeasureTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Strict positive preparations commute with exchanging the contents,
including both relation indices. Fixed IV priority never sees a tie. -/
theorem swapped_state (eps : ℝ) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1) (hapos : 0 < a)
    {t : ℝ} (ht : 0 ≤ t) :
    (R eps 1 a).state t = ContentPermutation.state (Equiv.swap 0 1) ((R eps 0 a).state t) := by
  let H : ℝ≥0 := ⟨t,ht⟩
  let D := (R eps 0 a).toFinite H
  let E := (R eps 1 a).toFinite H
  let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have hzero : a = 0 → (1 : Fin 2) = 0 := fun hz ↦
    False.elim ((ne_of_gt hapos) hz)
  have hs : E.start.val = ContentPermutation.state e D.start.val := by
    change (initial 1 a).val = ContentPermutation.state e (initial 0 a).val
    funext c
    rcases c with w | (i | (b | r))
    · rfl
    · fin_cases i <;>
        simp [initial,ContentPermutation.state,ContentPermutation.coord,e]
    · rfl
    · rfl
  have hq (s : ℝ) (hs : s ∈ Icc 0 (H : ℝ)) (i : Fin 2) :
      historyPulse (E.pause true) (E.coupledHistory true).val s i =
        historyPulse (D.pause true) (D.coupledHistory true).val s (e i) := by
    change historyPulse ((R eps 1 a).pause true)
      (((R eps 1 a).toFinite H).coupledHistory true).val s i =
        historyPulse ((R eps 0 a).pause true)
          (((R eps 0 a).toFinite H).coupledHistory true).val s (e i)
    rw [← physicalGlobal_pulse_eq (R eps 1 a) H s hs i,
      ← physicalGlobal_pulse_eq (R eps 0 a) H s hs (e i),
      pulse_held eps 1 a ha hzero hs.1,
      pulse_held eps 0 a ha (fun _ ↦ rfl) hs.1]
    fin_cases i <;> simp [e]
  have hf := RetellingSeparation.permuted_candidate_fixed D E
    D.coupledHistory E.coupledHistory e rfl hs
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) hq (fun _ _ ↦ rfl)
  have he := physical_candidate_response E
    (ContentPermutation.candidate D D.coupledHistory e) E.coupledHistory hf
  have hh := congrArg (fun p ↦ (p (⟨t,ht,le_rfl⟩ : HorizonTime (H : ℝ))).val) he
  have hD : (R eps 0 a).state t = D.response D.coupledHistory ⟨t,ht,le_rfl⟩ := by
    rw [physicalGlobal_state_eq (R eps 0 a) H t ⟨ht,le_rfl⟩]
    exact Set.IccExtend_val H.coe_nonneg _ ⟨t,ht,le_rfl⟩
  have hE : (R eps 1 a).state t = E.response E.coupledHistory ⟨t,ht,le_rfl⟩ := by
    rw [physicalGlobal_state_eq (R eps 1 a) H t ⟨ht,le_rfl⟩]
    exact Set.IccExtend_val H.coe_nonneg _ ⟨t,ht,le_rfl⟩
  rw [hD,hE]
  exact hh.symm

theorem swapped_value (eps : ℝ) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1) (hapos : 0 < a)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) :
    v eps 1 a i t = v eps 0 a ((Equiv.swap 0 1) i) t := by
  exact congrArg (fun z ↦ mindValue z i 0 ()) (swapped_state eps a ha hapos ht)

theorem swapped_contrast (eps : ℝ) (a : ℝ≥0) (ha : (a : ℝ) ≤ 1) (hapos : 0 < a)
    {t : ℝ} (ht : 0 ≤ t) :
    contrast eps 1 0 a t = contrast eps 0 1 a t := by
  simp only [contrast,swapped_value eps a ha hapos ht,Equiv.swap_apply_left,
    Equiv.swap_apply_right]

end
end MindFormal.A695LearningValue.Neutral
