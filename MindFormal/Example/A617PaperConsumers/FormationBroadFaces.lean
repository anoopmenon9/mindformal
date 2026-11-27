import MindFormal.Example.A617PaperConsumers.FormationBox

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

abbrev BroadFace := (Fin 6 × Fin 6) ⊕ ((Fin 6 × Fin 6) ⊕ ((Fin 6 × Fin 6) ⊕ Fin 6))

def broadValue (P : PhysicalGlobalData 6 2 Unit Unit) (r : ℝ) : BroadFace → ℝ
  | .inl ij => P.W r ij.1 ij.2
  | .inr (.inl ij) => -P.W r ij.1 ij.2
  | .inr (.inr (.inl ij)) => if 2 ≤ ij.1.val then P.W r ij.1 ij.2 else 0
  | .inr (.inr (.inr i)) => if 2 ≤ i.val then P.x r i else 0

def broadCap : BroadFace → ℝ
  | .inl _ => 401 / 100
  | .inr (.inl _) => 401 / 100
  | .inr (.inr (.inl _)) => 1 / 10 ^ 6
  | .inr (.inr (.inr _)) => 1 / 100

theorem BroadBox.faces {P : PhysicalGlobalData 6 2 Unit Unit} {t : ℝ}
    (R : BroadBox P t) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) t) (c : BroadFace) :
    broadValue P r c ≤ broadCap c := by
  rcases c with ⟨i, j⟩ | (⟨i, j⟩ | (⟨i, j⟩ | i))
  · exact (le_abs_self _).trans (R.absW r hr i j)
  · change -P.W r i j ≤ 401 / 100
    linarith only [R.lower r hr i j]
  · change (if 2 ≤ i.val then P.W r i j else 0) ≤ 1 / 10 ^ 6
    split_ifs with hi
    · exact R.outsideW r hr i hi j
    · norm_num
  · change (if 2 ≤ i.val then P.x r i else 0) ≤ 1 / 100
    split_ifs with hi
    · exact R.quiet r hr i hi
    · norm_num

theorem broad_box_of_faces {P : PhysicalGlobalData 6 2 Unit Unit} {t : ℝ≥0}
    (h : ∀ s ≤ t, ∀ c, broadValue P s c ≤ broadCap c) : BroadBox P t := by
  have h_at {r : ℝ} (hr : r ∈ Icc (0 : ℝ) t) (c : BroadFace) :
      broadValue P r c ≤ broadCap c := by
    have hh := h r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2) c
    rwa [Real.coe_toNNReal _ hr.1] at hh
  refine ⟨?_, ?_, ?_⟩
  · intro r hr i j
    have hu := h_at hr (.inl (i, j))
    have hl := h_at hr (.inr (.inl (i, j)))
    exact abs_le.mpr ⟨by change -P.W r i j ≤ 401 / 100 at hl; linarith only [hl], hu⟩
  · intro r hr i hi j
    have hh := h_at hr (.inr (.inr (.inl (i, j))))
    simpa only [broadValue, broadCap, hi, ite_true] using hh
  · intro r hr i hi
    have hh := h_at hr (.inr (.inr (.inr i)))
    simpa only [broadValue, broadCap, hi, ite_true] using hh

theorem broadValue_continuous (P : PhysicalGlobalData 6 2 Unit Unit) (c : BroadFace) :
    Continuous (fun r : ℝ ↦ broadValue P r c) := by
  rcases c with ⟨i, j⟩ | (⟨i, j⟩ | (⟨i, j⟩ | i))
  · unfold broadValue PhysicalGlobalData.W mindRelation
    fun_prop
  · unfold broadValue PhysicalGlobalData.W mindRelation
    fun_prop
  · by_cases hi : 2 ≤ i.val
    · simp only [broadValue, hi, ite_true]
      unfold PhysicalGlobalData.W mindRelation
      fun_prop
    · simp only [broadValue, hi, ite_false]
      fun_prop
  · by_cases hi : 2 ≤ i.val
    · simp only [broadValue, hi, ite_true]
      unfold PhysicalGlobalData.x mindActivity
      fun_prop
    · simp only [broadValue, hi, ite_false]
      fun_prop

end
end MindFormal.A617PaperConsumers.Formation
