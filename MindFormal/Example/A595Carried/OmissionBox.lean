import MindFormal.Example.A595Carried.OmissionValues
import MindFormal.Example.A595Carried.OmissionCap
import MindFormal.Run.A595Carried.GlobalComparison

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem reference_norm {N : ℕ} (P : Parameters) (D : Display N) {t : ℝ} (ht : 0 ≤ t)
    (hw : ∀ i j, |mindRelation ((reference P D).state t) i j| ≤ 1) :
    ‖(reference P D).state t‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ)≤1)).mpr
  intro c
  rw [Real.norm_eq_abs]
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
  · exact hw i j
  · change |mindActivity ((reference P D).state t) i| ≤ 1
    rw [abs_of_nonneg ((reference_caps P D t ht).1 i).1]
    nlinarith [((reference_caps P D t ht).1 i).2,sq_nonneg P.m]
  · have hb : b=0 := Fin.eq_zero b
    subst b
    cases a
    change |mindValue ((reference P D).state t) i 0 ()| ≤ 1
    rw [reference_values_zero P D ht i,abs_zero]
    norm_num
  · cases l
    change |mindTrace ((reference P D).state t) i ()| ≤ 1
    rw [abs_of_nonneg ((reference_caps P D t ht).2 i).1]
    exact ((reference_caps P D t ht).2 i).2

def Parameters.withAwareness (P : Parameters) (α : ℝ) (hα : 0 ≤ α) : Parameters :=
  {P with α := α,α_nonneg := hα}

/-- The two native races are already excluded by the ceiling in each
complete solution. Changing awareness therefore leaves the whole finite
reference unchanged, including the learned row and vector values. -/
theorem awareness_reference {N : ℕ} (P : Parameters) (D : Display N)
    (α : ℝ) (hα : 0 ≤ α) (H : ℝ≥0) (hH : 0 < H)
    (hsmall : (N + 1) * (4 * P.m * H) ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) H,
      (reference (P.withAwareness α hα) D).state t=(reference P D).state t := by
  let Q := P.withAwareness α hα
  let G := reference Q D
  let R := reference P D
  have hK : 4*P.m*H ≤ 1 := by
    have hm := P.m_pos
    have hHp : (0 : ℝ)<H := hH
    have hN := Nat.cast_nonneg N (α := ℝ)
    nlinarith
  have hg := reference_relation_cap Q D H hH hsmall
  have hr := reference_relation_cap P D H hH hsmall
  have hbox (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) : ‖G.state t‖ ≤ 1 ∧ ‖R.state t‖ ≤ 1 :=
    ⟨reference_norm Q D ht.1 (fun i j ↦ (hg t ht i j).le.trans hK),
      reference_norm P D ht.1 (fun i j ↦ (hr t ht i j).le.trans hK)⟩
  have he := global_comparison G R rfl
    (by rw [reference_initial,reference_initial]) rfl H (U := 1) (S := 1) (b := 0)
    (by norm_num) (by norm_num) le_rfl
    (fun t ht ↦ by
      rw [reference_input Q D ht.1]
      exact ⟨fun i ↦ (D.bounds t i).1,D.program.bounded (t,emptyHistory _)⟩)
    (fun t ht i ↦ by rw [reference_pulse Q D t ht.1]; simp)
    (fun t ht ↦ by rw [reference_input Q D ht.1,reference_input P D ht.1])
    (fun t ht ↦ by rw [reference_pulse Q D t ht.1,reference_pulse P D t ht.1])
    hbox (fun _ _ ↦ by change ‖(0 : State N)‖ ≤ 0; simp)
  intro t ht
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa only [mul_zero,zero_mul] using he t ht) (norm_nonneg _)

end
end MindFormal.A595Carried.Omission
