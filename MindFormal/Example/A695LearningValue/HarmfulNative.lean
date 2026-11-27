import MindFormal.Example.A695LearningValue.HarmfulValues
import MindFormal.Run.RetellingSeparation.NativeRelease
import MindFormal.Run.A695LearningValue.PulseWindow

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Harmful
noncomputable section
open Set MeasureTheory RetellingSeparation
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def turn (m : ℕ) : Fin 3 := ⟨m%2,(Nat.mod_lt _ (by norm_num)).trans (by norm_num)⟩

theorem native_focus_slot (eps : ℝ) (ρ : SmallPause) (H : ℝ≥0) (m : ℕ) (hm : m < 3)
    (hmH : (m : ℝ) * (ρ : ℝ) ≤ H) :
    (((R eps ρ).native H true).search m).event=some ((m:ℝ)*(ρ:ℝ),turn m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    let S := (R eps ρ).native H true
    have hprev (k : ℕ) (hk : k < m) :
        (S.search k).event=some ((k : ℝ) * (ρ : ℝ),turn k) := by
      apply ih k hk (hk.trans hm)
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le : (k:ℝ) ≤ m)
        ρ.property.1.le).trans hmH
    have hrel : S.release m=(m:ℝ)*(ρ:ℝ) := by
      cases m with
      | zero => simpa using S.initial_release
      | succ k =>
        rw [S.next_release k _ _ (hprev k (Nat.lt_succ_self k))]
        change (k : ℝ) * (ρ : ℝ)+(ρ:ℝ)=((k+1:ℕ):ℝ)*(ρ:ℝ)
        push_cast
        ring
    let l : Fin 4 := ⟨m,by omega⟩
    have hm2 : (m:ℝ) ≤ 2 := by exact_mod_cast (show m≤2 by omega)
    have ht : 0 ≤ (m:ℝ)*(ρ:ℝ) := mul_nonneg (Nat.cast_nonneg m) ρ.property.1.le
    have ht1 : (m:ℝ)*(ρ:ℝ) ≤ 3 * (ρ : ℝ) := by nlinarith [ρ.property.1]
    have hwin : (R eps ρ).reads.scores true ((R eps ρ).realPath ((m:ℝ)*(ρ:ℝ)))
        (turn m)=-3*(m:ℝ)+1 := by
      have hh := score_at_release eps ρ l (turn m)
      simpa [HoldingClock.score,HoldingClock.bonus,hm,turn,choose,l] using hh
    have hq : 0 ≤ (R eps ρ).reads.guards true
        ((R eps ρ).realPath ((m:ℝ)*(ρ:ℝ))) (turn m) := by
      rw [guard_formula,hwin]
      apply le_min
      · linarith [(early_lower eps ρ (turn m) ht ht1).1]
      · linarith
    apply event_at_release (S.search m) hrel hmH (turn m) hq
    intro j hj _
    have hr : (R eps ρ).reads.scores true ((R eps ρ).realPath ((m:ℝ)*(ρ:ℝ))) j =
        -3*(m:ℝ) := by
      have hh := score_at_release eps ρ l j
      have hj' : j ≠ choose l := hj
      simpa [HoldingClock.score,HoldingClock.bonus,hj',l] using hh
    change (R eps ρ).reads.scores true ((R eps ρ).realPath ((m:ℝ)*(ρ:ℝ))) j <
      (R eps ρ).reads.scores true ((R eps ρ).realPath ((m:ℝ)*(ρ:ℝ))) (turn m)
    linarith

theorem final_score (eps : ℝ) (ρ : SmallPause) (i : Fin 3) :
    (R eps ρ).reads.scores true ((R eps ρ).realPath (3 * (ρ : ℝ))) i = -9 := by
  have hh := score_at_release eps ρ (3 : Fin 4) i
  norm_num [HoldingClock.score,HoldingClock.bonus] at hh
  exact hh

theorem native_focus_record (eps : ℝ) (ρ : SmallPause) (H : ℝ≥0)
    (hH : (H : ℝ) ≤ 3 * (ρ : ℝ)) (m : ℕ) :
    (((R eps ρ).native H true).search m).event =
      if m<3 ∧ (m:ℝ)*(ρ:ℝ) ≤ H then some ((m:ℝ)*(ρ:ℝ),turn m) else none := by
  by_cases hm : m<3 ∧ (m:ℝ)*(ρ:ℝ) ≤ H
  · rw [ite_eq_left hm]
    exact native_focus_slot eps ρ H m hm.1 hm.2
  rw [ite_eq_right hm]
  cases he : (((R eps ρ).native H true).search m).event with
  | none => rfl
  | some z =>
    have hl := native_event_time_lower ((R eps ρ).native H true) m z.1 z.2 he
    change (m:ℝ)*(ρ:ℝ) ≤ z.1 at hl
    have ha := (((R eps ρ).native H true).search m).attained z.1 z.2 he
    by_cases hm3 : m<3
    · exact False.elim (hm ⟨hm3,hl.trans ha.2.1⟩)
    have hmreal : (3:ℝ) ≤ m := by exact_mod_cast (not_lt.mp hm3)
    have hmρ := mul_le_mul_of_nonneg_right hmreal ρ.property.1.le
    have hz : z.1=3 * (ρ : ℝ) := by linarith [ha.2.1]
    have hq := ha.2.2
    rw [hz,guard_formula,final_score] at hq
    exact False.elim (by have hh := (le_min_iff.mp hq).2; linarith)

/-- Each of the three native visits gives its exact half-open pulse,
including all rivals and the otherwise supported associate. -/
theorem pulse_slot (eps : ℝ) (ρ : SmallPause) (k : ℕ) (hk : k < 3) {t : ℝ}
    (ht : (k : ℝ) * (ρ : ℝ) ≤ t) (ht1 : t < ((k : ℝ) + 1) * (ρ : ℝ)) (i : Fin 3) :
    (R eps ρ).pulse t i=if i=turn k then 1 else 0 := by
  let H : ℝ≥0 := ⟨3 * (ρ : ℝ),by linarith [ρ.property.1]⟩
  have hkH : (k : ℝ) * (ρ : ℝ) ≤ H :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) ρ.property.1.le
  have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg _) ρ.property.1.le).trans ht
  have htH : t ≤ H := by
    have hkr : (k:ℝ)+1 ≤ 3 := by exact_mod_cast hk
    have hm := mul_le_mul_of_nonneg_right hkr ρ.property.1.le
    exact ht1.le.trans hm
  rw [physicalGlobal_native_focus_field (R eps ρ) H t ⟨ht0,htH⟩ i]
  exact native_pulse_at_event _ (native_focus_slot eps ρ H k hk hkH) ht (by
    change t<(k : ℝ) * (ρ : ℝ)+(ρ:ℝ)
    nlinarith) i

end
end MindFormal.A695LearningValue.Harmful
