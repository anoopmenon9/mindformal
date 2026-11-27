import MindFormal.Chapters.Ch03.InspectionTiming.Native
import MindFormal.Example.InspectionTiming.FocusBounds

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Native IV fires in the printed windows, while V is still unqualified.
No externally assigned pulse or stopped attention mechanism is used. -/
namespace MindFormal.InspectionTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal

def focusLower (sequential : Bool) : ℝ := if sequential then 1/10 else 27/100
def focusUpper (sequential : Bool) : ℝ := if sequential then 3/25 else 3/10

variable {Ω : Type*} [MeasurableSpace Ω]
variable (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
  (sequential : Bool) (ω : Ω)
local notation "E" => experiment B hB sequential
local notation "G" => StateExperiment.supportHistory (experiment B hB sequential) ω

theorem first_act_after_focus_window (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hnoise : ∀ t : ℝ≥0, t ≤ 2 → ∀ c, |(G).driver t c| < allowance) :
    3/10 < firstActTime G 2 := by
  have hreads : (G).reads = mind.reads := rfl
  cases he : (((G).native 2 false).search 0).event with
  | none => simp [firstActTime,he]; norm_num
  | some p =>
    rw [firstActTime_of_event G 2 he]
    by_contra hn
    have ht := (((G).native 2 false).search 0).attained p.1 p.2 he
    rw [((G).native 2 false).initial_release] at ht
    have hpt : p.1 ∈ Icc 0 (firstActTime G 2) := by
      rw [firstActTime_of_event G 2 he]; exact ⟨ht.1,le_rfl⟩
    have hs := prefix_score B hB sequential ω hω hnoise hpt p.2
    have hg := ht.2.2
    rw [hreads,guard_action] at hg
    split_ifs at hg with hi
    · have hb := reference_early_score sequential ⟨ht.1,not_lt.mp hn⟩ p.2 hi
      rw [hreads] at hs
      have herr : EO < 1/100 := by norm_num [EO,EX,Q,EW,EV,epsilon,allowance]
      linarith [(abs_le.mp hs).2]
    · norm_num at hg

theorem native_focus (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hnoise : ∀ t : ℝ≥0, t ≤ 2 → ∀ c, |(G).driver t c| < allowance) :
    ∃ t i, focusLower sequential < t ∧ t ≤ focusUpper sequential ∧
      (((G).native 2 true).search 0).event = some (t,i) ∧
      (if sequential then i=0 else i.val<3) := by
  let S := (G).native 2 true
  have hreads : (G).reads = mind.reads := rfl
  have ha := first_act_after_focus_window B hB sequential ω hω hnoise
  have hupper : 0 ≤ focusUpper sequential ∧ focusUpper sequential ≤ 3/10 := by
    cases sequential <;> norm_num [focusUpper]
  have hx {t : ℝ} (ht : t ∈ Icc 0 (focusUpper sequential)) (i : Fin 4) :
      |mindActivity ((G).state t) i-reference sequential t i| ≤ EX :=
    prefix_activity B hB sequential ω hω hnoise ⟨ht.1,(ht.2.trans hupper.2).trans ha.le⟩ i
  have hEX : EX < 1/1000 := by norm_num [EX,Q,EW,epsilon,allowance]
  have hqual : 0 ≤ (G).reads.guards true ((G).realPath (focusUpper sequential)) 0 := by
    rw [hreads,guard_focus]
    change 0 ≤ mindActivity ((G).state (focusUpper sequential)) 0-3/100
    have h := hx ⟨hupper.1,le_rfl⟩ 0
    cases sequential
    · have hb := simultaneous_focus_at 0 (by decide)
      dsimp [focusUpper] at h ⊢
      linarith [(abs_le.mp h).1]
    · have hb := sequential_focus_at
      dsimp [focusUpper] at h ⊢
      linarith [(abs_le.mp h).1]
  obtain ⟨t,i,he,htU⟩ := native_qualified_by (S.search 0)
    (by rw [S.initial_release]; exact ⟨hupper.1,hupper.2.trans (by norm_num)⟩) 0 hqual
  have hat := (S.search 0).attained t i he
  rw [S.initial_release] at hat
  have hg := hat.2.2
  rw [hreads,guard_focus] at hg
  change 0 ≤ mindActivity ((G).state t) i-3/100 at hg
  have hxi := hx ⟨hat.1,htU⟩ i
  refine ⟨t,i,?_,htU,he,?_⟩
  · by_contra hn
    have htl := not_lt.mp hn
    cases sequential
    · have hb := simultaneous_focus_before ⟨hat.1,htl⟩ i
      linarith [(abs_le.mp hxi).2]
    · have hb := sequential_focus_before ⟨hat.1,htl⟩ i
      linarith [(abs_le.mp hxi).2]
  · cases sequential
    · change i.val<3
      by_contra hn
      have hi : i=3 := Fin.ext (by omega)
      subst i
      have hb := simultaneous_primary_before ⟨hat.1,htU⟩
      linarith [(abs_le.mp hxi).2]
    · change i=0
      by_contra hn
      have hb := sequential_focus_rivals ⟨hat.1,htU⟩ i hn
      linarith [(abs_le.mp hxi).2]

end
end MindFormal.InspectionTiming
