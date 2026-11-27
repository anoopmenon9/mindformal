import MindFormal.Example.A617Judgment.SupportTrainingBounds
import MindFormal.Example.PageReductions.FlatQuiet
import MindFormal.Run.A617Judgment.TraceConvolution
import MindFormal.Tools.A617Judgment.EpisodeFilters
import MindFormal.Example.PageReductions.ScalarConvolution
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning.Parameters
noncomputable section
open Set MeasureTheory Episodes
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Parameters d) (B : EquationGround Ω (Coord d)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld P.mind B) (ω : Ω)
local notation "G" => StateExperiment.supportHistory (P.experimentWorld B hB H W) ω

theorem activity_trace_caps {t b X : ℝ} (hb : 0 ≤ b)
    (hX : 1 - P.activity.g + 2 * b ≤ X)
    (hnoise : ∀ s ∈ Icc 0 t, ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ s ∈ Icc 0 t, ∀ i,
      (0 ≤ mindActivity ((G).state s) i ∧ mindActivity ((G).state s) i ≤ X) ∧
      (0 ≤ mindTrace ((G).state s) i () ∧ mindTrace ((G).state s) i () ≤ X) := by
  have hstart : (G).state 0=0 := by rw [physicalGlobal_state_zero]; rfl
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have hx : ∀ s ∈ Icc 0 t, ∀ i, mindActivity ((G).state s) i ≤ X := by
    intro s hs i
    have hn := (G).activity_near_targetConv i (fun r hr ↦ hnoise r hr i) s hs
    have hc := (G).targetConv_le i hs.1
    change (G).targetConv i s ≤ max (mindActivity ((G).state 0) i) (1-P.activity.g) at hc
    rw [hstart,show mindActivity (0 : MindState (Port d) 2 Unit Unit) i=0 from rfl,
      max_eq_right (by linarith [P.activity.g_lt_one] : (0 : ℝ) ≤ 1-P.activity.g)] at hc
    linarith [(abs_le.mp hn).2]
  intro s hs i
  exact ⟨⟨((G).realPath s).property.1 i,hx s hs i⟩,
    ⟨((G).realPath s).property.2 i (), (G).trace_le hs.1 le_rfl
      (fun j l ↦ by rw [hstart]; exact hX0)
      (fun r hr ↦ hx r ⟨hr.1,hr.2.trans hs.2⟩) i ()⟩⟩

/-- Only focus is quiet. The common action read retains the second value
element, and training actions are not artificially suppressed. -/
theorem quiet_focus {t b X : ℝ} (hb : 0 ≤ b)
    (hX : 1 - P.activity.g + 2 * b ≤ X) (hatt : X < P.attention)
    (hnoise : ∀ s ∈ Icc 0 t, ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ s ∈ Icc 0 t, ∀ k, (((G).native s true).search k).event=none := by
  have hc := P.activity_trace_caps B hB H W ω hb hX hnoise
  intro s hs
  apply native_schedule_quiet
  intro r hr _ i
  have hx := (hc r ⟨hr.1,hr.2.trans hs.2⟩ i).1.2
  change min (_-0) (mindActivity ((G).state r) i-P.attention)<0
  exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

theorem quiet_pulse {t b X : ℝ} (hb : 0 ≤ b)
    (hX : 1 - P.activity.g + 2 * b ≤ X) (hatt : X < P.attention)
    (hnoise : ∀ s ∈ Icc 0 t, ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ s ∈ Icc 0 t, (G).pulse s=0 := by
  have he := P.quiet_focus B hB H W ω hb hX hatt hnoise
  intro s hs
  exact native_schedule_quiet_pulse ((G).native s true) (he s hs) s

end
end MindFormal.A617Judgment.SupportLearning.Parameters
