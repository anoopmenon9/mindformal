import MindFormal.Chapters.Ch16.A695LogicPaper.DrawFamily
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawScores

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory A595Paper Logic.L82.Paper
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Γ Ω : Type*} [Fintype Γ] [MeasurableSpace Ω]
  (P : EnvelopeParameters (viewCount Γ)) (σs : ℝ) (hs : P.parameters.σ ≤ σs)
  (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ+4)))
  (complete : CompletedEquationGround ground) (H : ℝ≥0)
  (v : Fin (viewCount Γ+4) → PageFamily.Values)
  (initial : Tape Γ) (draw : View Γ) (bit : Bool → Γ)
  (start : Command Γ) (table : View Γ → Command Γ)

local notation "E" => drawExperiment P σs hs ground complete H v initial draw bit start table

/-- A Draw invocation is the actual visible paper after the preceding V
command. The strict-past world keeps exactly that display until its next
unit release. No bit or random integer is supplied by the world. -/
theorem draw_display_after_act (ω : Ω)
    (hg : (E).own.data.toPhysicalNoiseData.Good ω)
    {a : ℝ} (ha : 0 ≤ a) (hH : a+1 ≤ H) (k : ℕ)
    (previous : Fin (viewCount Γ+4))
    (hevent : ((((E).supportHistory ω).native H false).search k).event=some (a,previous))
    (hview : (historyState initial (drawDecode bit start table)
      (nativePrefixHistory (((E).supportHistory ω).native H false) (k+1))).view=draw) :
    ∀ t ∈ Ioc (0 : ℝ) 1,((E).supportHistory ω).input (a+t)=
      sensoryCode (viewCount Γ) ({1,2} : Finset (Fin (viewCount Γ+4))) := by
  intro t ht
  have htime : a+t ∈ Icc (0 : ℝ) H := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  rw [input_after_act ((E).supportHistory ω) H k a (a+t) previous htime hevent
    (by linarith [ht.1]) (by change a+t ≤ a+1; linarith [ht.2]),
    draw_read P σs hs ground complete H v initial draw bit start table ω hg,
    draw_observation_code,hview]
  simp only [drawForeground,ite_true]

/-- The world's literal reception of the selected actual native port
writes the chosen bit at the current head. This is a visible command mark,
not a neural read or a world-generated random answer. -/
theorem actual_draw_mark (s : Tape Γ) (b : Bool) :
    (receive (drawDecode bit start table) s
      (.inl (drawPort (n := viewCount Γ) b))).cells (s.head+offset 1)=bit b := by
  exact literal_draw_write bit start table s b

theorem ordinary_decode_after_write (s : Tape Γ) (b : Bool) :
    drawDecode bit start table
      (viewPort (s.apply (.write 1 (bit b))).view)=
      table (s.apply (.write 1 (bit b))).view :=
  drawDecode_viewPort bit start table _

theorem ordinary_display_after_act (ω : Ω)
    (hg : (E).own.data.toPhysicalNoiseData.Good ω)
    {a : ℝ} (ha : 0 ≤ a) (hH : a+1 ≤ H) (k : ℕ)
    (previous : Fin (viewCount Γ+4))
    (hevent : ((((E).supportHistory ω).native H false).search k).event=some (a,previous))
    (hview : (historyState initial (drawDecode bit start table)
      (nativePrefixHistory (((E).supportHistory ω).native H false) (k+1))).view≠draw) :
    ∀ t ∈ Ioc (0 : ℝ) 1,((E).supportHistory ω).input (a+t)=
      sensoryCode (viewCount Γ) {(viewPort
        (historyState initial (drawDecode bit start table)
          (nativePrefixHistory (((E).supportHistory ω).native H false) (k+1))).view)} := by
  intro t ht
  have htime : a+t ∈ Icc (0 : ℝ) H := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  rw [input_after_act ((E).supportHistory ω) H k a (a+t) previous htime hevent
    (by linarith [ht.1]) (by change a+t ≤ a+1; linarith [ht.2]),
    draw_read P σs hs ground complete H v initial draw bit start table ω hg,
    draw_observation_code]
  simp only [drawForeground,hview,ite_false]

end
end MindFormal.A695LogicPaper.PrivatePaper
