import MindFormal.Chapters.Ch16.A695LogicPaper.DrawGeneralAE
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawVisible
import MindFormal.Run.A695LogicPaper.DrawReceived

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory A595Paper Logic.L82.Paper
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Γ Ω : Type*} [Fintype Γ] [MeasurableSpace Ω]

/-- A raw implementation certificate for a paper run. These are primitive
coefficients and strict-past world readings, not future winners, successful
blocks or random values. Noise away from the coded windows is unrestricted. -/
structure ProgramCoefficients (P : EnvelopeParameters (viewCount Γ)) (σs : ℝ)
    (E : StateExperiment Ω (viewCount Γ+4) 2 Unit Unit (PageFamily.Coord (viewCount Γ+4)))
    (initial : Tape Γ) (draw : View Γ) (bit : Bool → Γ)
    (start : Command Γ) (table : View Γ → Command Γ) : Prop where
  data : ∀ ω,(E.supportHistory ω).data=P.parameters.mind.drift
  reads : ∀ ω,(E.supportHistory ω).reads=P.parameters.mind.reads
  pause : ∀ ω,(E.supportHistory ω).pause=P.parameters.mind.pause
  read : ∀ ω,E.own.data.toPhysicalNoiseData.Good ω →
    ∀ t,t∈Icc (0 : ℝ) E.horizon → ∀ h : FiniteActionHistory (Fin (viewCount Γ+4)),
      (E.supportHistory ω).read t h=observation (drawPattern draw) (paperBackground Γ)
        (historyState initial (drawDecode bit start table) h)
  drawCaps : ∀ ω,E.own.data.toPhysicalNoiseData.Good ω → ∀ s : ℝ≥0,
    (E.supportHistory ω).input s=sensoryCode (viewCount Γ) ({1,2} : Finset _) → ∀ d,
      ∑ j,(E.ownLoading ω s (pricedRows (viewCount Γ) d) j)^2≤
        (modeCap (viewCount Γ) P.parameters.σ σs true d)^2
  ordinaryCaps : ∀ ω,E.own.data.toPhysicalNoiseData.Good ω → ∀ s : ℝ≥0,
    ∀ c : Fin (viewCount Γ+4),
      (E.supportHistory ω).input s=sensoryCode (viewCount Γ) {c} → ∀ d,
        ∑ j,(E.ownLoading ω s (pricedRows (viewCount Γ) d) j)^2≤
          (modeCap (viewCount Γ) P.parameters.σ σs false d)^2
  private₂ : ∀ ω,E.own.data.toPhysicalNoiseData.Good ω → ∀ s : ℝ≥0,
    (E.supportHistory ω).input s=sensoryCode (viewCount Γ) ({1,2} : Finset _) → ∀ d,
      E.ownLoading ω s (.inr (.inl 2)) d=if d=activitySource 2 then σs else 0
  private₁ : ∀ ω,E.own.data.toPhysicalNoiseData.Good ω → ∀ s : ℝ≥0,
    (E.supportHistory ω).input s=sensoryCode (viewCount Γ) ({1,2} : Finset _) → ∀ d,
      E.ownLoading ω s (.inr (.inl 1)) d=if d=activitySource 1 then σs else 0

variable (P : EnvelopeParameters (viewCount Γ)) (σs : ℝ)
  (E : StateExperiment Ω (viewCount Γ+4) 2 Unit Unit (PageFamily.Coord (viewCount Γ+4)))
  (initial : Tape Γ) (draw : View Γ) (bit : Bool → Γ)
  (start : Command Γ) (table : View Γ → Command Γ)
  (C : ProgramCoefficients P σs E initial draw bit start table)

include C in
theorem program_input_code (ω : Ω) (hg : E.own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Icc 0 (E.horizon : ℝ)) :
    ∃ fg : Finset (Fin (viewCount Γ+4)),1≤fg.card ∧ fg.card≤2 ∧
      (E.supportHistory ω).input t=sensoryCode (viewCount Γ) fg := by
  rw [input_native_history _ E.horizon t ht,C.read ω hg t ht,draw_observation_code]
  exact ⟨_,(draw_foreground_card _ _).1,(draw_foreground_card _ _).2,rfl⟩

include C in
theorem program_display_after_act (ω : Ω) (hg : E.own.data.toPhysicalNoiseData.Good ω)
    {a : ℝ} (ha : 0≤a) (hH : a+1≤E.horizon) (k : ℕ)
    (previous : Fin (viewCount Γ+4))
    (hevent : (((E.supportHistory ω).native E.horizon false).search k).event=some (a,previous)) :
    ∀ t ∈ Ioc (0 : ℝ) 1,(E.supportHistory ω).input (a+t)=
      sensoryCode (viewCount Γ) (drawForeground draw
        (receivedPaper E initial (drawDecode bit start table) ω k).view) := by
  intro t ht
  have htime : a+t ∈ Icc (0 : ℝ) E.horizon := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hp : (E.supportHistory ω).pause false=1 := by rw [C.pause ω];rfl
  rw [input_after_act (E.supportHistory ω) E.horizon k a (a+t) previous htime hevent
    (by linarith [ht.1]) (by rw [hp];linarith [ht.2]),C.read ω hg (a+t) htime,draw_observation_code]
  rfl

end
end MindFormal.A695LogicPaper.PrivatePaper
