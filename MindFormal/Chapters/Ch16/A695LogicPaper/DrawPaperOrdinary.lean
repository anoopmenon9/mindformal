import MindFormal.Chapters.Ch16.A695LogicPaper.DrawOrdinaryNative
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawVisible
import MindFormal.Run.A695LogicPaper.DrawReceived

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory A595Paper Logic.L82.Paper
open scoped NNReal

variable {Γ Ω : Type*} [Fintype Γ] [MeasurableSpace Ω]
  (P : EnvelopeParameters (viewCount Γ)) (σs : ℝ) (hs : P.parameters.σ ≤ σs)
  (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ+4)))
  (complete : CompletedEquationGround ground) (H : ℝ≥0)
  (v : Fin (viewCount Γ+4) → PageFamily.Values)
  (initial : Tape Γ) (draw : View Γ) (bit : Bool → Γ)
  (start : Command Γ) (table : View Γ → Command Γ)

local notation "E" => drawExperiment P σs hs ground complete H v initial draw bit start table
local notation "paper" => receivedPaper (E) initial (drawDecode bit start table)

/-- An ordinary interpreter step on the actual paper following any earlier
native prefix, including a Draw. The paper and complete entering state are
carried, with no reset of any learning, value, pulse, or relation coordinate. -/
theorem paper_ordinary_bound {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hH : ∀ᵐ ω ∂ground.μ,τ ω+1 ≤ H)
    (k : Ω → ℕ) (previous : Ω → Fin (viewCount Γ+4))
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hentry : ∀ᵐ ω ∂ground.μ,ω ∈ A →
      Entry (viewCount Γ) P ((E).supportHistory ω) (τ ω))
    (hevent : ∀ᵐ ω ∂ground.μ,ω ∈ A →
      ((((E).supportHistory ω).native H false).search (k ω)).event=
        some ((τ ω : ℝ),previous ω))
    (hview : ∀ᵐ ω ∂ground.μ,ω ∈ A → (paper ω (k ω)).view≠draw) :
    ground.μ.real (A ∩ {ω | ¬ ordinaryExit (viewCount Γ) P (E) τ k
      (fun ω ↦ viewPort (paper ω (k ω)).view) ω}) ≤
      ordinaryPrice (viewCount Γ) P.K P.parameters.σ*ground.μ.real A ∧
    (∀ ω : Ω,ordinaryExit (viewCount Γ) P (E) τ k
      (fun ω ↦ viewPort (paper ω (k ω)).view) ω →
      paper ω (k ω+1)=(paper ω (k ω)).apply (table (paper ω (k ω)).view)) := by
  refine ⟨?_,?_⟩
  · apply conditional_native_ordinary (viewCount Γ) P hs (E) rfl hτ hH
      k previous _ hA hentry hevent
    · filter_upwards [physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData,hH]
        with ω hg hh hω t ht
      apply draw_input_code P σs hs ground complete H v initial draw bit start table ω hg
      exact ⟨by linarith [(τ ω).coe_nonneg,ht.1],by
        have hhr : (τ ω : ℝ)+1 ≤ H := by exact_mod_cast hh
        linarith [ht.2]⟩
    · filter_upwards [physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData,
        hH,hevent,hview] with ω hg hh he hv hω
      exact ordinary_display_after_act P σs hs ground complete H v initial draw bit start table
        ω hg (τ ω).coe_nonneg (by exact_mod_cast hh) (k ω) (previous ω) (he hω) (hv hω)
  · intro ω he
    have hp := native_paper_step (((E).supportHistory ω).native H false)
      initial (drawDecode bit start table) (k ω) ((τ ω : ℝ)+1)
      (viewPort (paper ω (k ω)).view)
      (by simpa only [drawExperiment] using he.2.1)
    change historyState initial (drawDecode bit start table)
      (nativePrefixHistory (((E).supportHistory ω).native H false) (k ω+1+1))=_
    rw [show k ω+1+1=k ω+2 by omega,hp]
    change (paper ω (k ω)).apply (drawDecode bit start table
      (viewPort (paper ω (k ω)).view))=_
    rw [drawDecode_viewPort]

end
end MindFormal.A695LogicPaper.PrivatePaper
