import MindFormal.Chapters.Ch16.A695LogicPaper.DrawAlmostSure
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawVisible

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory A595Paper Logic.L82.Paper
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Γ Ω : Type*} [Fintype Γ] [mΩ : MeasurableSpace Ω]
  (P : EnvelopeParameters (viewCount Γ)) (σs : ℝ) (hs : P.parameters.σ ≤ σs)
  (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ+4)))
  (complete : CompletedEquationGround ground) (H : ℝ≥0)
  (v : Fin (viewCount Γ+4) → PageFamily.Values)
  (initial : Tape Γ) (draw : View Γ) (bit : Bool → Γ)
  (start : Command Γ) (table : View Γ → Command Γ)

local notation "E" => drawExperiment P σs hs ground complete H v initial draw bit start table

/-- The full conditional Draw operation of the constructed literal paper
experiment. Entering envelope and a visible Draw invocation are the printed
preparation; command production, fairness coupling and exit are conclusions. -/
theorem paper_draw_bound {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hH : ∀ᵐ ω ∂ground.μ,τ ω+1 ≤ H)
    (k : Ω → ℕ) (previous : Ω → Fin (viewCount Γ+4))
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hentry : ∀ᵐ ω ∂ground.μ,ω ∈ A →
      Entry (viewCount Γ) P ((E).supportHistory ω) (τ ω))
    (hevent : ∀ᵐ ω ∂ground.μ,ω ∈ A →
      ((((E).supportHistory ω).native H false).search (k ω)).event=
        some ((τ ω : ℝ),previous ω))
    (hview : ∀ᵐ ω ∂ground.μ,ω ∈ A →
      (historyState initial (drawDecode bit start table)
        (nativePrefixHistory (((E).supportHistory ω).native H false) (k ω+1))).view=draw) :
    HasLaw (comparison (viewCount Γ) P σs (E) τ)
      (gaussianReal 0 (bitScale P.parameters.ν σs^2).toNNReal) ground.μ ∧
    Indep (MeasurableSpace.comap (comparison (viewCount Γ) P σs (E) τ) inferInstance)
      hτ.measurableSpace ground.μ ∧
    ground.μ.real (A ∩ {ω | 0<comparison (viewCount Γ) P σs (E) τ ω})=
      (1/2)*ground.μ.real A ∧
    ground.μ.real (A ∩ {ω |
      actualBit ((E).supportHistory ω) ((τ ω : ℝ)+1)≠
          decide (0<comparison (viewCount Γ) P σs (E) τ ω) ∨
        ¬ drawExit (viewCount Γ) P (E) τ k ω}) ≤
      couplingPrice (viewCount Γ) P σs*ground.μ.real A ∧
    (∀ s : Tape Γ,∀ b : Bool,
      (receive (drawDecode bit start table) s
        (.inl (drawPort (n := viewCount Γ) b))).cells (s.head+offset 1)=bit b) := by
  let := ground.probability
  have hsp : 0<σs := P.parameters.σ_pos.trans_le hs
  have hν : 0<P.parameters.ν := by linarith [P.parameters.ν_lower]
  have hl := comparison_law (viewCount Γ) P hsp (E) hτ
  have hv : (bitScale P.parameters.ν σs^2).toNNReal≠0 :=
    ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos (bit_scale_pos hν hsp)))
  have hf := conditional_fair (mΩ := mΩ) hl.1 hv hl.2 hA
  have hc := conditional_native_draw_ae (viewCount Γ) P hs (E) rfl hτ hH
    k previous hA hentry hevent ?_ ?_
  · exact ⟨hl.1,hl.2,hf,hc,fun s b ↦ actual_draw_mark bit start table s b⟩
  · filter_upwards [physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData,hH]
      with ω hg hh hω t ht
    apply draw_input_code P σs hs ground complete H v initial draw bit start table ω hg
    exact ⟨by linarith [(τ ω).coe_nonneg,ht.1],by
      have hhr : (τ ω : ℝ)+1 ≤ H := by exact_mod_cast hh
      linarith [ht.2]⟩
  · filter_upwards [physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData,
      hH,hevent,hview] with ω hg hh he hv hω
    exact draw_display_after_act P σs hs ground complete H v initial draw bit start table
      ω hg (τ ω).coe_nonneg (by exact_mod_cast hh) (k ω) (previous ω) (he hω) (hv hω)

end
end MindFormal.A695LogicPaper.PrivatePaper
