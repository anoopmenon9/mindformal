import MindFormal.Chapters.Ch07.A595Carried.CT1InputCorridor
import MindFormal.Chapters.Ch07.A595Carried.CT1TwoStage
import MindFormal.Run.A595Carried.FixedInput

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory CoholdingExample ConceptPreparation AccessibleOutcome
open scoped NNReal

variable {N : ℕ} {H : ℝ≥0}


/-- The cut is a restriction and a shift of one full physical solution.
The initial probe error is concluded from the paid preparation estimate;
no state, trace, row, value or driver coordinate is reset at the cut. -/
theorem two_stage_input_corridor (P : Parameters) (e : ℝ) (c : HorizonTime H)
    (u : ℝ → Fin N → ℝ)
    (E₀ : PhysicalCouplingData (cutHorizon c) N 1 Unit Unit)
    (E₁ : PhysicalCouplingData (restHorizon c) N 1 Unit Unit)
    (hE₀ : E₀.data=coefficients N P e) (hE₁ : E₁.data=coefficients N P e)
    (hu₀ : ∀ t ∈ Icc (0 : ℝ) c,E₀.world.input (emptyHistory (Fin N)) t=u t)
    (huFuture : ∀ t ∈ Icc (0 : ℝ) (H-c),u (c+t)=0)
    (hu₁ : ∀ t ∈ Icc (0 : ℝ) (H-c),E₁.world.input (emptyHistory (Fin N)) t=0)
    (S : State N) (w x : C(HorizonTime H,State N))
    (hx : PhysicalFixedSolution H.coe_nonneg (coefficients N P e)
      u (fun _ ↦ 0) S w x)
    (y : C(HorizonTime (cutHorizon c),State N))
    (z : C(HorizonTime (restHorizon c),State N))
    {Ub X₀ K₀ V₀ δ₀ X₁ K₁ V₁ δ₁ b₀ b₁ d₁ : ℝ}
    (hU : ∀ t ∈ Icc (0 : ℝ) c,∀ i,|u t i| ≤ Ub)
    (hX₀ : 0 ≤ X₀) (hK₀ : 0 ≤ K₀) (hδ₀ : 0 < δ₀) (hb₀ : 0 ≤ b₀)
    (hX₁ : 0 ≤ X₁) (hK₁ : 0 ≤ K₁) (hδ₁ : 0 < δ₁) (hb₁ : 0 ≤ b₁) (hd₁ : 0 ≤ d₁)
    (hy : ∀ t,InFormationInterior X₀ K₀ V₀ δ₀ (y t))
    (hz : ∀ t,InFormationInterior X₁ K₁ V₁ δ₁ (z t))
    (hS₀ : E₀.start.val=S) (hy₀ : y ⟨0,le_rfl,c.property.1⟩=S)
    (hS₁ : E₁.start.val=y ⟨c,c.property.1,le_rfl⟩)
    (hz₀ : z ⟨0,le_rfl,(restHorizon c).coe_nonneg⟩=E₁.start.val)
    (hw₀ : ∀ t,‖prefixPath c w t-referenceInnovation E₀ y (fun t ↦ (hy t).1) t‖ ≤ b₀)
    (hw₁ : ∀ t,‖shiftDriver c w t-referenceInnovation E₁ z (fun t ↦ (hz t).1) t‖ ≤ b₁)
    (hclose₀ : 2*b₀*Real.exp (2*sourceLK N P Ub X₀ K₀ V₀*c) < δ₀)
    (henter : 2*b₀*Real.exp (2*sourceLK N P Ub X₀ K₀ V₀*c) ≤ d₁)
    (hclose₁ : 2*(d₁+b₁)*Real.exp (2*sourceLK N P 0 X₁ K₁ V₁*(H-c)) < δ₁) :
    (∀ t,‖prefixPath c x t-y t‖ < δ₀) ∧
      ∀ t,‖shiftPath c x t-z t‖ < δ₁ := by
  have hpref := physicalSolution_prefix H.coe_nonneg (coefficients N P e)
    u (fun _ ↦ 0) S w x hx c
  have hp := restarted_input_corridor (Ub := Ub) P e u E₀ hE₀ hu₀ S (prefixPath c w) (prefixPath c x) y
    hpref hX₀ hK₀ hδ₀ (by norm_num : (0 : ℝ) ≤ 0) hb₀ hU hy
    (hy₀.trans hS₀.symm) (by rw [hS₀,sub_self,norm_zero]) hw₀
    (by change 2*(0+b₀)*Real.exp (2*sourceLK N P Ub X₀ K₀ V₀*(c : ℝ)) < δ₀
        simpa only [zero_add] using hclose₀)
  have hs := fixedSolution_input_congr (u' := fun _ ↦ 0) (q' := fun _ ↦ 0)
    (hx.shift c) (fun t ht ↦ huFuture t ht) (fun _ _ ↦ rfl)
  have he : ‖x c-E₁.start.val‖ ≤ d₁ := by
    rw [hS₁]
    exact (hp ⟨c,c.property.1,le_rfl⟩).1.trans (by
      change 2*(0+b₀)*Real.exp (2*sourceLK N P Ub X₀ K₀ V₀*(c : ℝ)) ≤ d₁
      simpa only [zero_add] using henter)
  have hq := restarted_corridor (Ub := 0) P e 0 E₁ hE₁ hu₁ (x c) (shiftDriver c w) (shiftPath c x) z
    hs hX₁ hK₁ hδ₁ hd₁ hb₁ (by intro _; simp) hz hz₀ he hw₁ hclose₁
  exact ⟨fun t ↦ (hp t).2,fun t ↦ (hq t).2⟩

end
end MindFormal.A595Carried.CT1
