import MindFormal.Chapters.Ch07.A595Carried.CT1TwoStageInput
import MindFormal.Chapters.Ch07.A595Carried.CT1InputInnovation
import MindFormal.Example.A595Carried.CT1World
import MindFormal.Tools.DeterministicBrownianShift.PastTube

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory CoholdingExample ConceptPreparation AccessibleOutcome CoholdingCertificate
open scoped NNReal BigOperators

variable {N : ℕ} {H : ℝ≥0} {Ω : Type*} [MeasurableSpace Ω]

def twoStageNative (C : ConstantSetting H Ω N 1 Unit Unit) (c : HorizonTime H)
    (y : C(HorizonTime (cutHorizon c),State N))
    (z : C(HorizonTime (restHorizon c),State N)) (δ₀ δ₁ : ℝ) : Set Ω :=
  {ω | (∀ d k,(((C.actual ω).native H d).search k).event=none) ∧
    (∀ t : HorizonTime (cutHorizon c),
      ‖(C.actual ω).state t-y t‖ < δ₀) ∧
    ∀ t : HorizonTime (restHorizon c),
      ‖(C.actual ω).state (c+t)-z t‖ < δ₁}

set_option maxHeartbeats 1000000 in
-- The original loading and both native records are identified in one full-state estimate.
/-- A paid past and one common future original-source event imply the
actual native battery corridor. Both clocks are derived quiet; no future
hit or realized enclosure is a premise. The cut is not a new start. -/
theorem two_stage_native (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N)) (hG : CompletedEquationGround G)
    (u : ℝ → Fin N → ℝ) (hu : Measurable u) {Ub : ℝ} (hUb : 0 ≤ Ub)
    (huB : ∀ t,‖u t‖ ≤ Ub) (huN : ∀ t,0 ≤ u t) (c : HorizonTime H)
    (huFuture : ∀ t ∈ Icc (0 : ℝ) (H-c),u (c+t)=0)
    (E₀ : PhysicalCouplingData (cutHorizon c) N 1 Unit Unit)
    (E₁ : PhysicalCouplingData (restHorizon c) N 1 Unit Unit)
    (hE₀ : E₀.data=coefficients N P e) (hE₁ : E₁.data=coefficients N P e)
    (hu₀ : ∀ t ∈ Icc (0 : ℝ) c,E₀.world.input (emptyHistory (Fin N)) t=u t)
    (hu₁ : ∀ t ∈ Icc (0 : ℝ) (H-c),E₁.world.input (emptyHistory (Fin N)) t=0)
    (y : C(HorizonTime (cutHorizon c),State N))
    (z : C(HorizonTime (restHorizon c),State N))
    {X₀ K₀ V₀ δ₀ X₁ K₁ V₁ δ₁ b₀ b₁ d₁ κ : ℝ}
    (hX₀ : 0 ≤ X₀) (hK₀ : 0 ≤ K₀) (hX₀₂ : X₀ < 2)
    (hX₁ : 0 ≤ X₁) (hK₁ : 0 ≤ K₁) (hX₁₂ : X₁ < 2)
    (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) (hd₁ : 0 ≤ d₁) (hκ : 0 ≤ κ)
    (hy : ∀ t,InFormationInterior X₀ K₀ V₀ δ₀ (y t))
    (hz : ∀ t,InFormationInterior X₁ K₁ V₁ δ₁ (z t))
    (hS₀ : E₀.start=start N) (hy₀ : y ⟨0,le_rfl,c.property.1⟩=0)
    (hS₁ : E₁.start.val=y ⟨c,c.property.1,le_rfl⟩)
    (hz₀ : z ⟨0,le_rfl,(restHorizon c).coe_nonneg⟩=E₁.start.val)
    (h : Sources N → ℝ → ℝ) (hc : ∀ j,Continuous (h j))
    (href : ∀ t,referenceInnovation E₀ y (fun t ↦ (hy t).1) t=
      noisyInclusion (fun j ↦ h j t))
    (hdefect : ∀ t,‖referenceInnovation E₁ z (fun t ↦ (hz t).1) t‖ ≤ κ)
    (hclose₀ : 2*b₀*Real.exp (2*sourceLK N P Ub X₀ K₀ V₀*c) < δ₀)
    (henter : 2*b₀*Real.exp (2*sourceLK N P Ub X₀ K₀ V₀*c) ≤ d₁)
    (hclose₁ : 2*(d₁+(b₁+κ))*Real.exp (2*sourceLK N P 0 X₁ K₁ V₁*(H-c)) < δ₁) :
    let C := inputSetting H P he G hG u hu Ub hUb huB huN (start N)
    DeterministicBrownianShift.Joint.pastShiftedGrid G.brownian (cutHorizon c) (fun _ ↦ e) h b₀ ∩
      {ω | ∀ j,∀ t ≤ restHorizon c,
        |e*(G.brownian j (cutHorizon c+t) ω-G.brownian j (cutHorizon c) ω)| ≤ b₁}
      ≤ᵐ[G.μ] twoStageNative C c y z δ₀ δ₁ := by
  let C := inputSetting H P he G hG u hu Ub hUb huB huN (start N)
  filter_upwards [C.ae_fields,
    DeterministicBrownianShift.Joint.pastShiftedGrid_allTime_ae
      (groundFiltration G) (cutHorizon c) (fun _ ↦ e) h hc b₀] with ω hω hpast hTube
  let D := (C.actual ω).toFinite H
  let x := D.response (emptyClocks N)
  have hx₀ : PhysicalFixedSolution H.coe_nonneg (coefficients N P e)
      (D.world.input (emptyHistory (Fin N))) (fun _ ↦ 0) 0 D.driver x := by
    have hh := physical_response_spec D (emptyClocks N)
    change PhysicalFixedSolution H.coe_nonneg (coefficients N P e)
      (D.world.input (emptyHistory (Fin N))) _ 0 D.driver x at hh
    have hq : historyPulse (D.pause true) ((emptyClocks N) true).val=(fun _ ↦ 0) :=
      funext fun s ↦ empty_pulse (D.pause true) s
    rw [hq] at hh
    exact hh
  have hx : PhysicalFixedSolution H.coe_nonneg (coefficients N P e)
      u (fun _ ↦ 0) 0 D.driver x :=
    fixedSolution_input_congr hx₀ (fun t ht ↦ hω.2 t ht) (fun _ _ ↦ rfl)
  have hload (t : ℝ≥0) : (C.actual ω).driver t=
      noisyInclusion (fun j ↦ e*G.brownian j t ω) := by
    rw [hω.1]
    change noisyInclusion (C.loading (fun j ↦ G.brownian j t ω))=_
    congr 1
    funext j
    exact scalarLoading_apply N he _ j
  have hp (t : HorizonTime (cutHorizon c)) :
      ‖prefixPath c D.driver t-referenceInnovation E₀ y (fun t ↦ (hy t).1) t‖ ≤ b₀ := by
    rw [href]
    change ‖(C.actual ω).driver ⟨t,t.property.1⟩-noisyInclusion (fun j ↦ h j t)‖ ≤ b₀
    erw [hload]
    rw [← map_sub]
    apply (inclusion_norm_le _).trans
    apply (pi_norm_le_iff_of_nonneg hb₀).mpr
    intro j
    exact hpast hTube.1 j ⟨t,t.property.1⟩ (by exact_mod_cast t.property.2)
  have hf (t : HorizonTime (restHorizon c)) : ‖shiftDriver c D.driver t‖ ≤ b₁ := by
    change ‖(C.actual ω).driver ⟨c+t,by linarith [c.property.1,t.property.1]⟩-
      (C.actual ω).driver ⟨c,c.property.1⟩‖ ≤ b₁
    erw [hload,hload]
    rw [← map_sub]
    apply (inclusion_norm_le _).trans
    apply (pi_norm_le_iff_of_nonneg hb₁).mpr
    intro j
    have ht := hTube.2 j ⟨t,t.property.1⟩ (by exact_mod_cast t.property.2)
    change |e*(G.brownian j ⟨(c : ℝ)+(t : ℝ),by linarith [c.property.1,t.property.1]⟩ ω-
      G.brownian j ⟨(c : ℝ),c.property.1⟩ ω)| ≤ b₁ at ht
    simpa only [Pi.sub_apply,mul_sub,Real.norm_eq_abs] using ht
  have hc := two_stage_input_corridor P e c u E₀ E₁ hE₀ hE₁ hu₀ huFuture hu₁ 0 D.driver x hx y z
    (fun t _ i ↦ (norm_le_pi_norm (u t) i).trans (huB t)) hX₀ hK₀ hδ₀ hb₀ hX₁ hK₁ hδ₁
    (add_nonneg hb₁ hκ) hd₁ hy hz (congrArg Subtype.val hS₀) hy₀ hS₁ hz₀ hp
    (fun t ↦ (norm_sub_le _ _).trans (add_le_add (hf t) (hdefect t))) hclose₀ henter hclose₁
  have hx₂ (t : HorizonTime H) (j : Fin N) : mindActivity (x t) j < 2 := by
    by_cases ht : (t : ℝ) ≤ c
    · let a : HorizonTime (cutHorizon c) := ⟨t,t.property.1,ht⟩
      have hb := box_of_near_interior (hy a) (hx.2.1 t) (hc.1 a).le
      exact (hb.1 j).2.trans_lt hX₀₂
    · let a : HorizonTime (restHorizon c) := ⟨t-c,sub_nonneg.mpr (le_of_not_ge ht),by
        change (t : ℝ)-c ≤ (H : ℝ)-c; linarith [t.property.2]⟩
      have ha : shiftPath c x a=x t := by
        change x ⟨c+((t : ℝ)-c),_⟩=x t
        congr 1
        exact Subtype.ext (by ring)
      have hb := box_of_near_interior (hz a) (hx.2.1 t) (by rw [← ha]; exact (hc.2 a).le)
      exact (hb.1 j).2.trans_lt hX₁₂
  have hq : ∀ t ∈ Icc (0 : ℝ) H,∀ d j,
      D.flow.guard d ((D.flow.path (emptyClocks N)).IccExtend H.coe_nonneg t) j < 0 := by
    intro t ht d j
    rw [show (D.flow.path (emptyClocks N)).IccExtend H.coe_nonneg t=
      D.flow.path (emptyClocks N) ⟨t,ht⟩ from
        Set.IccExtend_val H.coe_nonneg (D.flow.path (emptyClocks N)) ⟨t,ht⟩]
    change (mind N P e).reads.guards d _ j < 0
    cases d
    · rw [action_guard]
      change mindActivity (x ⟨t,ht⟩) j-3 < 0
      linarith [hx₂ ⟨t,ht⟩ j]
    · rw [focus_guard]
      apply (min_le_right _ _).trans_lt
      change mindActivity (x ⟨t,ht⟩) j-2 < 0
      linarith [hx₂ ⟨t,ht⟩ j]
  have heq := path_eq_empty D.flow D.coupledHistory (physical_coupled_history_spec D) hq
  have hstate (t : HorizonTime H) : (C.actual ω).state t=x t := by
    rw [physicalGlobal_state_eq (C.actual ω) H t t.property]
    change (D.response D.coupledHistory).IccExtend H.coe_nonneg t=x t
    rw [show (D.response D.coupledHistory).IccExtend H.coe_nonneg t=
      D.response D.coupledHistory t from Set.IccExtend_val H.coe_nonneg _ t]
    exact congrArg Subtype.val (congrArg (fun p ↦ p t) heq)
  refine ⟨?_,?_,?_⟩
  · intro d k
    rw [physicalGlobal_native_event]
    exact no_event_from_empty D.flow D.coupledHistory (physical_coupled_history_spec D) hq d k
  · intro t
    rw [hstate ⟨t,t.property.1,t.property.2.trans c.property.2⟩]
    exact hc.1 t
  · intro t
    rw [hstate ⟨c+t,by linarith [c.property.1,t.property.1],by
      have ht := t.property.2; change (t : ℝ) ≤ (H : ℝ)-c at ht; linarith⟩]
    exact hc.2 t

end
end MindFormal.A595Carried.CT1
