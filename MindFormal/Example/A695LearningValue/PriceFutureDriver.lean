import MindFormal.Example.A695LearningValue.PriceMeasuredLabel

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {information : Bool}

def futureTube (G : EquationGround Ω Sources) (P : ReadBudget information) (noise : ℝ) : Set Ω :=
  {ω | ∀ j, ∀ t : ℝ≥0, t ≤ ⟨pulseLength+P.H,by linarith [pulseLength_positive,P.H_positive]⟩ →
    |noise*(G.brownian j (8+t) ω-G.brownian j 8 ω)| ≤ P.b}

theorem futureTube_small (G : EquationGround Ω Sources) (P : ReadBudget information)
    {ε : ℝ} (he : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ ∀ noise, 0 < noise → noise ≤ e →
      ∀ A, MeasurableSet[G.filtration 8] A →
        (1-ε)*G.μ.real A ≤ G.μ.real (A ∩ futureTube G P noise) := by
  let := G.probability
  obtain ⟨e,he,hall⟩ := DeterministicBrownianShift.Joint.future_common_event
    ⟨G.isBrownian,G.adapted,G.joint_independent,G.future_independent⟩
    ⟨pulseLength+P.H,by linarith [pulseLength_positive,P.H_positive]⟩ he P.b_positive
  exact ⟨e,he,fun noise hn hne A hA ↦ hall noise hn hne 8 A hA⟩

theorem future_driver_bound (information priced : Bool) (view : Fin 2)
    (P : ReadBudget information) {noise : ℝ} (hn : 0 < noise)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hg :
      (nativeExperiment information priced view P.s_positive hn G hG).data.toPhysicalNoiseData.Good
        ω)
    (hw : ω ∈ futureTube G P noise) :
    ∀ t ∈ Icc 8 (8+pulseLength+P.H),
      ‖(nativeGlobal information priced view P.s_positive hn G hG ω).driver t.toNNReal-
        (nativeGlobal information priced view P.s_positive hn G hG ω).driver 8‖ ≤ P.b := by
  intro t ht
  let u : ℝ≥0 := ⟨t-8,by linarith [ht.1]⟩
  have hu : u ≤ ⟨pulseLength+P.H,by linarith [pulseLength_positive,P.H_positive]⟩ := by
    change t-8 ≤ pulseLength+P.H
    linarith [ht.2]
  have he : (8:ℝ≥0)+u=t.toNNReal := by
    apply Subtype.ext
    change 8+(t-8)=t.toNNReal
    rw [Real.coe_toNNReal _ (by linarith [ht.1])]
    ring
  let Z := nativeGlobal information priced view P.s_positive hn G hG ω
  have hd (v : ℝ≥0) (c : Coord) :
      Z.driver v c=noise*fullLoading (Λ := Unit)
        (ContinuousLinearEquiv.refl ℝ (Sources → ℝ)) (fun j ↦ G.brownian j v ω) c := by
    dsimp only [Z,nativeGlobal,PhysicalNoiseData.globalData]
    rw [dite_eq_left hg]
    change (∑ j, (constant information noise).matrix c j*G.brownian j v ω)=_
    exact loading_identity information noise _ c
  have hlin : Z.driver t.toNNReal-Z.driver 8=fullLoading (Λ := Unit)
      (ContinuousLinearEquiv.refl ℝ (Sources → ℝ))
        (fun j ↦ noise*(G.brownian j (8+u) ω-G.brownian j 8 ω)) := by
    rw [show (fun j ↦ noise*(G.brownian j (8+u) ω-G.brownian j 8 ω))=
      noise • ((fun j ↦ G.brownian j (8+u) ω)-(fun j ↦ G.brownian j 8 ω)) from rfl,
      map_smul,map_sub,he]
    ext c
    change Z.driver t.toNNReal c-Z.driver 8 c=noise*(_-_)
    rw [hd,hd]
    ring
  rw [hlin]
  apply (AccessibleOutcome.inclusion_norm_le _).trans
  apply (pi_norm_le_iff_of_nonneg P.b_positive.le).mpr
  intro j
  exact hw j u hu

end
end MindFormal.A695LearningValue.Price
