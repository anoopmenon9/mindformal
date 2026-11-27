import MindFormal.Run.AccessibleOutcome.Coordinates
import MindFormal.Run.AssembledContinuation
import MindFormal.Equations.PhysicalCoefficientRegularity
import MindFormal.Tools.GroupsWorld.ProgressiveParameters

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory AccessibleOutcome GroupsWorld
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Localizing a change of input clips only the control used for change of
measure. It adds no regulator to the original state or its dynamics. -/
def clippedInputControl (d : MindDriftData (Fin N) n T Λ)
    (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U R : ℝ≥0)
    (u v q : Fin N → ℝ) (x : MindState (Fin N) n T Λ) : Noisy N n T → ℝ :=
  S.symm (noisyProjection (assembledDrift (extendMindData d)
    (clampBox U u) (clampBox 1 q) (clampBox R x) -
      assembledDrift (extendMindData d)
        (clampBox U v) (clampBox 1 q) (clampBox R x)))

omit [Fintype T] in
theorem clippedInputControl_zero (d : MindDriftData (Fin N) n T Λ)
    (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U R : ℝ≥0)
    (u q : Fin N → ℝ) (x : MindState (Fin N) n T Λ) :
    clippedInputControl d S U R u u q x = 0 := by
  simp only [clippedInputControl,sub_self,map_zero]

-- Typed finite product maps keep coefficient elaboration local.
/-- The localized control is continuous in its four finite real arrays
and has an everywhere finite bound derived from compact coefficient bounds. -/
theorem clippedInputControl_bounded (d : MindDriftData (Fin N) n T Λ)
    (hd : PhysicalCoefficientRegularity d)
    (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U R : ℝ≥0) :
    Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ×
        MindState (Fin N) n T Λ ↦ clippedInputControl d S U R p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      ∃ K : ℝ≥0, ∀ u v q x, ‖clippedInputControl d S U R u v q x‖ ≤ K := by
  let raw := fun p : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ×
      MindState (Fin N) n T Λ ↦
    S.symm (noisyProjection (assembledDrift (extendMindData d) p.1 p.2.2.1 p.2.2.2 -
      assembledDrift (extendMindData d) p.2.1 p.2.2.1 p.2.2.2))
  have hc : Continuous raw := by
    have hb := (assembledDrift_localLipschitz (extendMindData d)
      (extendMindData_regular d hd)).continuous
    have hu : Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ×
        MindState (Fin N) n T Λ ↦ (p.1,p.2.2.1,p.2.2.2)) := by fun_prop
    have hv : Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ×
        MindState (Fin N) n T Λ ↦ (p.2.1,p.2.2.1,p.2.2.2)) := by fun_prop
    exact S.symm.continuous.comp (noisyProjection.continuous.comp
      ((hb.comp hu).sub (hb.comp hv)))
  have hclip : Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ×
      MindState (Fin N) n T Λ ↦
        (clampBox U p.1,clampBox U p.2.1,clampBox 1 p.2.2.1,clampBox R p.2.2.2)) :=
    ((clampBox_lipschitz U).continuous.comp continuous_fst).prodMk
      (((clampBox_lipschitz U).continuous.comp (by fun_prop)).prodMk
        (((clampBox_lipschitz 1).continuous.comp (by fun_prop)).prodMk
          ((clampBox_lipschitz R).continuous.comp (by fun_prop))))
  have hcontinuous : Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) ×
      (Fin N → ℝ) × MindState (Fin N) n T Λ ↦
        clippedInputControl d S U R p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    simpa only [raw,Function.comp_def,clippedInputControl] using hc.comp hclip
  refine ⟨hcontinuous,?_⟩
  obtain ⟨K,hK,hb⟩ := continuous_primitive_ball_bound hc (U+R+1)
  refine ⟨⟨K,hK⟩,?_⟩
  intro u v q x
  change ‖clippedInputControl d S U R u v q x‖ ≤ K
  have hcu := mem_closedBall_zero_iff.mp (clampBox_mem U u)
  have hcv := mem_closedBall_zero_iff.mp (clampBox_mem U v)
  have hcq := mem_closedBall_zero_iff.mp (clampBox_mem 1 q)
  simp only [NNReal.coe_one] at hcq
  have hcx := mem_closedBall_zero_iff.mp (clampBox_mem R x)
  have harg : ‖(clampBox U u,clampBox U v,clampBox 1 q,clampBox R x)‖ ≤
      (U : ℝ)+R+1 := by
    dsimp only [Prod.norm_def]
    exact max_le (by linarith [U.coe_nonneg,R.coe_nonneg])
      (max_le (by linarith [U.coe_nonneg,R.coe_nonneg])
        (max_le (by linarith [U.coe_nonneg,R.coe_nonneg]) (by linarith [U.coe_nonneg])))
  simpa only [raw,clippedInputControl,NNReal.coe_mk] using
    hb (clampBox U u,clampBox U v,clampBox 1 q,clampBox R x) harg

/-- A chosen finite bound for the localized source control. It depends on
the coefficients and localization radii, not on the input presentation times. -/
def inputControlBound (d : MindDriftData (Fin N) n T Λ)
    (hd : PhysicalCoefficientRegularity d)
    (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U R : ℝ≥0) : ℝ≥0 :=
  Classical.choose (clippedInputControl_bounded d hd S U R).2

theorem inputControlBound_spec (d : MindDriftData (Fin N) n T Λ)
    (hd : PhysicalCoefficientRegularity d)
    (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U R : ℝ≥0)
    (u v q : Fin N → ℝ) (x : MindState (Fin N) n T Λ) :
    ‖clippedInputControl d S U R u v q x‖ ≤ inputControlBound d hd S U R :=
  Classical.choose_spec (clippedInputControl_bounded d hd S U R).2 u v q x

/-- A continuous localized coefficient read of the actual progressive
state and pulse, with measurable deterministic inputs, is progressive. -/
theorem clippedInputControl_progressive {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 mΩ) (d : MindDriftData (Fin N) n T Λ)
    (hd : PhysicalCoefficientRegularity d)
    (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U R : ℝ≥0)
    (u v : ℝ≥0 → Fin N → ℝ) (hu : Measurable u) (hv : Measurable v)
    (q : ℝ≥0 → Ω → Fin N → ℝ) (x : ℝ≥0 → Ω → MindState (Fin N) n T Λ)
    (hq : Progressive ℱ q) (hx : Progressive ℱ x) :
    Progressive ℱ (fun t ω ↦ clippedInputControl d S U R (u t) (v t) (q t ω) (x t ω)) := by
  intro H
  have hc := (clippedInputControl_bounded d hd S U R).1
  have hum : StronglyMeasurable[(inferInstance : MeasurableSpace (Iic H)).prod (ℱ H)]
      (fun p : Iic H × Ω ↦ u p.1) :=
    (hu.comp (measurable_subtype_coe.comp measurable_fst)).stronglyMeasurable
  have hvm : StronglyMeasurable[(inferInstance : MeasurableSpace (Iic H)).prod (ℱ H)]
      (fun p : Iic H × Ω ↦ v p.1) :=
    (hv.comp (measurable_subtype_coe.comp measurable_fst)).stronglyMeasurable
  have hp : StronglyMeasurable[(inferInstance : MeasurableSpace (Iic H)).prod (ℱ H)]
      (fun p : Iic H × Ω ↦ (u p.1,v p.1,q p.1 p.2,x p.1 p.2)) :=
    hum.prodMk (hvm.prodMk ((hq H).prodMk (hx H)))
  simpa only [Function.comp_def] using hc.comp_stronglyMeasurable hp

/-- Within the localization box the loaded control is exactly the change
of every original nontrace drift. D4's drift is input independent, so its
zero innovation row agrees as well. -/
theorem clippedInputControl_loaded (d : MindDriftData (Fin N) n T Λ)
    (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U R : ℝ≥0)
    (u v q : Fin N → ℝ) (x : MindState (Fin N) n T Λ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hub : ‖u‖ ≤ U) (hvb : ‖v‖ ≤ U)
    (hqb : ‖q‖ ≤ 1) (hxb : ‖x‖ ≤ R)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) (hr : ∀ i, 0 ≤ mindTrace x i) :
    fullLoading (Λ := Λ) S (clippedInputControl d S U R u v q x) =
      assembledDrift d u q x-assembledDrift d v q x := by
  have hcu := clampBox_of_mem (mem_closedBall_zero_iff.mpr hub)
  have hcv := clampBox_of_mem (mem_closedBall_zero_iff.mpr hvb)
  have hcq := clampBox_of_mem (R := (1 : ℝ≥0)) (mem_closedBall_zero_iff.mpr hqb)
  have hcx := clampBox_of_mem (mem_closedBall_zero_iff.mpr hxb)
  simp only [clippedInputControl,hcu,hcv,hcq,hcx,
    extendMindData_drift_eq d u q x hu hq hr,extendMindData_drift_eq d v q x hv hq hr,
    fullLoading,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  ext c
  rcases c with ij | (i | (iba | il))
  · rfl
  · rfl
  · rfl
  · change 0 = d.rate il.2*(mindActivity x il.1-mindTrace x il.1 il.2)-
        d.rate il.2*(mindActivity x il.1-mindTrace x il.1 il.2)
    ring

end
end MindFormal.A695LearningValue
