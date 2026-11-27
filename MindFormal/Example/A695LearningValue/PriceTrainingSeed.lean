import MindFormal.Example.A695LearningValue.PriceNativePrefix
import MindFormal.Run.A695LearningValue.ControlledQuietData

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

/-- One paid past-measurable seed works for both later physical probes.
All variables start at zero; the acquired bank and every writer are inside
the complete control, while D4 is integrated exactly. -/
theorem common_training_positive (information priced : Bool) {s : ℚ} (hs : 0 < s)
    {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (W : Fin 7 → Fin 7 → ℝ) (v : Fin 2 → ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ seed : Set Ω, MeasurableSet seed ∧ MeasurableSet[G.filtration 8] seed ∧ 0 < G.μ seed ∧
      ∀ ω ∈ seed, ∀ view : Fin 2,
        (nativeExperiment information priced view hs hn G hG).data.toPhysicalNoiseData.Good ω ∧
        (∀ t ∈ Icc 0 (8 : ℝ),
          ‖(nativeGlobal information priced view hs hn G hG ω).state t-
            prepState true priced 0 W v t‖ ≤ δ/2) ∧
        ∀ c m, (((nativeGlobal information priced view hs hn G hG ω).native 8 c).search m).event=
          none := by
  let E := nativeExperiment information priced 0 hs hn G hG
  let R := commonPrepPath information priced (s : ℝ) W v
  obtain ⟨p,hc,hz,hl⟩ := commonPrep_control information priced s W v
  let control : Sources → ℝ≥0 → ℝ := fun j t ↦
    DeterministicBrownianShift.Joint.primitive 8 p j t/noise
  have hcontrol : ∀ j, Continuous (control j) := fun j ↦ (hc j).div_const noise
  have hcontrol0 : ∀ j, control j 0=0 := by intro j; simp only [control,hz,zero_div]
  have loaded (t : ℝ≥0) (ht : t ≤ 8) (c : Coord) :
      R.requiredDriver (slow_regular_real information s) ⟨t,t.coe_nonneg,ht⟩ c=
        ∑ j, E.constant.matrix c j*control j t := by
    have hh := congrFun (hl ⟨t,t.coe_nonneg,ht⟩) c
    have he : (∑ j, E.constant.matrix c j*control j t)=
        noise*fullLoading (Λ := Unit) (ContinuousLinearEquiv.refl ℝ (Sources → ℝ))
          (fun j ↦ DeterministicBrownianShift.Joint.primitive 8 p j t/noise) c :=
      loading_identity information noise _ c
    rw [he]
    have hscale : fullLoading (Λ := Unit) (ContinuousLinearEquiv.refl ℝ (Sources → ℝ))
        (fun j ↦ DeterministicBrownianShift.Joint.primitive 8 p j t/noise)=
          noise⁻¹ • fullLoading (Λ := Unit) (ContinuousLinearEquiv.refl ℝ (Sources → ℝ))
            (fun j ↦ DeterministicBrownianShift.Joint.primitive 8 p j t) := by
      rw [← map_smul]
      congr 1
      funext j
      simp [div_eq_mul_inv,mul_comm]
    rw [hscale,Pi.smul_apply,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hn.ne',one_mul]
    exact hh.symm
  obtain ⟨seed,hm,hpast,hpos,hall⟩ := admitted_controlled_quiet_positive_data E
    (slowDrift information s) (slow_regular_real information s)
    (slow_mind_drift information hs noise) 8 R control hcontrol hcontrol0 loaded
    (U := 1) (B := ‖R.path‖) (δ := δ) (by norm_num) (norm_nonneg _) hδ
    (fun t ↦ ContinuousMap.norm_coe_le_norm R.path t)
    (fun t _ ↦ input_norm true priced 0 t) (fun _ ↦ rfl)
    (by
      intro ω hg t ht
      change (nativeGlobal information priced 0 hs hn G hG ω).input t=input true priced 0 t
      rw [native_actual_input information priced 0 hs hn G hG ω hg ht.1]
      exact ite_eq_left ht.2)
    (fun _ _ ↦ rfl) (fun _ _ y _ c i ↦ slow_quiet information hs noise y c i)
  refine ⟨seed,hm,hpast,hpos,?_⟩
  intro ω hω view
  obtain ⟨hg,hstate,_⟩ := hall ω hω
  refine ⟨native_good_view information priced 0 view hs hn G hG ω hg,?_,
    native_global_quiet information priced view hs hn G hG ω 8⟩
  intro t ht
  rw [native_training_same information priced view hs hn G hG ω hg t ht]
  have hh := (hstate t ht).1
  rw [commonPrep_extend information priced s W v ht] at hh
  exact hh

end
end MindFormal.A695LearningValue.Price
