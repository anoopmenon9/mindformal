import MindFormal.Example.A695LearningValue.PriceQueryCenter
import MindFormal.Run.A695LearningValue.GlobalUniformCorridor

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def pulseK (information : Bool) : ℝ≥0 :=
  fullBoxLipschitz (drift information) (regular information) 20 2
def pulseM (information : Bool) : ℝ :=
  fullBoxDriftBound (drift information) (regular information) 20 1
def readM (information : Bool) : ℝ :=
  fullBoxDriftBound (drift information) (regular information) 20 2
def pulseError (information : Bool) (s d b : ℝ) : ℝ :=
  2*(d+b+s*pulseM information*pulseLength)*Real.exp (2*pulseK information*pulseLength)

theorem pulseM_nonnegative (information : Bool) : 0 ≤ pulseM information :=
  fullBoxDriftBound_nonneg _ _ (by norm_num) (by norm_num)
theorem readM_nonnegative (information : Bool) : 0 ≤ readM information :=
  fullBoxDriftBound_nonneg _ _ (by norm_num) (by norm_num)

variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 1000000 in
-- The complete continuation expands all physical coordinates.
theorem native_pulse_enclosure (information priced : Bool) (view : Fin 2) {s : ℚ}
    (hs : 0 < s) (hs1 : (s : ℝ) ≤ 1) {noise : ℝ} (hn : 0 < noise)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (nativeExperiment information priced view hs hn G hG).data.toPhysicalNoiseData.Good ω)
    (v : Fin 2 → ℝ) (hv : ∀ j, |v j| ≤ 1) {d b : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hstart : ‖(nativeGlobal information priced view hs hn G hG ω).state 8 -
      pulseState information priced view v (trainingTrace priced) 0‖ ≤ d)
    (hw : ∀ t ∈ Icc 8 (8 + pulseLength),
      ‖(nativeGlobal information priced view hs hn G hG ω).driver t.toNNReal -
        (nativeGlobal information priced view hs hn G hG ω).driver 8‖ ≤ b)
    (hclose : pulseError information s d b < 1) :
    ∀ t : HorizonTime pulseLength,
      ‖(nativeGlobal information priced view hs hn G hG ω).state (8+t)-
        pulseState information priced view v (trainingTrace priced) t‖ ≤
        pulseError information s d b := by
  let P := nativeGlobal information priced view hs hn G hG ω
  let R := pulsePath information priced view (s : ℝ) v (trainingTrace priced)
    (trainingTrace_bounds priced)
  have hs0 : (0:ℝ) ≤ s := (Rat.cast_pos.mpr hs).le
  have hbill : 0 ≤ (s : ℝ)*pulseM information*pulseLength :=
    mul_nonneg (mul_nonneg hs0 (pulseM_nonnegative information)) pulseLength_positive.le
  have he := global_controlled_uniform P (by norm_num : (0:ℝ)≤8)
    ⟨pulseLength,pulseLength_positive.le⟩ (slowDrift information s)
    (slow_regular_real information s) (native_global_drift information priced view hs hn G hG ω)
    R (pulseK information) (B := 1) (C := 1) (d0 := d)
    (dw := b+s*pulseM information*pulseLength) (by norm_num) hd (add_nonneg hb hbill)
    (fun t ↦ pulseState_norm information priced view v hv (trainingTrace priced)
      (trainingTrace_bounds priced) t.property)
    (by
      intro t
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      simpa only [dist_eq_norm,pulseK] using slow_box_difference information hs0 hs1
        (by norm_num : (0:ℝ)≤20) (by norm_num : (0:ℝ)≤2)
        (R.input t) (R.mode t) x y
        (by
          apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
          intro i
          change |pulseReceived information priced view t i| ≤ 20
          rw [abs_of_nonneg (pulseReceived_bounds information priced view t i).1]
          exact (pulseReceived_bounds information priced view t i).2)
        (fun i ↦ (pulseReceived_bounds information priced view t i).1)
        (by intros; simp [R,pulsePath,heldMode]) (by simpa only [one_add_one_eq_two] using hx.1)
        (by simpa only [one_add_one_eq_two] using hy.1) hx.2 hy.2)
    (by
      intro t ht
      change t ∈ Ioc 0 pulseLength at ht
      change P.input (8+t)=pulseReceived information priced view t
      rw [native_actual_input information priced view hs hn G hG ω hg (by linarith [ht.1])]
      unfold nativeInput
      rw [ite_eq_right (by linarith [ht.1]),ite_eq_left (by linarith [ht.2])]
      congr 1
      ring)
    (by
      intro t ht
      exact native_global_pulse information priced view hs hn G hG ω (by linarith [ht.1]))
    hstart
    (by
      intro t
      have htt : (t:ℝ) ∈ Icc 0 pulseLength := t.property
      have hw8 : (8:ℝ).toNNReal=(8:ℝ≥0) := by norm_num
      rw [hw8]
      exact (norm_sub_le _ _).trans (add_le_add
        (hw (8+t) ⟨by linarith [htt.1],by linarith [htt.2]⟩)
        (pulse_required_bound information priced view hs0 v hv (trainingTrace priced)
          (trainingTrace_bounds priced) t)))
    (by
      change 2*(d+(b+s*pulseM information*pulseLength))*
        Real.exp (2*pulseK information*pulseLength) < 1
      simpa only [pulseError,add_assoc] using hclose)
  intro t
  have hh := (he t).1
  change ‖P.state (8+t)-pulseState information priced view v (trainingTrace priced) t‖ ≤
    2*(d+(b+s*pulseM information*pulseLength))*Real.exp (2*pulseK information*pulseLength) at hh
  simpa only [pulseError,add_assoc] using hh

end
end MindFormal.A695LearningValue.Price
