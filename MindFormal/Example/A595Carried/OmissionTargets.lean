import MindFormal.Example.A595Carried.OmissionCap
import MindFormal.Run.A595Carried.NeutralTargets
import MindFormal.Run.A595Carried.Blank

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {N : ℕ} (P : Parameters) (D : Display N)

theorem reference_target (t : ℝ) (ht : 0 ≤ t) (i : Fin N) :
    (reference P D).target i t=
      normalizedTarget 1 (P.m^2) (neutralInputs (D.input t) ((reference P D).state t)) i := by
  unfold PhysicalGlobalData.target
  rw [reference_input P D ht,reference_pulse P D t ht]
  have hi : assembledInputs (reference P D).data (D.input t) 0 ((reference P D).state t)=
      neutralInputs (D.input t) ((reference P D).state t) := by
    funext l
    unfold MindFormal.assembledInputs MindFormal.rawInput neutralInputs
    simp [reference,InputProgram.nativeReference,canonicalPresenceData,EquationInstance.drift,
      mind,CoholdingExample.mind,RationalMind.toInstance,CoholdingExample.rationalData,
      positivePartTransform,oneContentDriftData]
  rw [hi]
  rfl

theorem reference_target_perturb {t K : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hw : ∀ i j, |mindRelation ((reference P D).state t) i j| ≤ K) (i : Fin N) :
    |(reference P D).target i t-normalizedTarget 1 0 (D.input t) i| ≤ N^2*K+P.m^2 := by
  rw [reference_target P D t ht]
  exact neutral_target_perturb _ _ hK (sq_nonneg P.m) (fun j ↦ (D.bounds t j).1)
    (fun j ↦ by
      rw [abs_of_nonneg ((reference_caps P D t ht).1 j).1]
      exact ((reference_caps P D t ht).1 j).2.trans (by nlinarith [sq_nonneg P.m])) hw i

theorem reference_blank_target {t K Y : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hu : D.input t = 0)
    (hx : ∀ i, mindActivity ((reference P D).state t) i ≤ Y)
    (hw : ∀ i j, |mindRelation ((reference P D).state t) i j| ≤ K) (i : Fin N) :
    (reference P D).target i t ≤ N*K*Y := by
  have hY : 0 ≤ Y := ((reference_caps P D t ht).1 i).1.trans (hx i)
  have hp := neutral_prediction_bound ((reference P D).state t) hK hY
    (fun j ↦ by rw [abs_of_nonneg ((reference_caps P D t ht).1 j).1]; exact hx j) hw i
  let J := neutralInputs (D.input t) ((reference P D).state t)
  have hJ : ∀ j, 0 ≤ J j := neutral_inputs_nonnegative _ _
  have hi : J i ≤ N*K*Y := by
    dsimp [J,neutralInputs]
    rw [hu]
    simp only [Pi.zero_apply,zero_add]
    apply max_le
    · exact (le_abs_self _).trans hp
    · positivity
  have hpool : 1 ≤ pool 1 J := by
    unfold pool
    linarith [Finset.sum_nonneg (fun j (_ : j∈Finset.univ) ↦ hJ j)]
  rw [reference_target P D t ht]
  change max (J i/pool 1 J-P.m^2) 0 ≤ N*K*Y
  apply max_le
  · have hd := div_le_self (hJ i) hpool
    nlinarith [sq_nonneg P.m]
  · positivity

theorem reference_blank_decay {a t K : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hK : 0 ≤ K) (hNK : N * K < 1)
    (hu : ∀ s ∈ Ioc a t, D.input s = 0)
    (hw : ∀ s ∈ Ioc a t, ∀ i j, |mindRelation ((reference P D).state s) i j| ≤ K) :
    ∀ i,mindActivity ((reference P D).state t) i ≤ Real.exp (-(1-N*K)*(t-a)) := by
  have hh := activity_feedback_blank (reference P D) ha hat
    (X := 1) (k := N*K) (c := 0) (b := 0) (by norm_num) (by positivity)
    hNK le_rfl le_rfl
    (fun i ↦ ((reference_caps P D a ha).1 i).2.trans (by nlinarith [sq_nonneg P.m]))
    (fun _ _ _ ↦ by change |(0:ℝ)-0| ≤ 0; norm_num)
    (fun s hs Y hy i ↦ by
      simpa only [add_zero] using reference_blank_target P D (ha.trans hs.1.le) hK
        (hu s hs) hy (hw s hs) i)
  simpa only [reference,InputProgram.nativeReference,canonicalPresenceData,
    EquationInstance.drift,mind,activity,neg_mul,one_mul,zero_mul,zero_add,
    zero_div,add_zero,mul_zero] using hh

end
end MindFormal.A595Carried.Omission
