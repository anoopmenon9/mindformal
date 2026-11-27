import MindFormal.Example.A617Judgment.SupportFamily
import MindFormal.Run.PhysicalGlobalPath
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} (P : Parameters d)
namespace Parameters

theorem regular : PresenceIndependentRegularity P.mind.drift := by
  let A := PageFamily.admission P.auxiliary
  refine { A.regular with
    drive := fun q _ ↦ lipschitzOnBalls_of_locallyLipschitz
      (drive_branch_locallyLipschitz P.ε P.Ls q) _
    residue := lipschitzOnBalls_of_locallyLipschitz (LipschitzWith.const (0 : ℝ)).locallyLipschitz _
    reward := lipschitzOnBalls_of_locallyLipschitz
      P.fullDelivery.toContinuousLinearMap.lipschitzWith.locallyLipschitz _
    gain := lipschitzOnBalls_of_locallyLipschitz (LipschitzWith.const P.m).locallyLipschitz _
    drive_growth := ?_
    reward_growth := primitiveGrowth_of_lipschitz
        P.fullDelivery.toContinuousLinearMap.lipschitzWith _
    gain_bound := ⟨P.m,P.m_pos.le,fun _ _ ↦ (abs_of_pos P.m_pos).le⟩ }
  refine ⟨P.ε+P.Ls+1,by linarith [P.ε_pos,P.Ls_pos],fun u hu q hq v ↦ ?_⟩
  have hb := drive_bounds P.ε_pos.le P.Ls_pos.le hu hq v
  change |drive P.ε P.Ls u q v| ≤ (P.ε+P.Ls+1)*(1+u+‖v‖)
  rw [abs_of_nonneg hb.1]
  nlinarith [norm_nonneg v,mul_nonneg (by linarith [P.ε_pos,P.Ls_pos] :
    0 ≤ P.ε+P.Ls) (norm_nonneg v),P.ε_pos,P.Ls_pos]

theorem attention_lipschitz : LipschitzWith 1
    (fun z : NativeReadState 2 Unit ↦ z.val.1) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  change ‖z.val.1-w.val.1‖ ≤ 1*‖z.val-w.val‖
  simpa only [one_mul,Prod.fst_sub] using norm_fst_le (z.val-w.val)

theorem output_lipschitz : LipschitzWith ‖P.outputMap‖₊
    (fun z : NativeReadState 2 Unit ↦ P.outputMap z.val) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  change ‖P.outputMap z.val-P.outputMap w.val‖ ≤ ‖P.outputMap‖*‖z.val-w.val‖
  rw [← map_sub]
  exact P.outputMap.le_opNorm _

theorem attention_growth : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : NativeReadState 2 Unit,
    |z.val.1| ≤ K*(1+‖z.val‖) := by
  refine ⟨1,by norm_num,fun z ↦ ?_⟩
  have h := norm_fst_le z.val
  simpa only [Real.norm_eq_abs,one_mul] using h.trans (by linarith)

theorem output_growth : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : NativeReadState 2 Unit,
    |P.outputMap z.val| ≤ K*(1+‖z.val‖) := by
  refine ⟨‖P.outputMap‖,norm_nonneg _,fun z ↦ ?_⟩
  have hh := P.outputMap.le_opNorm z.val
  rw [Real.norm_eq_abs] at hh
  nlinarith [norm_nonneg P.outputMap]

/-- Admission of S12 for every finite primitive parameter choice. The
input dependence of activity noise is retained; every scalar value writer
and every signed relation row has its own positive source. -/
theorem admission : InstanceAdmission P.mind := by
  let A := PageFamily.admission P.auxiliary
  have ha := attention_lipschitz
  have ho := P.output_lipschitz
  refine { A with
    horizon_positive := fun _ ↦ P.τ_pos
    horizon_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    learning_positive := fun _ ↦ P.η_pos
    primary_sensed := fun _ _ ↦ Finset.mem_univ _
    regular := P.regular
    drive_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz
      (drive_locallyLipschitz P.ε P.Ls) _
    residue_growth := primitiveGrowth_of_lipschitz (LipschitzWith.const (0 : ℝ)) _
    delivery_lipschitz := lipschitzOnBalls_of_locallyLipschitz
      P.deliveryMap.toContinuousLinearMap.lipschitzWith.locallyLipschitz _
    delivery_growth := primitiveGrowth_of_lipschitz
        P.deliveryMap.toContinuousLinearMap.lipschitzWith _
    attention_bounded_lipschitz := fun _ _ ↦ ⟨1,ha.lipschitzOnWith⟩
    output_bounded_lipschitz := fun _ _ ↦ ⟨_,ho.lipschitzOnWith⟩
    attention_lipschitz := ha.locallyLipschitz
    output_lipschitz := ho.locallyLipschitz
    attention_growth := attention_growth
    output_growth := P.output_growth
    drive_nonnegative := fun u hu q hq v ↦ (drive_bounds P.ε_pos.le P.Ls_pos.le hu hq v).1
    drive_input_monotone := ?_
    drive_attended := ?_
    drive_magnitude_monotone := ?_
    drive_magnitude_bounded := ?_
    drive_zero := fun _ ↦ by simp [mind,drive]
    gain_positive := fun _ _ ↦ P.m_pos
    gain_monotone := fun _ _ _ _ _ ↦ le_rfl
    delivery_nonnegative := ?_
    delivery_zero := P.deliveryMap.map_zero
    attention_activity_monotone := fun _ _ _ h ↦ h
    attention_value_monotone := fun _ _ ↦ Or.inl (fun _ _ _ _ _ ↦ le_rfl)
    output_activity_monotone := ?_
    output_value_monotone := ?_
    amplitude_lipschitz := lipschitzOnBalls_of_locallyLipschitz P.loading_locallyLipschitz _
    amplitude_growth := ?_
    activity_amplitude_bounded := ?_
    activity_noise_present := ?_
    relation_noise_present := ?_
    value_noise_present := ?_
    trace_noise_zero := fun _ _ _ _ ↦ rfl }
  · intro q hq v u hu w hw huw
    change drive P.ε P.Ls u q v ≤ drive P.ε P.Ls w q v
    unfold drive
    exact add_le_add (mul_le_mul_of_nonneg_right huw
      (by linarith [P.ε_pos,(salience_bounds P.Ls_pos.le v).1])) le_rfl
  · intro u hu v
    change drive P.ε P.Ls u 0 v < drive P.ε P.Ls u 1 v
    unfold drive
    linarith
  · intro u hu q hq v w hv
    change drive P.ε P.Ls u q v ≤ drive P.ε P.Ls u q w
    unfold drive
    exact add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add_right (salience_mono P.Ls v w hv) P.ε) hu) le_rfl
  · intro u hu q hq v b t
    refine ⟨u*(P.ε+P.Ls)+1/8,fun r ↦ ?_⟩
    have h := drive_bounds P.ε_pos.le P.Ls_pos.le hu hq
      (Function.update v b (Function.update (v b) t r))
    change |drive P.ε P.Ls u q _| ≤ _
    fin_cases b <;> cases t <;>
      simpa [drive,salience,Function.update] using (abs_of_nonneg h.1).le.trans h.2
  · intro u hu b
    change P.dp⁻¹*u ⟨primaryPort d b,primaryPort_mem d b⟩ ≥ 0
    exact mul_nonneg (inv_pos.mpr P.dp_pos).le (hu _)
  · intro v x y hxy
    change (x : ℝ)+P.cv*v 1 () ≤ (y : ℝ)+P.cv*v 1 ()
    exact add_le_add hxy le_rfl
  · intro b t
    left
    intro x v r s hrs
    fin_cases b <;> cases t
    · simp [mind,outputMap_apply,Function.update]
    · simpa [mind,outputMap_apply,Function.update] using
        add_le_add (le_rfl : (x : ℝ) ≤ x) (mul_le_mul_of_nonneg_left hrs P.cv_pos.le)
  · refine ⟨P.noiseCeiling,P.noiseCeiling_pos.le,fun z _ ↦ ?_⟩
    exact (P.loading_norm_bound z).trans (by nlinarith [norm_nonneg z,P.noiseCeiling_pos])
  · refine ⟨P.noiseCeiling,fun z _ i ↦ ?_⟩
    exact ((norm_le_pi_norm (P.loading z) (.inr (.inl i))).trans (P.loading_norm_bound z))
  · intro z _ i hn
    have h := congrFun hn (.inr (.inl i))
    exact (P.noise_nonzero z).1 i |>.ne' h
  · intro z _ i j hn
    have h := congrFun hn (.inl (i,j))
    exact ((P.noise_nonzero z).2.1 i j).ne' h
  · intro z _ i t hn
    have ht : t=() := Subsingleton.elim _ _
    subst t
    have h := congrFun (congrFun hn 0) (.inr (.inr (.inl (i,0,()))))
    exact ((P.noise_nonzero z).2.2 i 0).ne' h

end Parameters
end
end MindFormal.A617Judgment.SupportLearning
