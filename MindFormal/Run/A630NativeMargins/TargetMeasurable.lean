import MindFormal.Run.A630NativeMargins.ActivityMoments
import MindFormal.Equations.PhysicalCoefficientRegularity

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

theorem native_activity_joint (a : A) (i : Fin (N a)) :
    Measurable (fun z : ℝ≥0 × Ω ↦ nativeActivity E a i z.1 z.2) := by
  exact (measurable_pi_apply (.inr (.inl i))).comp
    (measurable_path_eval.comp (measurable_fst.prodMk
      ((measurable_pathCode (E.observed.adapted a) (E.observed.continuous a)).comp
        measurable_snd)))

theorem native_push_joint (a : A) (i : Fin (N a)) :
    Measurable (fun z : ℝ≥0 × Ω ↦ nativePush E a i z.1 z.2) := by
  exact (measurable_pi_apply (.inr (.inl i))).comp
    (measurable_path_eval.comp (measurable_fst.prodMk
      ((measurable_pathCode (E.observed.push_adapted a) (E.observed.push_continuous a)).comp
        measurable_snd)))

private def targetAux (a : A) : MindDriftData (Fin (N a)) (n a) (V a) (Λ a) :=
  { (E.observed.member a).drift with presenceDerivative := fun _ _ ↦ 0 }

private theorem targetAux_regular (a : A) : PhysicalCoefficientRegularity (targetAux E a) := by
  have hd := (E.admitted a).regular
  exact ⟨hd.transform, hd.drive, hd.residue, hd.presence,
    fun _ _ ↦ ⟨0, (LipschitzWith.const _).lipschitzOnWith⟩, hd.reward, hd.response,
    hd.gain, hd.beta_nonnegative, hd.beta_le_one, hd.drive_growth, hd.reward_growth,
    hd.response_growth, hd.gain_bound⟩

private def extendedTarget (a : A) (i : Fin (N a)) (z : ℝ≥0 × Ω) : ℝ :=
  (E.observed.member a).activity.ν⁻¹ *
    assembledDrift (extendMindData (targetAux E a))
      (E.observed.input z.1 z.2 a) (E.observed.rawMode z.1 z.2 a)
      (E.observed.path a z.1 z.2) (.inr (.inl i)) + nativeActivity E a i z.1 z.2

private theorem extendedTarget_measurable (a : A) (i : Fin (N a)) :
    Measurable (extendedTarget E a i) := by
  have hu := (measurable_pi_apply a).comp
    (measurable_progressive_joint E.observed.input_progressive)
  have hq := (measurable_pi_apply a).comp
    (measurable_progressive_joint E.observed.rawMode_progressive)
  have hx := measurable_path_eval.comp (measurable_fst.prodMk
    ((measurable_pathCode (E.observed.adapted a) (E.observed.continuous a)).comp measurable_snd))
  exact (((measurable_pi_apply (.inr (.inl i))).comp
    ((assembledDrift_localLipschitz _ (extendMindData_regular _
      (targetAux_regular E a))).continuous.measurable.comp (hu.prodMk (hq.prodMk hx)))).const_mul
        (E.observed.member a).activity.ν⁻¹).add (native_activity_joint E a i)

private theorem extendedTarget_eq (a : A) (i : Fin (N a)) (t : ℝ≥0) (ω : Ω)
    (hp : PhysicalMindState (E.observed.path a t ω)) :
    extendedTarget E a i (t, ω) = GivenCompleteHistory.target E.observed a t ω i := by
  unfold extendedTarget
  rw [extendMindData_drift_eq _ _ _ _ (E.observed.input_nonnegative t ω a)
    (E.observed.rawMode_binary t ω a) hp.2]
  change (E.observed.member a).activity.ν⁻¹ *
    ((E.observed.member a).activity.ν *
      (GivenCompleteHistory.target E.observed a t ω i - nativeActivity E a i t ω)) +
        nativeActivity E a i t ω = _
  rw [← mul_assoc, inv_mul_cancel₀ (E.observed.member a).activity.ν_pos.ne',
    one_mul, sub_add_cancel]

/-- The full native target is jointly measurable up to the original
physical null set. No continuity of the switching focus process is used. -/
theorem native_target_joint (a : A) (i : Fin (N a)) (τ : Measure ℝ≥0) :
    AEMeasurable (fun z : ℝ≥0 × Ω ↦ GivenCompleteHistory.target E.observed a z.1 z.2 i)
      (τ.prod μ) := by
  apply (extendedTarget_measurable E a i).aemeasurable.congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae E.observed.physical] with z hz
  exact extendedTarget_eq E a i z.1 z.2 (hz a z.1)

theorem native_target_measurable (a : A) (i : Fin (N a)) (t : ℝ≥0) :
    AEMeasurable (fun ω ↦ GivenCompleteHistory.target E.observed a t ω i) μ := by
  apply ((extendedTarget_measurable E a i).comp
    ((measurable_const (a := t)).prodMk measurable_id)).aemeasurable.congr
  filter_upwards [E.observed.physical] with ω hp
  exact extendedTarget_eq E a i t ω (hp a t)

end
end MindFormal.A630NativeMargins
