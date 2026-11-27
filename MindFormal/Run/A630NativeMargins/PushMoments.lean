import MindFormal.Run.A630NativeMargins.TargetMeasurable

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableScopeRepair
open scoped NNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def activityWriter (a : A) (i : Fin (N a)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (E.observed.member a).activity.ν *
    (GivenCompleteHistory.target E.observed a t ω i - nativeActivity E a i t ω)

/-- Joint integrability of the actual activity writer is a consequence
of its globally bounded target and the derived maximal activity moment. -/
theorem activity_writer_integrable (a : A) (i : Fin (N a)) (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2) :
    Integrable (fun z : ℝ≥0 × Ω ↦ activityWriter E a i z.1 z.2)
      ((timeMeasure.restrict (Ioc 0 H)).prod μ) := by
  let τ := timeMeasure.restrict (Ioc 0 H)
  let : IsFiniteMeasure τ :=
    inferInstanceAs (IsFiniteMeasure (MathFin.ItoIntegralCLM.timeMeasure_T H))
  obtain ⟨hm, hb⟩ := native_activity_moments E a i H initial bound
  have hdom : Integrable (fun ω ↦ (E.observed.member a).activity.ν *
      ((1 - (E.observed.member a).activity.g) + activityEnvelope E a i H x₀ ω)) μ :=
    ((integrable_const _).add (hm.integrable (by norm_num))).const_mul _
  apply (hdom.comp_snd τ).mono'
    (((native_target_joint E a i τ).sub (native_activity_joint E a i).aemeasurable).const_mul
      (E.observed.member a).activity.ν).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioc),
    Measure.quasiMeasurePreserving_snd.ae hb] with z ht hx
  have hT := assembledTarget_bounds (E.observed.member a).drift
    (E.observed.input z.1 z.2 a) (E.observed.rawMode z.1 z.2 a)
    (E.observed.path a z.1 z.2) i
  change 0 ≤ GivenCompleteHistory.target E.observed a z.1 z.2 i ∧
    GivenCompleteHistory.target E.observed a z.1 z.2 i <
      1 - (E.observed.member a).activity.g at hT
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_pos (E.observed.member a).activity.ν_pos]
  apply mul_le_mul_of_nonneg_left _ (E.observed.member a).activity.ν_pos.le
  apply (abs_sub _ _).trans
  apply add_le_add _ (hx z.1 ht.2)
  simpa only [abs_of_nonneg hT.1] using hT.2.le

/-- The actual physical push is integrable. Its integrability is proved
from I and the original innovation, rather than added to a mean identity. -/
theorem native_push_integrable (a : A) (i : Fin (N a)) (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2) :
    Integrable (nativePush E a i H) μ := by
  have hx := (native_activity_memLp E a i H initial bound H le_rfl).integrable (by norm_num)
  have hd := (activity_writer_integrable E a i H initial bound).swap.integral_prod_left
  have hn := (activity_innovation_mean_zero E a i H bound).1
  apply (((hx.sub (integrable_const x₀)).sub hd).sub hn).congr
  filter_upwards [initial] with ω h0
  dsimp only [Pi.sub_apply]
  rw [← h0]
  change nativeActivity E a i H ω - nativeActivity E a i 0 ω -
    (∫ s in Ioc 0 H, activityWriter E a i s ω ∂timeMeasure) -
      activityInnovation E a i H ω = nativePush E a i H ω
  simp only [activityInnovation, CompleteProjection.coordinateInnovation,
    nativeActivity, mindActivity, nativePush, CompleteProjection.writer,
    activityWriter, GivenCompleteHistory.target, GivenCompleteHistory.support,
    assembledDrift, EquationInstance.drift, Sum.elim_inr, Sum.elim_inl]
  ring

/-- Fubini and true centering give the ordinary integral form of the
actual mean equation. It will also identify its restricted signed measure. -/
theorem native_mean_integral (a : A) (i : Fin (N a)) (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2) :
    (∫ ω, nativeActivity E a i H ω ∂μ) = x₀ +
      (∫ t in Ioc 0 H, ∫ ω, activityWriter E a i t ω ∂μ ∂timeMeasure) +
        (∫ ω, nativePush E a i H ω ∂μ) := by
  have hd := activity_writer_integrable E a i H initial bound
  have hdx : Integrable (fun ω ↦ ∫ t in Ioc 0 H, activityWriter E a i t ω ∂timeMeasure) μ :=
    hd.swap.integral_prod_left
  have hk := native_push_integrable E a i H initial bound
  obtain ⟨hn, hn0⟩ := activity_innovation_mean_zero E a i H bound
  have he : nativeActivity E a i H =ᵐ[μ] fun ω ↦
      x₀ + (∫ t in Ioc 0 H, activityWriter E a i t ω ∂timeMeasure) +
        nativePush E a i H ω + activityInnovation E a i H ω := by
    filter_upwards [initial] with ω h0
    rw [← h0]
    simp only [activityInnovation, CompleteProjection.coordinateInnovation,
      nativeActivity, mindActivity, nativePush, CompleteProjection.writer,
      activityWriter, GivenCompleteHistory.target, GivenCompleteHistory.support,
      assembledDrift, EquationInstance.drift, Sum.elim_inr, Sum.elim_inl]
    ring
  have h1 := integral_add (((integrable_const x₀).add hdx).add hk) hn
  have h2 := integral_add ((integrable_const x₀).add hdx) hk
  have h3 := integral_add (integrable_const x₀) hdx
  simp only [Pi.add_apply] at h1 h2 h3
  rw [integral_congr_ae he, h1, h2, h3, integral_const, probReal_univ,
    smul_eq_mul, one_mul, hn0, add_zero]
  congr 2
  exact integral_integral_swap hd.swap

end
end MindFormal.A630NativeMargins
