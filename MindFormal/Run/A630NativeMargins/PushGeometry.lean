import MindFormal.Run.A630NativeMargins.PushMoments
import MindFormal.Run.A678NativeEncounter.Group
import Mathlib.MeasureTheory.Measure.Stieltjes

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration A674GeneralNoise
open scoped NNReal Topology
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit [Fintype J] in
theorem native_push_mono (floor : FloorOnly E) (a : A) (i : Fin (N a)) :
    ∀ᵐ ω ∂μ, Monotone (fun t ↦ nativePush E a i t ω) ∧ nativePush E a i 0 ω = 0 := by
  filter_upwards [E.normal.net, E.normal.lower_monotone, E.normal.upper_absent,
    E.normal.zero] with ω hn hm hu hz
  have he (t) : nativePush E a i t ω = E.normal.lower a t ω (.inr (.inl i)) := by
    change E.observed.push a t ω (.inr (.inl i)) = _
    rw [hn]
    simp only [Pi.sub_apply, hu a _ (floor.upper a _) t, sub_zero]
  refine ⟨fun s t hst ↦ ?_, ?_⟩
  · dsimp only
    rw [he, he]
    exact hm a _ hst
  · rw [he, (hz a).1]
    rfl

omit [Fintype J] in
theorem native_target_integrable (a : A) (i : Fin (N a)) (t : ℝ≥0) :
    Integrable (fun ω ↦ GivenCompleteHistory.target E.observed a t ω i) μ := by
  apply Integrable.of_bound (native_target_measurable E a i t).aestronglyMeasurable
    (1 - (E.observed.member a).activity.g)
  apply Filter.Eventually.of_forall
  intro ω
  have h := assembledTarget_bounds (E.observed.member a).drift
    (E.observed.input t ω a) (E.observed.rawMode t ω a) (E.observed.path a t ω) i
  change 0 ≤ GivenCompleteHistory.target E.observed a t ω i ∧
    GivenCompleteHistory.target E.observed a t ω i < 1 - (E.observed.member a).activity.g at h
  simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2.le

def meanActivity (a : A) (i : Fin (N a)) (t : ℝ) : ℝ :=
  ∫ ω, nativeActivity E a i t.toNNReal ω ∂μ

def meanPush (a : A) (i : Fin (N a)) (t : ℝ) : ℝ :=
  ∫ ω, nativePush E a i t.toNNReal ω ∂μ

def meanTarget (a : A) (i : Fin (N a)) (t : ℝ) : ℝ :=
  ∫ ω, GivenCompleteHistory.target E.observed a t.toNNReal ω i ∂μ

theorem meanActivity_continuousOn (a : A) (i : Fin (N a)) (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2) :
    ContinuousOn (meanActivity E a i) (Icc 0 (H : ℝ)) := by
  obtain ⟨hm, hb⟩ := native_activity_moments E a i H initial bound
  apply continuousOn_of_dominated (bound := activityEnvelope E a i H x₀)
  · intro t ht
    exact (native_activity_memLp E a i H initial bound t.toNNReal
      (Real.toNNReal_le_iff_le_coe.mpr ht.2)).aestronglyMeasurable
  · intro t ht
    filter_upwards [hb] with ω hω
    exact hω t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)
  · exact hm.integrable (by norm_num)
  · apply Filter.Eventually.of_forall
    intro ω
    change ContinuousOn (fun t : ℝ ↦ E.observed.path a t.toNNReal ω (.inr (.inl i))) _
    exact (((continuous_apply (.inr (.inl i))).comp (E.observed.continuous a ω)).comp
      continuous_real_toNNReal).continuousOn

theorem meanPush_continuousOn (floor : FloorOnly E) (a : A) (i : Fin (N a))
    (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2) :
    ContinuousOn (meanPush E a i) (Icc 0 (H : ℝ)) := by
  have hi := native_push_integrable E a i H initial bound
  apply continuousOn_of_dominated (bound := nativePush E a i H)
  · intro t _
    exact ((native_push_joint E a i).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · intro t ht
    filter_upwards [native_push_mono E floor a i] with ω hω
    have h0 := hω.1 (show (0 : ℝ≥0) ≤ t.toNNReal from bot_le)
    dsimp only at h0
    rw [hω.2] at h0
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hω.1 (Real.toNNReal_le_iff_le_coe.mpr ht.2)
  · exact hi
  · apply Filter.Eventually.of_forall
    intro ω
    change ContinuousOn (fun t : ℝ ↦ E.observed.push a t.toNNReal ω (.inr (.inl i))) _
    exact (((continuous_apply (.inr (.inl i))).comp (E.observed.push_continuous a ω)).comp
      continuous_real_toNNReal).continuousOn

end
end MindFormal.A630NativeMargins
