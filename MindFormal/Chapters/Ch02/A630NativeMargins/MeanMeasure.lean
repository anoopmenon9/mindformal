import MindFormal.Chapters.Ch02.A630NativeMargins.MeanIdentity
import MindFormal.Tools.A630NativeMargins.PushMeasure
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration A674GeneralNoise Filter
open scoped NNReal Topology BigOperators

/-- A restricted signed measure is zero precisely when all its initial
intervals have zero mass. Endpoint cancellation alone does not suffice. -/
theorem restricted_signed_zero_iff {H : ℝ} (hH : 0 ≤ H) (s : SignedMeasure ℝ) :
    s.restrict (Icc 0 H) = 0 ↔ ∀ t ∈ Icc (0 : ℝ) H, s (Icc 0 t) = 0 := by
  have hi (t : ℝ) (ht : 0 ≤ t) : Iic t ∩ Icc (0 : ℝ) H = Icc 0 (min t H) := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
    tauto
  constructor
  · intro he t ht
    have hh := congrArg (fun v : SignedMeasure ℝ ↦ v (Iic t)) he
    simpa only [VectorMeasure.restrict_apply s measurableSet_Icc measurableSet_Iic,
      hi t ht.1, min_eq_left ht.2, zero_apply] using hh
  · intro he
    apply VectorMeasure.ext_of_generateFrom (range Iic)
    · rintro S ⟨t, rfl⟩
      rw [VectorMeasure.restrict_apply s measurableSet_Icc measurableSet_Iic, zero_apply]
      by_cases ht : 0 ≤ t
      · rw [hi t ht]
        exact he (min t H) ⟨le_min ht hH, min_le_right _ _⟩
      · have hempty : Iic t ∩ Icc (0 : ℝ) H = ∅ := by
          ext x
          simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false, not_and]
          intro hxt h0x _
          exact ht (h0x.trans hxt)
        rw [hempty, VectorMeasure.empty]
    · exact borel_eq_generateFrom_Iic ℝ
    · exact isPiSystem_Iic
    · rw [VectorMeasure.restrict_apply s measurableSet_Icc MeasurableSet.univ, univ_inter,
        zero_apply]
      exact he H ⟨hH, le_rfl⟩

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def nativeMeanPushStieltjes (floor : FloorOnly E) (a : A) (i : Fin (N a))
    (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2) :
    StieltjesFunction ℝ :=
  pushStieltjes H.coe_nonneg (meanPush E a i)
    (meanPush_continuousOn E floor a i H initial bound)
    (meanPush_monotoneOn E floor a i H initial bound)

def nativeMeanPushMeasure (floor : FloorOnly E) (a : A) (i : Fin (N a))
    (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2) :
    Measure ℝ := (nativeMeanPushStieltjes E floor a i H initial bound).measure.restrict (Icc 0 H)

instance nativeMeanPushMeasure_finite (floor : FloorOnly E) (a : A) (i : Fin (N a))
    (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2) :
    IsFiniteMeasure (nativeMeanPushMeasure E floor a i H initial bound) := by
  refine ⟨?_⟩
  rw [nativeMeanPushMeasure, Measure.restrict_apply_univ]
  dsimp only [nativeMeanPushStieltjes]
  rw [pushStieltjes_cumulative H.coe_nonneg (meanPush E a i) _ _
    (meanPush_zero E floor a i) ⟨H.coe_nonneg, le_rfl⟩]
  exact ENNReal.ofReal_lt_top

/-- The actual restricted signed discrepancy ν(E target-reference)dt+dEK.
The Stieltjes part is constructed from the physical minimal floor push. -/
def signedMeanBalance (floor : FloorOnly E) (a : A) (i : Fin (N a))
    (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2)
    (referenceTarget : ℝ → ℝ) : SignedMeasure ℝ :=
  ((volume : Measure ℝ).restrict (Icc (0 : ℝ) (H : ℝ))).withDensityᵥ
      (fun t ↦ (E.observed.member a).activity.ν * (meanTarget E a i t - referenceTarget t)) +
    (nativeMeanPushMeasure E floor a i H initial bound).toSignedMeasure

theorem signedMeanBalance_cumulative (floor : FloorOnly E) (a : A) (i : Fin (N a))
    (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2)
    (referenceTarget : ℝ → ℝ) (hr : IntervalIntegrable referenceTarget volume 0 H)
    {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) :
    signedMeanBalance E floor a i H initial bound referenceTarget (Icc 0 t) =
      (∫ s in (0 : ℝ)..t, (E.observed.member a).activity.ν *
        (meanTarget E a i s - referenceTarget s)) + meanPush E a i t := by
  have hd := ((meanTarget_integrable E a i H).sub hr).const_mul (E.observed.member a).activity.ν
  have hi : IntegrableOn (fun s ↦ (E.observed.member a).activity.ν *
      (meanTarget E a i s - referenceTarget s)) (Icc 0 (H : ℝ)) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le H.coe_nonneg).mp hd
  rw [signedMeanBalance, add_apply,
    withDensityᵥ_apply hi measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc_right ht.2),
    Measure.toSignedMeasure_apply_measurable measurableSet_Icc,
    measureReal_def, nativeMeanPushMeasure,
    Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc_right ht.2)]
  dsimp only [nativeMeanPushStieltjes]
  rw [pushStieltjes_cumulative H.coe_nonneg (meanPush E a i) _ _
    (meanPush_zero E floor a i) ht]
  have hk : 0 ≤ meanPush E a i t := by
    have hm := meanPush_monotoneOn E floor a i H initial bound ⟨le_rfl, H.coe_nonneg⟩ ht ht.1
    rwa [meanPush_zero E floor a i] at hm
  rw [ENNReal.toReal_ofReal hk, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht.1]

end
end MindFormal.A630NativeMargins
