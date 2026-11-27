import MindFormal.Chapters.Ch07Concepts.CoholdingCalendarState
import MindFormal.Chapters.Ch07Concepts.CoholdingControl
set_option linter.style.header false

namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal
open CoholdingExample AccessibleOutcome

variable {N : ℕ}

def calendarForcing (P : Parameters) (x : ℝ → Fin N → ℝ)
    (W : ℝ → RelationBank N) (U : Fin N → ℝ) (t : ℝ) : CoholdingExample.State N :=
  assembledDrift (extendMindData (coefficients N P 1)) U 0 (calendarState P x W t)

set_option maxHeartbeats 1000000 in
-- Unfold the complete calendar state once for the existing physical extension.
theorem calendarForcing_continuous (P : Parameters) {x : ℝ → Fin N → ℝ}
    {W : ℝ → RelationBank N} (U : Fin N → ℝ) (hx : Continuous x) (hW : Continuous W) :
    Continuous (calendarForcing P x W U) := by
  exact (assembledDrift_localLipschitz (extendMindData (coefficients N P 1))
    (extendMindData_regular _ (coefficientRegular N P))).continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk (calendarState_continuous P hx hW)))

theorem calendarForcing_eq (P : Parameters) (e : ℝ) {x : ℝ → Fin N → ℝ}
    (W : ℝ → RelationBank N) (U : Fin N → ℝ) (hx : Continuous x)
    {H X t : ℝ} (hX : 0 ≤ X) (ht : t ∈ Icc 0 H)
    (hxB : ∀ s ∈ Icc 0 H, ∀ i, x s i ∈ Icc 0 X) (hU : ∀ i, 0 ≤ U i) :
    calendarForcing P x W U t =
      assembledDrift (coefficients N P e) U 0 (calendarState P x W t) := by
  exact extendMindData_drift_eq (coefficients N P e) U 0 (calendarState P x W t)
    hU (by intro i; simp) (calendarState_physical P W hx hX ht hxB).2

def calendarActivityControl (P : Parameters) (x : ℝ → Fin N → ℝ)
    (W : ℝ → RelationBank N) (U : Fin N → ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  x t i - x 0 i - ∫ s in (0 : ℝ)..t, calendarForcing P x W U s (.inr (.inl i))

def calendarRawControl (P : Parameters) (x : ℝ → Fin N → ℝ)
    (W : ℝ → RelationBank N) (U : Fin N → ℝ) : Sources N → ℝ → ℝ
  | .inl _ => fun _ ↦ 0
  | .inr (.inl i) => calendarActivityControl P x W U i
  | .inr (.inr _) => fun _ ↦ 0

theorem calendarRawControl_zero (P : Parameters) (x : ℝ → Fin N → ℝ)
    (W : ℝ → RelationBank N) (U : Fin N → ℝ) (j : Sources N) :
    calendarRawControl P x W U j 0 = 0 := by
  rcases j with ij | (i | iba) <;> simp [calendarRawControl, calendarActivityControl]

theorem calendarActivityControl_ac (P : Parameters) {x : ℝ → Fin N → ℝ}
    {W : ℝ → RelationBank N} (U : Fin N → ℝ) {L : ℝ≥0}
    (hx : ∀ i, LipschitzWith L (fun t ↦ x t i)) (hW : Continuous W) (H : ℝ) (i : Fin N) :
    AbsolutelyContinuousOnInterval (calendarActivityControl P x W U i) 0 H := by
  have hxc : Continuous x := continuous_pi (fun i ↦ (hx i).continuous)
  have hf := (continuous_apply (.inr (.inl i))).comp (calendarForcing_continuous P U hxc hW)
  have hs : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ x 0 i) 0 H :=
    (LipschitzWith.const (x 0 i)).lipschitzOnWith.absolutelyContinuousOnInterval
  exact ((hx i).lipschitzOnWith.absolutelyContinuousOnInterval.sub hs).sub
    ((hf.intervalIntegrable 0 H).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)

/-- Full activity control has time-L² derivative on every finite
calendar. Its prescribed path is Lipschitz and the full native forcing
is compact-continuous; the bank is not assumed bounded in advance. -/
theorem calendarActivityControl_memLp (P : Parameters) {x : ℝ → Fin N → ℝ}
    {W : ℝ → RelationBank N} (U : Fin N → ℝ) {L : ℝ≥0}
    (hx : ∀ i, LipschitzWith L (fun t ↦ x t i)) (hW : Continuous W)
    (H : ℝ≥0) (i : Fin N) :
    MemLp (deriv (calendarActivityControl P x W U i)) 2
      (volume.restrict (Ioc (0 : ℝ) (H : ℝ))) := by
  let μ := volume.restrict (Ioc (0 : ℝ) (H : ℝ))
  have hxc : Continuous x := continuous_pi (fun i ↦ (hx i).continuous)
  have hf := (continuous_apply (.inr (.inl i))).comp (calendarForcing_continuous P U hxc hW)
  have hd : deriv (calendarActivityControl P x W U i) =ᵐ[μ]
      fun t ↦ deriv (fun t ↦ x t i) t - calendarForcing P x W U t (.inr (.inl i)) := by
    have ha := (hx i).lipschitzOnWith.absolutelyContinuousOnInterval (a := 0) (b := (H : ℝ))
    have hdiff : ∀ᵐ t ∂μ, DifferentiableAt ℝ (fun t ↦ x t i) t := by
      apply (ae_restrict_iff' measurableSet_Ioc).mpr
      filter_upwards [ha.ae_differentiableAt] with t ht hI
      exact ht (by rw [uIcc_of_le H.coe_nonneg]; exact ⟨hI.1.le, hI.2⟩)
    filter_upwards [hdiff] with t ht
    exact (((ht.hasDerivAt.sub_const (x 0 i)).sub
      (hf.integral_hasStrictDerivAt 0 t).hasDerivAt).deriv)
  have hdx : MemLp (deriv (fun t ↦ x t i)) 2 μ := by
    apply memLp_of_bounded (a := -(L : ℝ)) (b := (L : ℝ)) _
      (measurable_deriv _).aestronglyMeasurable 2
    exact Eventually.of_forall fun t ↦ abs_le.mp
      (by simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀ := t) (hx i))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  have hflp : MemLp (fun t ↦ calendarForcing P x W U t (.inr (.inl i))) 2 μ := by
    apply memLp_of_bounded (a := -M) (b := M) _ hf.aestronglyMeasurable 2
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [] with t ht
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hM t ⟨ht.1.le, ht.2⟩)
  exact (memLp_congr_ae hd).mpr (hdx.sub hflp)

theorem calendarRawControl_ac (P : Parameters) {x : ℝ → Fin N → ℝ}
    {W : ℝ → RelationBank N} (U : Fin N → ℝ) {L : ℝ≥0}
    (hx : ∀ i, LipschitzWith L (fun t ↦ x t i)) (hW : Continuous W)
    (H : ℝ) (j : Sources N) :
    AbsolutelyContinuousOnInterval (calendarRawControl P x W U j) 0 H := by
  rcases j with ij | (i | iba)
  · exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  · exact calendarActivityControl_ac P U hx hW H i
  · exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval

theorem calendarRawControl_memLp (P : Parameters) {x : ℝ → Fin N → ℝ}
    {W : ℝ → RelationBank N} (U : Fin N → ℝ) {L : ℝ≥0}
    (hx : ∀ i, LipschitzWith L (fun t ↦ x t i)) (hW : Continuous W)
    (H : ℝ≥0) (j : Sources N) :
    MemLp (deriv (calendarRawControl P x W U j)) 2
      (volume.restrict (Ioc (0 : ℝ) (H : ℝ))) := by
  have hz : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := funext fun t ↦ deriv_const t 0
  rcases j with ij | (i | iba)
  · simpa only [calendarRawControl, hz] using
      (memLp_const (0 : ℝ) (p := 2) (μ := volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
  · exact calendarActivityControl_memLp P U hx hW H i
  · simpa only [calendarRawControl, hz] using
      (memLp_const (0 : ℝ) (p := 2) (μ := volume.restrict (Ioc (0 : ℝ) (H : ℝ))))

end
end MindFormal.ConceptPreparation
