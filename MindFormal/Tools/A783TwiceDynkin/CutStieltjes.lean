import MindFormal.Tools.A783TwiceDynkin.Stieltjes
import MindFormal.Tools.GroupsWorld.TimeVariation
set_option linter.style.header false

/-! The finite-variation part of Itô's formula, read from a cut `c` to a later time `τ`.

A finite-variation path `A` which, between `c` and `τ`, is a drift integral `∫ b` plus a push `K`
that is nondecreasing and flat wherever the read's gradient `g` is nonzero, gives: the Stieltjes
integral of `g` against `A` stopped at `τ`, minus the one against `A` stopped at `c`, is exactly
`∫_{(c,τ]} g b`. The push contributes nothing. This is the pathwise core of the first generator
application; it carries the normal-derivative condition of a reflecting face into the identity. -/

namespace MindFormal.A783TwiceDynkin
noncomputable section
open MeasureTheory Filter Topology Set
open StieltjesParts GroupsWorld
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

theorem min_max_mem {c τ : ℝ≥0} (hc : c ≤ τ) (s : ℝ≥0) : max c (min s τ) ∈ Icc c τ :=
  ⟨le_max_left _ _, max_le hc (min_le_right _ _)⟩

/-- The drift part of the cut window as a time primitive. -/
theorem cut_drift_primitive {T c τ : ℝ≥0} {b : ℝ≥0 → ℝ} {s : ℝ≥0} (hs : s ≤ T) :
    timePrimitive T ((Ioc c τ).indicator b) s =
      ∫ r in Ioc c (max c (min s τ)), b r ∂timeMeasure := by
  have hset : Ioc 0 s ∩ Ioc c τ = Ioc c (max c (min s τ)) := by
    ext r
    simp only [mem_inter_iff, mem_Ioc, le_max_iff, le_min_iff]
    constructor
    · rintro ⟨⟨_, hrs⟩, hcr, hrτ⟩
      exact ⟨hcr, Or.inr ⟨hrs, hrτ⟩⟩
    · rintro ⟨hcr, h | ⟨hrs, hrτ⟩⟩
      · exact absurd (lt_of_lt_of_le hcr h) (lt_irrefl c)
      · exact ⟨⟨lt_of_le_of_lt bot_le hcr, hrs⟩, hcr, hrτ⟩
  rw [timePrimitive, min_eq_left hs, setIntegral_indicator measurableSet_Ioc, hset]


/-- **The Stieltjes part of the window identity.** -/
theorem stieltjes_cut {T c τ : ℝ≥0} (hc : c ≤ τ) (hτ : τ ≤ T)
    {A g b K : ℝ≥0 → ℝ} (hA : Continuous A) (hAv : BoundedVariationOn A (Icc 0 T))
    (hg : Continuous g) (hb : ContinuousOn b (Icc c τ)) (hK : Continuous K)
    (hAeq : ∀ s, c ≤ s → s ≤ τ → A s - A c = (∫ r in Ioc c s, b r ∂timeMeasure) + (K s - K c))
    (hmono : MonotoneOn K (Icc c τ))
    (hflat : ∀ u v, c ≤ u → u ≤ v → v ≤ τ → (∀ r ∈ Icc u v, g r ≠ 0) → K u = K v) :
    localIntegral T (fun s ↦ A (min s τ)) (fun s ↦ g (min s τ)) -
        localIntegral T (fun s ↦ A (min s c)) (fun s ↦ g (min s c)) =
      ∫ r in Ioc c τ, g r * b r ∂timeMeasure := by
  have hcT : c ≤ T := hc.trans hτ
  have hbi : IntegrableOn b (Ioc c τ) timeMeasure :=
    (hb.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  set v : ℝ≥0 → ℝ := (Ioc c τ).indicator b
  have hv : IntegrableOn v (Ioc 0 T) timeMeasure :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr hbi).integrableOn
  let m : ℝ≥0 → ℝ≥0 := fun s ↦ max c (min s τ)
  have hmdef : ∀ s, m s = max c (min s τ) := fun _ ↦ rfl
  have hmc : Continuous m := continuous_const.max (continuous_id.min continuous_const)
  have hmm : Monotone m := fun _ _ h ↦ max_le_max le_rfl (min_le_min_right _ h)
  set Kd : ℝ≥0 → ℝ := fun s ↦ K (m s) - K c
  set D : ℝ≥0 → ℝ := timePrimitive T v
  set Ac : ℝ≥0 → ℝ := fun s ↦ A (min s c)
  set W : ℝ≥0 → ℝ := fun s ↦ A (min s τ) - A (min s c)
  set gτ : ℝ≥0 → ℝ := fun s ↦ g (min s τ)
  have hgτ : Continuous gτ := hg.comp (continuous_id.min continuous_const)
  have hmap : ∀ {t : ℝ≥0}, t ≤ T → MapsTo (fun s : ℝ≥0 ↦ min s t) (Icc 0 T) (Icc 0 T) :=
    fun ht s _ ↦ ⟨bot_le, (min_le_right s _).trans ht⟩
  have hbvstop : ∀ {t : ℝ≥0}, t ≤ T → BoundedVariationOn (fun s ↦ A (min s t)) (Icc 0 T) :=
    fun ht ↦ ne_top_of_le_ne_top hAv (eVariationOn.comp_le_of_monotoneOn A (fun s ↦ min s _)
      (fun _ _ _ _ hab ↦ min_le_min_right _ hab) (hmap ht))
  have hAc : Continuous Ac := hA.comp (continuous_id.min continuous_const)
  have hAτ : Continuous (fun s ↦ A (min s τ)) := hA.comp (continuous_id.min continuous_const)
  have hWv : BoundedVariationOn W (Icc 0 T) := by
    have hneg := LipschitzWith.id.neg.comp_boundedVariationOn (hbvstop hcT)
    exact boundedVariationOn_add_real (hbvstop hτ) (by simpa [Function.comp_def] using hneg)
  -- the stopped integrator is the frozen one plus `W`
  have h1 : localIntegral T (fun s ↦ A (min s τ)) gτ = localIntegral T Ac gτ +
      localIntegral T W gτ := by
    rw [← localIntegral_add T (hbvstop hcT) hAc.continuousOn hWv
      (hAτ.sub hAc).continuousOn hgτ.continuousOn]
    congr 1
    funext s
    simp only [W]
    ring
  -- the frozen integrator does not see the integrand after the cut
  have h2 : localIntegral T Ac gτ = localIntegral T Ac (fun s ↦ g (min s c)) := by
    refine localIntegral_frozen_congr T hcT hAv hA.continuousOn hgτ.continuousOn
      (hg.comp (continuous_id.min continuous_const)).continuousOn fun s hs ↦ ?_
    simp only [gτ, min_eq_left hs, min_eq_left (hs.trans hc)]
  -- `W` is the drift primitive plus the push increment
  have hWeq : EqOn W (fun s ↦ D s + Kd s) (Icc 0 T) := by
    intro s hs
    simp only [W, D, Kd]
    rw [cut_drift_primitive hs.2, hmdef]
    by_cases hsc : s ≤ c
    · rw [min_eq_left (hsc.trans hc), max_eq_left hsc, min_eq_left hsc, Ioc_self,
        Measure.restrict_empty, integral_zero_measure]
      ring
    · push Not at hsc
      have hcm : c ≤ min s τ := le_min hsc.le hc
      rw [max_eq_right hcm, min_eq_right hsc.le, hAeq _ hcm (min_le_right _ _)]
  have hKdc : Continuous Kd := (hK.comp hmc).sub continuous_const
  have hKdm : MonotoneOn Kd (Icc 0 T) := fun x _ y _ hxy ↦
    sub_le_sub_right (hmono (min_max_mem hc x) (min_max_mem hc y) (hmm hxy)) _
  have hKdv : BoundedVariationOn Kd (Icc 0 T) := by
    have h := hKdm.eVariationOn_eq (left_mem_Icc.mpr (bot_le : (0 : ℝ≥0) ≤ T))
      (right_mem_Icc.mpr (bot_le : (0 : ℝ≥0) ≤ T))
    rw [inter_self] at h
    change eVariationOn Kd (Icc 0 T) ≠ ⊤
    rw [h]
    exact ENNReal.ofReal_ne_top
  have h3 : localIntegral T W gτ = localIntegral T D gτ + localIntegral T Kd gτ := by
    rw [localIntegral_congr T gτ hWeq]
    exact localIntegral_add T (timePrimitive_boundedVariation T v hv)
      (timePrimitive_continuous T v hv).continuousOn hKdv hKdc.continuousOn hgτ.continuousOn
  -- the push contributes nothing
  have h4 : localIntegral T Kd gτ = 0 := by
    refine localIntegral_flat_zero T hKdm hKdc.continuousOn hgτ.continuousOn
      fun u w huw hwT hne ↦ ?_
    simp only [Kd]
    by_cases heq : m u = m w
    · rw [heq]
    · have huτ : u ≤ τ := by
        by_contra h
        push Not at h
        apply heq
        simp only [m, min_eq_right h.le, min_eq_right (h.le.trans huw)]
      have hlt : m u < m w := lt_of_le_of_ne (hmm huw) heq
      congr 1
      refine hflat (m u) (m w) (min_max_mem hc u).1 (hmm huw) (min_max_mem hc w).2
        fun r hr ↦ ?_
      have hru : u ≤ r := by
        have : u ≤ m u := by simp only [m, min_eq_left huτ]; exact le_max_right _ _
        exact this.trans hr.1
      have hrw : r ≤ w := by
        have hcw : c < min w τ := by
          by_contra h
          push Not at h
          have : m w = c := by simp only [m, max_eq_left h]
          have := (min_max_mem hc u).1
          rw [‹m w = c›] at hlt
          exact absurd hlt (not_lt.mpr this)
        have : m w = min w τ := by simp only [m, max_eq_right hcw.le]
        exact hr.2.trans (this ▸ min_le_left _ _)
      have hne' := hne r ⟨hru, hrw⟩
      have hrτ : r ≤ τ := hr.2.trans (min_max_mem hc w).2
      simpa only [gτ, min_eq_left hrτ] using hne'
  -- the drift contributes its time integral over `(c, τ]`
  have h5 : localIntegral T D gτ = ∫ r in Ioc c τ, g r * b r ∂timeMeasure := by
    rw [localIntegral_timePrimitive T v gτ hv hgτ.continuousOn]
    have hsub : Ioc c τ ⊆ Ioc 0 T := Ioc_subset_Ioc bot_le hτ
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    congr 1
    funext r
    simp only [v, indicator, gτ]
    by_cases hr : r ∈ Ioc c τ
    · simp only [hr, hsub hr, ite_true, min_eq_left hr.2]
    · by_cases hr' : r ∈ Ioc 0 T
      · simp only [hr, hr', ite_true, ite_false, mul_zero]
      · simp only [hr, hr', ite_false]
  rw [h1, h2, h3, h4, h5]
  ring

end
end MindFormal.A783TwiceDynkin
