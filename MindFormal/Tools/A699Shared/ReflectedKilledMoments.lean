import MindFormal.Tools.A699Shared.StoppedCosine
import MindFormal.Tools.A699Shared.StoppedUnitRow
import MindFormal.Tools.A699Shared.StoppedFloor
import MindFormal.Tools.BrownianAbsorption.PathEvent
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

/-- Killed cosine moments of the constructed zero-floor reflected
Brownian path, from every nonnegative entering position below the absorbing
level. The physical first hit stops the original unit source row. Itô
derives the heat eigenvalue, while first-hit contact removes the killed
paths. Neither an absorbed transition kernel nor its moments are assumed. -/
theorem reflected_killed_cosine (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (H : ℝ≥0)
    {z l : ℝ} (hz : 0 ≤ z) (hzl : z ≤ l) (k : ℝ) (hkl : cosineTest k l = 0) :
    (∫ ω in BrownianAbsorption.tube
        (fun t ω ↦ reflectedBrownianPath z (fun s ↦ B () s ω) (hc ω) t) H l,
      cosineTest k (reflectedBrownianPath z (fun s ↦ B () s ω) (hc ω) H) ∂μ) =
      Real.exp (-(k ^ 2 / 2) * H) * cosineTest k z := by
  let R : ℝ≥0 → Ω → ℝ := fun t ω ↦ reflectedBrownianPath z (fun s ↦ B () s ω) (hc ω) t
  let K : ℝ≥0 → Ω → ℝ := fun t ω ↦ reflectedBrownianPush z (fun s ↦ B () s ω) (hc ω) t
  have hRc : ∀ ω, Continuous fun t ↦ R t ω := fun ω ↦
    reflectedBrownianPath_continuous hz _ (hc ω)
  have hKc : ∀ ω, Continuous fun t ↦ K t ω := fun ω ↦
    reflectedBrownianPush_continuous hz _ (hc ω)
  have hRa : StronglyAdapted ℱ R := reflectedBrownianPath_adapted ℱ z _ hc (hB.adapted ())
  have hKa : StronglyAdapted ℱ K := reflectedBrownianPush_adapted ℱ z _ hc (hB.adapted ())
  have hR0 (ω : Ω) : R 0 ω = z := reflectedBrownianPath_zero hz _ (hc ω)
  have hRp (t : ℝ≥0) (ω : Ω) : 0 ≤ R t ω := reflectedBrownianPath_nonneg hz _ (hc ω) t
  let τ := cappedLevelHit R l H
  have hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)) :=
    isStoppingTime_cappedLevelHit hRa hRc l H
  have hτH (ω : Ω) : τ ω ≤ H := cappedLevelHit_le R l H ω
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ R (min t (τ ω)) ω
  let Q : ℝ≥0 → Ω → ℝ := fun t ω ↦ K (min t (τ ω)) ω
  have hZe : Z = stoppedProcess R (fun ω ↦ (τ ω : WithTop ℝ≥0)) := by
    funext t ω
    simp only [Z, stoppedProcess, ← WithTop.coe_min]
    rfl
  have hQe : Q = stoppedProcess K (fun ω ↦ (τ ω : WithTop ℝ≥0)) := by
    funext t ω
    simp only [Q, stoppedProcess, ← WithTop.coe_min]
    rfl
  have hZa : StronglyAdapted ℱ Z := hZe ▸ hRa.stoppedProcess hRc hτ
  have hQa : StronglyAdapted ℱ Q := hQe ▸ hKa.stoppedProcess hKc hτ
  have hZc (ω : Ω) : Continuous fun t ↦ Z t ω :=
    (hRc ω).comp (continuous_id.min continuous_const)
  have hQc (ω : Ω) : Continuous fun t ↦ Q t ω :=
    (hKc ω).comp (continuous_id.min continuous_const)
  have hQfloor (ω : Ω) := floor_push_stopped (hτH ω) (fun t ↦ R t ω) (fun t ↦ K t ω)
    (reflectedBrownianPush_local hz _ (hc ω) H).1
    (reflectedBrownianPush_local hz _ (hc ω) H).2
  have hcontact (ω : Ω) (hh : ∃ t ≤ H, l ≤ R t ω) : R (τ ω) ω = l :=
    cappedLevelHit_contact (hRc ω) ((hR0 ω).trans_le hzl) hh
  have hkilled : ∀ ω, ∀ s ∈ Icc 0 H, (τ ω : WithTop ℝ≥0) < s → cosineTest k (Z s ω) = 0 := by
    intro ω s hs ht
    have ht' : τ ω < s := WithTop.coe_lt_coe.1 ht
    have hh : ∃ t ≤ H, l ≤ R t ω := by
      by_contra hn
      have he : τ ω = H := cappedLevelHit_eq_of_no_hit (hRc ω) hn
      rw [he] at ht'
      exact (not_lt_of_ge hs.2) ht'
    change cosineTest k (R (min s (τ ω)) ω) = 0
    rw [min_eq_right ht'.le, hcontact ω hh, hkl]
  have hm := stopped_cosine_moment hB H (stoppedUnitRow H hτ) z k Q Z
    (fun ω ↦ (τ ω : WithTop ℝ≥0))
    (by
      filter_upwards [stoppedUnitRow_integral hB H hτ hτH] with ω hr s
      rw [hr s]
      dsimp only [Q, Z, K, reflectedBrownianPush, R]
      ring)
    (fun s ↦ ((hQa s).mono (ℱ.le s)).measurable)
    (hZa.isStronglyPredictable_of_leftContinuous (fun ω _ ↦ (hZc ω).continuousWithinAt))
    (Eventually.of_forall hZc)
    (Eventually.of_forall fun ω ↦ by
      change R (min 0 (τ ω)) ω = z
      simpa only [min_eq_left (show (0 : ℝ≥0) ≤ τ ω from bot_le)] using hR0 ω)
    (Eventually.of_forall fun ω ↦ (hQc ω).continuousOn)
    (Eventually.of_forall fun ω ↦ (hQfloor ω).1)
    (Eventually.of_forall fun ω ↦ (hQfloor ω).2)
    (Eventually.of_forall fun ω s _ ↦ hRp _ ω)
    (stoppedUnitRow_energy_sections H hτ) (Eventually.of_forall hkilled)
  let A := BrownianAbsorption.tube R H l
  have hA : MeasurableSet A := BrownianAbsorption.measurableSet_tube
    (fun t ↦ ((hRa t).mono (ℱ.le t)).measurable) hRc H l
  have he (ω : Ω) : A.indicator (fun ω ↦ cosineTest k (R H ω)) ω = cosineTest k (Z H ω) := by
    by_cases hω : ω ∈ A
    · have hn : ¬∃ t ≤ H, l ≤ R t ω := by
        rintro ⟨t, ht, hl⟩
        exact (not_le_of_gt (hω t ht)) (hl.trans (le_abs_self _))
      have he : τ ω = H := cappedLevelHit_eq_of_no_hit (hRc ω) hn
      simp only [indicator_of_mem hω, Z, he, min_self]
    · have hh : ∃ t ≤ H, l ≤ R t ω := by
        by_contra hn
        apply hω
        intro t ht
        rw [abs_of_nonneg (hRp t ω)]
        exact lt_of_not_ge (fun h ↦ hn ⟨t, ht, h⟩)
      rw [indicator_of_notMem hω]
      change 0 = cosineTest k (R (min H (τ ω)) ω)
      rw [min_eq_right (hτH ω), hcontact ω hh, hkl]
  change (∫ ω in A, cosineTest k (R H ω) ∂μ) = _
  rw [← integral_indicator hA, integral_congr_ae (Eventually.of_forall he)]
  exact hm

end
end MindFormal.A699Shared
