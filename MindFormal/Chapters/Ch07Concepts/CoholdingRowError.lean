import MindFormal.Chapters.Ch07Concepts.CoholdingWriterVector
set_option linter.style.header false

namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory
open scoped BigOperators
open CoholdingExample CoholdingCertificate

variable {N : ℕ}

theorem heldVector_difference_spectral (m β U ai : ℝ) (a w v : Fin N → ℝ) :
    heldVector m β U ai a w - heldVector m β U ai a v =
      -(m * ((1 - β) * (∑ j, a j ^ 2) + β * ai)) •
        (activitySpan a).starProjection (euclideanLift (w - v)) -
          (m * β * ai) • (activitySpan a)ᗮ.starProjection (euclideanLift (w - v)) := by
  rw [heldVector_difference]
  exact held_loss_spectral m β ai a (euclideanLift (w - v))

/-- The complete actual writer minus the complete held comparison
has the exact two-mode loss and the derived forcing error. -/
theorem writer_error_decomposition (P : Parameters) (e : ℝ) (U a : Fin N → ℝ)
    (s : CoholdingExample.State N) (v : Fin N → ℝ) (i : Fin N) :
    writerVector P e U s i - heldVector P.m (9 / 10) (U i) (a i) a v =
      heldForcing P e U a s i -
        ((P.m : ℝ) * ((1 - 9 / 10) * (∑ j, a j ^ 2) + 9 / 10 * a i)) •
          (activitySpan a).starProjection (euclideanLift (relationRow s i - v)) -
            ((P.m : ℝ) * (9 / 10) * a i) •
              (activitySpan a)ᗮ.starProjection (euclideanLift (relationRow s i - v)) := by
  have h := heldVector_difference_spectral P.m (9 / 10) (U i) (a i)
    a (relationRow s i) v
  unfold heldForcing
  rw [show writerVector P e U s i - heldVector P.m (9 / 10) (U i) (a i) a v =
    (writerVector P e U s i - heldVector P.m (9 / 10) (U i) (a i) a (relationRow s i)) +
      (heldVector P.m (9 / 10) (U i) (a i) a (relationRow s i) -
        heldVector P.m (9 / 10) (U i) (a i) a v) by abel]
  rw [h]
  module

/-- C4's error integral equation. The actual row equation is the
only dynamic premise; the closed comparison and its full II variation
are derived in RowCalculus. This is a deterministic adapter, not a claim
that a noisy learned bank is supplied at certificate level. -/
theorem held_error_equation (P : Parameters) (e : ℝ) (U a w₀ : Fin N → ℝ)
    (i : Fin N) {H : ℝ}
    (s : ℝ → CoholdingExample.State N) (ξ : ℝ → EuclideanSpace ℝ (Fin N))
    (hs : Continuous s) (hA : 0 < ∑ j, a j ^ 2)
    (hd : (1 - 9 / 10) * ∑ j, a j ^ 2 + (9 / 10) * a i ≠ 0)
    (heq : ∀ t ∈ Icc 0 H, euclideanLift (relationRow (s t) i) =
      euclideanLift (relationRow (s 0) i) +
        (∫ u in (0 : ℝ)..t, writerVector P e U (s u) i) + ξ t) :
    ∀ t ∈ Icc 0 H,
      euclideanLift (relationRow (s t) i - coholdRow P.m (9 / 10) (U i) (a i) a w₀ t) =
        euclideanLift (relationRow (s 0) i - w₀) +
          (∫ u in (0 : ℝ)..t, heldForcing P e U a (s u) i -
            ((P.m : ℝ) * ((1 - 9 / 10) * (∑ j, a j ^ 2) + 9 / 10 * a i)) •
              (activitySpan a).starProjection
                (euclideanLift (relationRow (s u) i -
                  coholdRow P.m (9 / 10) (U i) (a i) a w₀ u)) -
            ((P.m : ℝ) * (9 / 10) * a i) • (activitySpan a)ᗮ.starProjection
              (euclideanLift (relationRow (s u) i -
                coholdRow P.m (9 / 10) (U i) (a i) a w₀ u))) + ξ t := by
  intro t ht
  have hactual : IntervalIntegrable (fun u ↦ writerVector P e U (s u) i) volume 0 t :=
    ((writerVector_continuous P e U i).comp hs).intervalIntegrable 0 t
  have href : IntervalIntegrable (fun u ↦
      heldVector P.m (9 / 10) (U i) (a i) a (coholdRow P.m (9 / 10) (U i) (a i) a w₀ u))
      volume 0 t := ((heldVector_continuous P.m (9 / 10) (U i) (a i) a).comp
        (coholdRow_continuous P.m (9 / 10) (U i) (a i) a w₀)).intervalIntegrable 0 t
  have hi : (∫ u in (0 : ℝ)..t,
      writerVector P e U (s u) i -
        heldVector P.m (9 / 10) (U i) (a i) a (coholdRow P.m (9 / 10) (U i) (a i) a w₀ u)) =
        (∫ u in (0 : ℝ)..t, writerVector P e U (s u) i) -
          ∫ u in (0 : ℝ)..t,
            heldVector P.m (9 / 10) (U i) (a i) a
              (coholdRow P.m (9 / 10) (U i) (a i) a w₀ u) :=
    intervalIntegral.integral_sub hactual href
  simp_rw [← writer_error_decomposition]
  rw [map_sub, map_sub, heq t ht,
    coholdVector_integral P.m (9 / 10) (U i) (a i) a w₀ hA hd t, hi]
  abel

end
end MindFormal.ConceptPreparation
