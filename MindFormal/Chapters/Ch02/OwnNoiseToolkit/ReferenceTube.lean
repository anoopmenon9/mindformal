import MindFormal.Chapters.Ch02.MatchedSaving.ReadMargins
import MindFormal.Chapters.Ch02.OwnNoiseToolkit.IntegratedComparison
set_option linter.style.header false

/-! The rival-output part of M8 uses local read moduli on the reference
and error tube. It does not require exclusion on the entire physical box. -/
namespace MindFormal.MatchedSaving
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} {B : IntegratedBox E H}

/-- Primitive local read-coefficient bounds for every rival output.
Only physical states within the declared activity and complete-bank errors
of the reference are tested. No native path or winning event is a field. -/
structure IntegratedRivalModulus (C : IntegratedPreparationComparison B)
    (go stay : Fin N) where
  (activityLip valueLip : Ω → Fin N → ℝ)
  activity_nonneg : ∀ ω ∈ B.stream, ∀ i, i ≠ go → i ≠ stay →
    E.mind.reads.outputs i = true → 0 ≤ activityLip ω i
  value_nonneg : ∀ ω ∈ B.stream, ∀ i, i ≠ go → i ≠ stay →
    E.mind.reads.outputs i = true → 0 ≤ valueLip ω i
  readLip : ∀ ω ∈ B.stream, ∀ t ∈ Icc (0 : ℝ) H,
    ∀ s : PhysicalState N n T Λ, InIntegratedBox B.X B.Xr B.W B.V s.val →
    ∀ i, i ≠ go → i ≠ stay → E.mind.reads.outputs i = true →
    |mindActivity s.val i - C.reference ω i t| ≤ C.Ex →
    ‖mindValue s.val i - C.value ω i‖ ≤ C.Ev →
    |E.mind.reads.output (physicalReadState i s) -
      physicalReadReal E.mind.reads.output (C.reference ω i t) (C.value ω i)| ≤
      activityLip ω i * |mindActivity s.val i - C.reference ω i t| +
        valueLip ω i * ‖mindValue s.val i - C.value ω i‖

/-- The source's reference score plus Lx Ex plus Lv Ev is below the bar
through the horizon. Its printed maximum test implies these pointwise
tests by `of_reference_bound`; no whole-box exclusion is assumed. -/
structure IntegratedRivalCertificate (C : IntegratedPreparationComparison B)
    (go stay : Fin N) extends IntegratedRivalModulus C go stay where
  clearance : ∀ ω ∈ B.stream, ∀ t ∈ Icc (0 : ℝ) H,
    ∀ i, i ≠ go → i ≠ stay → E.mind.reads.outputs i = true →
    physicalReadReal E.mind.reads.output (C.reference ω i t) (C.value ω i) +
      activityLip ω i * C.Ex + valueLip ω i * C.Ev < E.mind.reads.actionBar

namespace IntegratedRivalCertificate
variable {C : IntegratedPreparationComparison B} {go stay : Fin N}

/-- A declared upper bound on the reference scores, in particular their
printed maximum, and the literal M8 error bill construct the certificate.
The upper bound concerns only the held reference, not arbitrary box states. -/
def of_reference_bound (M : IntegratedRivalModulus C go stay)
    (upper : Ω → Fin N → ℝ)
    (reference_bound : ∀ ω ∈ B.stream, ∀ t ∈ Icc (0 : ℝ) H,
      ∀ i, i ≠ go → i ≠ stay → E.mind.reads.outputs i = true →
      physicalReadReal E.mind.reads.output (C.reference ω i t) (C.value ω i) ≤ upper ω i)
    (margin : ∀ ω ∈ B.stream, ∀ i, i ≠ go → i ≠ stay →
      E.mind.reads.outputs i = true →
      upper ω i + M.activityLip ω i * C.Ex + M.valueLip ω i * C.Ev <
        E.mind.reads.actionBar) : IntegratedRivalCertificate C go stay where
  toIntegratedRivalModulus := M
  clearance := by
    intro ω hω t ht i hi hj ho
    have hb := reference_bound ω hω t ht i hi hj ho
    have hm := margin ω hω i hi hj ho
    linarith

/-- Rival exclusion is a consequence on the error tube. Its activity and
bank errors are later supplied by the original-own-noise comparison proof. -/
theorem excludes (R : IntegratedRivalCertificate C go stay) {ω : Ω}
    (hstream : ω ∈ B.stream) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H)
    (s : PhysicalState N n T Λ) (hbox : InIntegratedBox B.X B.Xr B.W B.V s.val)
    (i : Fin N) (hi : i ≠ go) (hj : i ≠ stay) (ho : E.mind.reads.outputs i = true)
    (hx : |mindActivity s.val i - C.reference ω i t| ≤ C.Ex)
    (hv : ‖mindValue s.val i - C.value ω i‖ ≤ C.Ev) :
    E.mind.reads.output (physicalReadState i s) < E.mind.reads.actionBar := by
  have hr := R.readLip ω hstream t ht s hbox i hi hj ho hx hv
  have he := add_le_add
    (mul_le_mul_of_nonneg_left hx (R.activity_nonneg ω hstream i hi hj ho))
    (mul_le_mul_of_nonneg_left hv (R.value_nonneg ω hstream i hi hj ho))
  have hu := (le_abs_self _).trans (hr.trans he)
  have hm := R.clearance ω hstream t ht i hi hj ho
  linarith

end IntegratedRivalCertificate
end
end MindFormal.MatchedSaving
