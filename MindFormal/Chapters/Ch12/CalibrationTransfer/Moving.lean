import MindFormal.Run.CalibrationTransfer.Read
import MindFormal.Equations.FirstCrossing
import MindTag
set_option linter.style.header false

namespace MindFormal.CalibrationTransfer
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory Set
open scoped NNReal

/-- U17 retains the entering discrepancy even when its new target is exact. -/
theorem constant_reference_error {ν H start target χ p : ℝ} :
    referenceActivity ν target start H / χ - p =
      Real.exp (-ν * H) * (start / χ - p) +
        (1 - Real.exp (-ν * H)) * (target / χ - p) := by
  unfold referenceActivity
  ring


variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- The single event contains the native box, every read and its signed
margins, the literal focus clock and the complete causal return program. -/
def MovingConclusions (C : CertificateData E a H) (P : ProfileData C)
    (χ : ℝ) (p : Fin (N a) → ℝ) : Prop :=
  ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ C.stream ∧
    1 - C.errorProbability ≤ μ.real good ∧ ∀ ω ∈ good,
      (H : WithTop ℝ≥0) < C.stop ω ∧
      (∀ t ≤ H, InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) ∧
      P.ReadConclusions χ p ω ∧
      (∀ t ≤ H, E.observed.rawMode t ω a =
        residualPulse (E.observed.pulseRemaining a ω) ((E.observed.member a).pause true)
          (E.observed.records H ω a true).val t) ∧
      ∀ t : ℝ≥0, E.observed.input t ω = E.receipts.emit t
        (fun a ↦ actionPast t (E.observed.records ⌈t⌉₊ ω a false).val) ω

/-- The display is explicitly solved; on the usual half-line its
boundary discrepancy vanishes by the deterministic normal equation. -/
def ReferenceConclusions {C : CertificateData E a H} (P : ProfileData C) : Prop :=
  (∀ i (t : HorizonTime (H : ℝ)),
    expConv (E.observed.member a).activity.ν (P.start i)
      (cellProfile P.cut (P.cellTarget i) P.cells) t = P.unreflected i t) ∧
  (∀ i, (E.normal.range a).lower (.inr (.inl i)) = some 0 →
    (E.normal.range a).upper (.inr (.inl i)) = none →
      ∀ t : HorizonTime (H : ℝ), P.boundaryDefect i t = 0)

theorem reference_conclusions {C : CertificateData E a H} (P : ProfileData C) :
    ReferenceConclusions P :=
  ⟨fun _ t ↦ cellProfile_solution (E.observed.member a).activity.ν_pos
    P.cut P.cells P.ordered P.first P.last _ t.property, P.boundary_zero_halfline⟩

/-- 15.17.6; L582. P: a supplied complete native original-noise history,
chi>0 and specified interpreted frequencies; Countable J only for the actual
martingale calculus. H: CertificateData consists of the printed input
and entering-state envelopes, all-mode full-writer and original-loading
energy bounds and strict reflected closure inequalities. ProfileData gives
independently computed complete support profiles/errors and entering error,
and the deterministic same-domain reference equation with projected start.
Neither type contains a successful noise event, box, no-exit or read bound.
C: stopped brackets are derived from the full coefficients, one measurable
original-innovation event is derived with the finite union price (zero
bracket costs zero), strict estimates exclude first exit, D4 bounds traces,
and all full-pool target, reflected activity and fixed-unit read bounds hold
simultaneously at every time through H. The displayed unreflected reference
is the explicit partitioned convolution; its deterministic boundary defect
is included in the error. The same-domain reference needs no such defect.
The bound retains discounted entering error, every target cell, conservative
4b, both normal pushes, gain, all vector values/traces, attention, acts and
causal returns. The two-sided discrepancy interval and both strict signed
margins follow. No stochastic-mean, acquisition or universal solver claim. -/
@[clause "15.17" 6]
theorem result_15_17_6_L582 [Countable J] (C : CertificateData E a H)
    (P : ProfileData C) {χ : ℝ} (hχ : 0 < χ) (p : Fin (N a) → ℝ) :
    MovingConclusions C P χ p ∧ ReferenceConclusions P :=
  ⟨P.native_read hχ p, reference_conclusions P⟩

/-- 15.18.4; L582. P/H: the complete U15/UC3 certificate above, with
any latest-news target frequencies p. Latest-news sufficiency is needed only
to identify p with its single-table conditional probability; no equality of
rates, erasure of old activity, or native multiplication is introduced.
C: U17's constant-reference identity retains the exponentially decaying
entering discrepancy and the complete target discrepancy. Its actual noisy
read, including entering uncertainty and lingering old traces that continue
to change the target, obeys the same all-mode full-state event and every
partitioned-profile/margin bound of U15. A conflicting cap is paid by the
deterministic boundary defect; both normal pushes remain present. The
identity also covers exact target matching and shows why entering activity
does not instantly disappear. No positive-settled-endpoint hold is added to
this finite read theorem or to the separate paired-information obstruction. -/
@[clause "15.18" 4]
theorem result_15_18_4_L582 [Countable J] (C : CertificateData E a H)
    (P : ProfileData C) {χ : ℝ} (hχ : 0 < χ) (p : Fin (N a) → ℝ) :
    MovingConclusions C P χ p ∧ ReferenceConclusions P ∧
      (∀ (i : Fin (N a)) (start target t : ℝ),
        referenceActivity (E.observed.member a).activity.ν target start t / χ - p i =
          Real.exp (-(E.observed.member a).activity.ν * t) * (start / χ - p i) +
            (1 - Real.exp (-(E.observed.member a).activity.ν * t)) * (target / χ - p i)) ∧
      (∀ (i : Fin (N a)) (start t : ℝ),
        referenceActivity (E.observed.member a).activity.ν (χ * p i) start t / χ - p i =
          Real.exp (-(E.observed.member a).activity.ν * t) * (start / χ - p i)) := by
  refine ⟨P.native_read hχ p, reference_conclusions P,
    fun _ _ _ _ ↦ constant_reference_error, ?_⟩
  intro i start t
  rw [constant_reference_error, mul_div_cancel_left₀ _ hχ.ne']
  ring

end
end MindFormal.CalibrationTransfer
