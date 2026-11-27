/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Chapters.Unplaced.A946ScalarBridge.Bridge
import MindFormal.Run.A946ScalarBridge.Continuing
import MindTag

set_option linter.style.header false

namespace MindFormal.A946ScalarBridge
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open A678NativeEncounter A674GeneralNoise CountableContinuationRepair
open CountableScopeRepair OriginalWindows
open scoped NNReal ENNReal Topology BigOperators
attribute [local instance] Classical.propDecidable

/-- (1) and (8), retaining full deterministic learning and the original
correlated difference rows. -/
def continuingBridgeLaw : Prop :=
  ∀ {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
    {N n : A → ℕ} {V Λ : A → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {_hB : BrownianFiltration μ ℱ B}
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) _hB)
    {H : ℝ≥0} (R : CheckedReference (N := N) (n := n) (V := V) (Λ := Λ) _hB H)
    (_floor : A674GeneralNoise.FloorOnly E)
    (τ : Ω → WithTop ℝ≥0) (_hτ : IsStoppingTime ℱ τ) (_hH : 0 < H)
    {b L Δ radius ε : ℝ} (_hb : 0 < b) (_hL : 0 ≤ L) (_hΔ : 0 ≤ Δ)
    (levels Gd : (GroupCoordinate (N := N) (n := n) (V := V) (Λ := Λ)) → ℝ)
    (_hlevels : ∀ c, 0 < levels c)
    (_hmax : ∀ c, levels c ≤ b)
    (enclosure : Set Ω) (_hm : MeasurableSet enclosure) (_he : 1 - ε ≤ μ.real enclosure)
    (_budget : ∀ ω ∈ enclosure,
      TransferBudget E R τ ω 0 b L Δ radius (fun c ↦ Gd c ^ 2 * H))
    (_close : 2 * (b + Δ) * Real.exp (2 * L * H) < radius),
∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (ε + ∑ c ∈ Finset.univ.filter (fun c ↦ Gd c ≠ 0),
        2 * Real.exp (-(levels c ^ 2 / (2 * Gd c ^ 2 * H)))) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ t : HorizonTime H,
        ‖groupPath E H ω t - R.path ω t‖ ≤ 2 * (b + Δ) * Real.exp (2 * L * H) ∧
        ‖groupPath E H ω t - R.path ω t‖ < radius

/-- The complete weighted attention-disagreement charge, including the
time-occupation improvement. -/
def eventDisagreementLaw : Prop :=
  ∀ {ν t ell : ℝ} (_hν : 0 < ν) (_ht : 0 ≤ t)
    (d : ℝ → ℝ) (_hi : IntervalIntegrable d volume 0 t)
    (_hd : ∀ s ∈ Icc 0 t, 0 ≤ d s ∧ d s ≤ 1)
    (_occupation : (∫ s in (0 : ℝ)..t, d s) ≤ ell),
ν * (∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * d s) ≤
      min (1 - Real.exp (-ν * t)) (ν * ell)

/-- Zero discrepancy requires almost-everywhere agreement, rather than a conditioning event. -/
def eventAgreementLaw : Prop :=
  ∀ {ν t : ℝ} (d : ℝ → ℝ)
    (_agreement : ∀ᵐ s ∂volume.restrict (uIoc 0 t), d s = 0),
ν * (∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * d s) = 0

/-- (11) on the common probability event, with all four verified path sensitivities. -/
def signedMarginLaw : Prop :=
  ∀ {Ω A : Type*} [MeasurableSpace Ω] {N n : A → ℕ} {V : A → Type*}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {H : ℝ≥0} {K : Type*}
    (actual reference : Ω → A630NativeMargins.MarginView (N := N) (n := n) (V := V) H)
    (good : Set Ω) {failure ex ev eo ey : ℝ}
    (_mass : 1 - failure ≤ μ.real good)
    (_hx : 0 ≤ ex) (_hv : 0 ≤ ev) (_ho : 0 ≤ eo) (_hy : 0 ≤ ey)
    (_corridor : ∀ ω ∈ good,
      A630NativeMargins.ViewClose (actual ω) (reference ω) ex ev eo ey)
    (F : K → A630NativeMargins.MarginView (N := N) (n := n) (V := V) H → ℝ)
    (Lx Lv Lo Ly : K → ℝ)
    (_sensitivity : ∀ k, A630NativeMargins.MarginSensitivity
      (F k) (Lx k) (Lv k) (Lo k) (Ly k))
    (_margins : ∀ ω ∈ good, ∀ k,
      Lx k * ex + Lv k * ev + Lo k * eo + Ly k * ey < F k (reference ω)),
1 - failure ≤ μ.real {ω | ∀ k, 0 < F k (actual ω)}

/-- The actual current-score selection at a certified common native release. -/
def releaseMarginLaw : Prop :=
  ∀ {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
    {N n : A → ℕ} {V Λ : A → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) (k : ℕ) (w : Fin (N a))
    {t Eg Es : ℝ} (_ht : t ≤ H) (_release : r.nativeRelease H ω a c k = t)
    (guard score : Fin (N a) → ℝ)
    (_guard_error : |r.nativeGuard H ω a c t w - guard w| ≤ Eg)
    (_score_error : ∀ i, |r.nativeScore H ω a c t i - score i| ≤ Es)
    (_qualification : Eg < guard w)
    (_lead : ∀ j, j ≠ w → 2 * Es < score w - score j),
(r.records H ω a c).val.val k = (t, Sum.inl w)

/-- The additional contraction premise bounds the damped amplification. -/
def contractiveAmplificationLaw : Prop :=
  ∀ {ν L t : ℝ} (_hL : 0 ≤ L) (_hLt : L < 1),
dampedAmplification ν L t ≤ 1 / (1 - L)

/-- The input/mode charge is computed at the same physical state before applying the local bound. -/
def sameStateDiscrepancyLaw : Prop :=
  ∀ {S : Type*} [NormedAddCommGroup S]
    (actual reference : S → S) (x y : S) {L m : ℝ}
    (_lip : ‖actual x - actual y‖ ≤ L * ‖x - y‖)
    (_mismatch : ‖actual y - reference y‖ ≤ m),
‖actual x - reference y‖ ≤ L * ‖x - y‖ + m

/-- P2.1.1 in full: all checked finite-horizon bridge formulas and
failure bills, their two reference families, the alternative widths,
input/focus event charges and signed/read margins. Each component is
universally quantified over its original native data and its own stated
coefficient, integration and strict-clearance premises. No successful
trajectory or future agreement is supplied. The boxes are localization
devices; no upper activity floor or relation/value regulator is added.
These finite-horizon estimates assign no empirical human parameter and
make no actual-mean or infinite-horizon approximation assertion. -/
@[clause "P2.1" 1]
theorem result_P2_1_1_L950 :
    frozenBridgeLaw ∧ continuingBridgeLaw ∧ eventDisagreementLaw ∧ eventAgreementLaw ∧
    signedMarginLaw ∧ releaseMarginLaw ∧ contractiveAmplificationLaw ∧
    sameStateDiscrepancyLaw := by
  exact ⟨frozen_bridge_law,
    (by unfold continuingBridgeLaw; exact @continuing_original_bridge),
    (by unfold eventDisagreementLaw; exact @event_discrepancy_bound),
    (by unfold eventAgreementLaw; exact @event_discrepancy_zero),
    (by unfold signedMarginLaw; exact @bridge_margin_transfer),
    (by unfold releaseMarginLaw; exact @native_release_margin),
    (by unfold contractiveAmplificationLaw; exact @damped_contractive),
    (by unfold sameStateDiscrepancyLaw; exact @same_state_writer_bound)⟩

end
end MindFormal.A946ScalarBridge
