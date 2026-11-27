/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Chapters.Ch07.A716RecallConsumers.Competition
import MindFormal.Chapters.Ch07.A716RecallConsumers.PairNativePreparation
import MindFormal.Run.A716RecallConsumers.SingleCoefficients
import MindFormal.Run.A716RecallConsumers.DirectEntry

/-! RC7.7–10: the paired history, entry jump and continuing native learner. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory A699Shared
open PairingComparison
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J] [DecidableEq J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- P: the same literal RC7 pairing history, complete signed matrix and
matched-cue target are linked to the original finite noisy experiment.
H: primitive finite-box coefficient/loading/initial/excursion and strict
clearance controls; exact II/D4 reference identities and the activity residual
are derived. Calibration and positive horizon/awareness are local to that branch.
C: preparation and all-row probe enclosures, no exit, normalized original
chart row, difference energy/QV and failure bill, explicit probability endpoints
and protected margins. Zero mismatch, zero preparation, initially aware,
zero awareness/deadline and direct-entry cases keep their own premises. -/
@[clause "12.27" 9]
theorem result_12_27_9_L717
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) :
    EndpointBranches E ∧
    ∀ (a : A) (adm : InstanceAdmission (E.observed.member a))
      (c i : Fin (N a)) (_hci : c ≠ i) (P : PairingSchedule)
      (D : PairingComparison (E.observed.member a) c i P)
      (M γ xh : ℝ) (l₀ : Λ a)
      (gain : ∀ z, (E.observed.member a).gain z = M)
      (_drive : ∀ u q v, (E.observed.member a).drive u q v = u + q)
      (_presence : ∀ r, (E.observed.member a).presence r = r l₀)
      (_residue : ∀ r, (E.observed.member a).residue r = γ * r l₀)
      (hγ : 0 ≤ γ) (hx : 0 ≤ xh)
      (_hxp : P.x ≤ 1 - (E.observed.member a).activity.g)
      (_hxh : xh ≤ 1 - (E.observed.member a).activity.g)
      (_rectify : ∀ z, (E.observed.member a).transform.ψ z = max z 0)
      (hzlo : 1 / 2 ≤ xh + (E.observed.member a).activity.g)
      (hzhi : xh + (E.observed.member a).activity.g < 1 - (E.observed.member a).activity.g)
      (K : PreparationControls E a ⟨P.prep, prep_nonneg P⟩ (pairReference D xh) D.input)
      (H : ℝ≥0)
      (C : ProbeControls (elapsedExperiment E ⟨P.prep, prep_nonneg P⟩) a H
        ((pairPreparation D hx K).reference P.prep)
        (pairPreparation D hx K).δprep),
      let q := instanceProbe adm D gain l₀ hγ hzlo hzhi
      let S := q.signal P.gap P.delay P.count
      let Lc := q.competition P.gap P.count
      let zc := xh + (E.observed.member a).activity.g
      C.drive = (fun j ↦ if j = c then zc / (1 - zc) *
        ((E.observed.member a).activity.σ + S + Lc) - S else 0) →
      let prep := pairPreparation D hx K
      let probe := prep.probeData C
      prep.PreparedConclusion C ∧
      probe.refTarget i = q.target P.gap P.delay P.count ∧
      (∀ t ∈ Icc (0 : ℝ) P.prep, ∀ j,
        |mindActivity (pairReference D xh t) j - mindActivity (pairReference D xh 0) j -
          ∫ u in (0 : ℝ)..t, assembledDrift (E.observed.member a).drift (D.input u) 0
            (pairReference D xh u) (.inr (.inl j))| ≤
          2 * P.count * P.x + xh + (E.observed.member a).activity.ν * P.prep *
            (1 - (E.observed.member a).activity.g)) ∧
      probe.KW = M * ((1 - (E.observed.member a).β) * probe.R l₀ *
        (‖probe.drive‖ + N a * probe.Wmax * probe.X) +
        (E.observed.member a).β * probe.X * (probe.R l₀ + probe.Wmax)) ∧
      (∀ j, probe.δI j = γ * probe.δr l₀ + (∑ h, |probe.Wstar j h| * probe.δx h) +
        probe.δW * ∑ h, (probe.xstar h + probe.δx h)) ∧
      (∀ j k, probe.Wstar j k = mindRelation (D.path P.prep) j k) ∧
      (∀ j l, probe.rstar j l = mindTrace (D.path P.prep) j l) := by
  refine ⟨endpoint_branches E, ?_⟩
  intro a adm c i hci P D M γ xh l₀ gain drive presence residue hγ hx hxp hxh
    rectify hzlo hzhi K H C
  dsimp only
  intro hdrive
  let prep := pairPreparation D hx K
  let probe := prep.probeData C
  have hc := prep.prepared_conclusion C rectify
  have hs := probe.single_formulas l₀
    (by simpa only [elapsedExperiment, elapsedObserved_member] using gain)
    (by simpa only [elapsedExperiment, elapsedObserved_member] using presence)
    (by simpa only [elapsedExperiment, elapsedObserved_member] using residue) hγ
  refine ⟨hc, ?_, fun t ht j ↦ pairReference_coarse_residual D hx hxp hxh ht j,
    ?_, hs.2, ?_, ?_⟩
  · rw [hc.target, hdrive]
    change normalizedTarget _ _ (assembledInputs _ _ 0 (pairReference D xh P.prep)) i = _
    rw [pairReference_entry]
    unfold instanceProbe instancePair PairProbe.target matchedTarget PairProbe.signal
      PairProbe.competition PairCoefficients.W PairCoefficients.G PairCoefficients.J
      PairCoefficients.entering PairCoefficients.ending PairCoefficients.traceIntegral
      PairCoefficients.pairDecay PairCoefficients.gapDecay
    simpa only [neg_mul] using
      (D.probe_target adm hci gain drive presence residue hγ rectify hzlo hzhi).2.2.2
  · simpa only [elapsedExperiment, elapsedObserved_member] using hs.1
  · intro j k
    change mindRelation (pairReference D xh P.prep) j k = _
    rw [pairReference_relation]
  · intro j l
    change mindTrace (pairReference D xh P.prep) j l = _
    rw [pairReference_trace]

end
end MindFormal.A716RecallConsumers
