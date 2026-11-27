/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Chapters.Ch07.A716RecallConsumers.OrderedPreparation
import MindFormal.Run.A716RecallConsumers.VariationResidual
import MindFormal.Run.A716RecallConsumers.ProbeRaw

/-! RC8.14–15 on the same finite native learning run and physical calibration. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory A699Shared
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J] [DecidableEq J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- P: the full ordered-history matrix, every multi-rate affine trace and
signed raw input determine the target from an arbitrary nominal entering activity.
H: the original finite Brownian experiment, primitive preparation/probe
coefficient, loading, excursion and clearance data; no successful event,
state enclosure or transformed equation is supplied.
C: derived native preparation/probe and all-pool bounds, no exit, the actual
fixed-chart original loading-difference energy/QV and failure price, and
the two explicit probability endpoints with protected criterion/history margins.
Zero mismatch, zero awareness/deadline, aware entry and direct zero-duration
preparation retain their own hypotheses and physical calibration. -/
@[clause "12.28" 10]
theorem result_12_28_10_L717
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) :
    EndpointBranches E ∧
    ∀ (a : A) (C₀ : HeldComparison (E.observed.member a)) (D : OrderedHistoryData C₀)
      (P : RecallCoefficients (E.observed.member a).drift)
      (x e : Fin (N a) → ℝ) (hx : ∀ i, 0 ≤ x i)
      (_hψ : ∀ z, (E.observed.member a).transform.ψ z = max z 0)
      (K : PreparationControls E a ⟨D.start D.count, D.end_nonneg⟩ (D.reference x) C₀.input)
      (H : ℝ≥0)
      (C : ProbeControls (elapsedExperiment E ⟨D.start D.count, D.end_nonneg⟩) a H
        ((orderedPreparation D x hx K).reference (D.start D.count))
        (orderedPreparation D x hx K).δprep),
      C.drive = e →
      let prep := orderedPreparation D x hx K
      let probe := prep.probeData C
      prep.PreparedConclusion C ∧
      (∀ i, probe.refTarget i = D.target P x e i) ∧
      (∀ i, probe.Istar i = D.raw P x e i) ∧
      probe.xstar = x ∧
      (∀ i, ((probe.Wstar i, 1) : AugRow (N a)) = D.row P i) ∧
      probe.rstar = D.traces D.count ∧
      probe.KW = probe.coefficients.M *
        ((1 - (E.observed.member a).β) * (∑ l, probe.coefficients.presenceWeight l * probe.R l) *
          (‖e‖ + N a * probe.Wmax * probe.X) +
          (E.observed.member a).β * probe.X *
            ((∑ l, probe.coefficients.presenceWeight l * probe.R l) + probe.Wmax)) ∧
      (∀ st, PhysicalMindState st → probe.InBox st → ∀ i j,
        |assembledDrift (E.observed.member a).drift e 0 st (.inl (i,j))| ≤ probe.KW) ∧
      probe.δW = prep.δprep + probe.KW * H + ‖fun ij ↦ probe.varpi (.inl ij)‖ ∧
      (∀ l, probe.δr l = prep.δprep + min (probe.R l)
        ((E.observed.member a).rate l * probe.R l * H)) ∧
      (∀ X Vx, (∀ t ∈ Icc (0 : ℝ) (D.start D.count), ∀ i,
          mindActivity (D.reference x t) i ∈ Icc 0 X) →
        (∀ t ∈ Icc (0 : ℝ) (D.start D.count), ∀ i,
          |mindActivity (D.reference x t) i - mindActivity (D.reference x 0) i| ≤ Vx) →
        ∀ t ∈ Icc (0 : ℝ) (D.start D.count), ∀ i,
          |mindActivity (D.reference x t) i - mindActivity (D.reference x 0) i -
            ∫ u in (0 : ℝ)..t, assembledDrift (E.observed.member a).drift (C₀.input u) 0
              (D.reference x u) (.inr (.inl i))| ≤
          Vx + (E.observed.member a).activity.ν * (D.start D.count) *
            (1 - (E.observed.member a).activity.g + X)) := by
  refine ⟨endpoint_branches E, ?_⟩
  intro a C₀ D P x e hx hψ K H C he
  let prep := orderedPreparation D x hx K
  let probe := prep.probeData C
  have hc := prep.prepared_conclusion C hψ
  have hstar : prep.reference (D.start D.count) = D.star x := D.reference_entry x
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · intro i
    rw [hc.target, he]
    change normalizedTarget _ _
      (assembledInputs _ e 0 (D.reference x (D.start D.count))) i = _
    rw [D.reference_entry]
    exact D.target_eq P x e hψ i
  · intro i
    have hr := C.ofEntry_raw prep.entryEvent prep.entryEvent_measurable prep.εprep
      prep.entryEvent_mass prep.entryEvent_error i
    have hr' : probe.Istar i = rawInput
        (fun j ↦ (E.observed.member a).drive (C.drive j) 0
          (mindValue (prep.reference (D.start D.count)) j))
        (fun j ↦ (E.observed.member a).residue
          (mindTrace (prep.reference (D.start D.count)) j))
        (mindRelation (prep.reference (D.start D.count)))
        (mindActivity (prep.reference (D.start D.count))) i := by
      simpa only [probe, PreparationData.probeData, elapsedExperiment,
        elapsedObserved_member] using hr
    rw [hr', he, hstar]
    exact D.raw_eq P x e i
  · change mindActivity (D.reference x (D.start D.count)) = x
    rw [D.reference_entry]
    rfl
  · intro i
    change ((mindRelation (D.reference x (D.start D.count)) i, 1) : AugRow (N a)) = _
    rw [D.reference_relation]
    exact D.rows_eq P i
  · change mindTrace (D.reference x (D.start D.count)) = _
    rw [D.reference_trace]
    exact D.traces_eq D.count le_rfl
  · change probe.KW = _
    have hdrive : probe.drive = e := he
    simp only [ProbeData.KW, ProbeData.presenceCap, hdrive, elapsedExperiment,
      elapsedObserved_member]
    rfl
  · intro st hs hb i j
    have hd := probe.drift_bound st hs hb i j
    simpa only [probe, PreparationData.probeData, ProbeControls.ofEntry, he,
      elapsedExperiment, elapsedObserved_member] using hd
  · intro l
    change prep.δprep + min (probe.R l) (_ * probe.R l * H) = _
    simp only [elapsedExperiment, elapsedObserved_member]
    rfl
  · intro X Vx hX hv t ht i
    exact activity_residual_variation (E.observed.member a).drift C₀.input
      (D.reference x) hX hv ht i

end
end MindFormal.A716RecallConsumers
