import MindFormal.Example.A695GamesRoles.NativeSample
import MindFormal.Example.A695GamesRoles.Scale
import MindFormal.Example.A695GamesRoles.FocalHistory
import MindFormal.Example.A695GamesRoles.PartnerTargets

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair RetainedCalendar
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {B : Sources → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    {K : ℕ} {hK : 0 < K} {arm : Bool} {epsilon : ℝ} {he : 0 < epsilon}
    {r : PrimitiveGroup.NativeContinuation (group K hK arm he) hB}
    {L : r.Regulator} {ω : Ω} {a : Fin 2}
    (S : Scale epsilon) (P : SamplePath L ω a)
    (hn : ∀ t ∈ Icc 0 (horizon epsilon),∀ c,|P.sharp.driver t.toNNReal c| ≤ epsilon^11)

include S hn in
theorem SamplePath.activity_trace : ∀ t ∈ Icc 0 (horizon epsilon),
    (∀ i,mindActivity (P.sharp.state t) i ∈ Icc (0:ℝ) 2) ∧
      (∀ i l,mindTrace (P.sharp.state t) i l ∈ Icc (0:ℝ) 2) := by
  exact activity_trace_bound P.sharp S.unit P.data P.initial
    ⟨(pow_pos S.range.1 11).le,S.eleventh.trans (by norm_num [tiny])⟩ hn

include S hn in
theorem SamplePath.relations : ∀ t ∈ Icc 0 (horizon epsilon),∀ i j,
    |mindRelation (P.sharp.state t) i j-mindRelation (start arm a) i j| ≤ tiny := by
  exact uniform_relation P.sharp S.unit S.eleventh hn P.data P.initial
    (fun t _ i ↦ P.input_bound t i) S.relation

include S hn in
theorem SamplePath.driver_tiny {t : ℝ} (ht : t∈Icc 0 (horizon epsilon)) (c : Coord) :
    |P.sharp.driver t.toNNReal c| ≤ tiny := (hn t ht c).trans S.eleventh

variable {P S hn}

theorem SamplePath.native_guard (P : SamplePath L ω a) {t : ℝ}
    (ht : t∈Icc 0 (horizon epsilon)) :
    (complete L).observed.nativeGuard (nativeHorizon epsilon he) ω a false t=
      (mind a K epsilon he).reads.guards false (physicalRetract (P.sharp.state t)) := by
  rw [A678NativeEncounter.guard_at (complete L) (nativeHorizon epsilon he) ω a false ht,
    ← P.state t]
  rfl

theorem SamplePath.native_score (P : SamplePath L ω a) {t : ℝ}
    (ht : t∈Icc 0 (horizon epsilon)) :
    (complete L).observed.nativeScore (nativeHorizon epsilon he) ω a false t=
      (mind a K epsilon he).reads.scores false (physicalRetract (P.sharp.state t)) := by
  rw [A678NativeEncounter.score_at (complete L) (nativeHorizon epsilon he) ω a false ht,
    ← P.state t]
  rfl

theorem SamplePath.focal_values (S : Scale epsilon) (P : SamplePath L ω 0)
    (hn : ∀ t ∈ Icc 0 (horizon epsilon),∀ c,|P.sharp.driver t.toNNReal c| ≤ epsilon^11) :
    ∀ t ∈ Icc 0 (horizon epsilon),∀ i b,|mindValue (P.sharp.state t) i b ()| ≤ tiny :=
  uniform_focal_value P.sharp S.unit S.eleventh hn P.data P.initial
    (fun t _ b ↦ P.reward_bound t b) S.focal

theorem SamplePath.query (P : SamplePath L ω 0) {t : ℝ}
    (ht : t∈Icc 0 (horizon epsilon)) (i : Fin 7) (hi : i.val < 5) :
    P.sharp.input t i=queryDrive i := by
  rw [P.stream (nativeHorizon epsilon he) ht]
  exact word_focal_query K epsilon _ _ i hi

theorem SamplePath.focal_history (S : Scale epsilon) (P : SamplePath L ω 0)
    (hn : ∀ t ∈ Icc 0 (horizon epsilon),∀ c,|P.sharp.driver t.toNNReal c| ≤ epsilon^11) :
    ∃ t0 ∈ Icc (focalLower epsilon) (focalUpper epsilon),∀ j < 4,
      ((complete L).observed.records (nativeHorizon epsilon he) ω 0 false).val.val j=
        (t0+freeTime epsilon j,Sum.inl (policyLabel arm)) := by
  exact focal_native_four (complete L) P.sharp S.unit S.half.2
    (nativeHorizon epsilon he) le_rfl ω rfl (fun t _ ↦ P.state t) rfl P.data P.initial
    S.sixth (fun t ht c ↦ P.driver_tiny S hn ht c) (P.relations S hn) (P.focal_values S hn)
    (fun t _ i ↦ P.input_bound t i) (fun t ht i hi ↦ P.query ht i hi)

theorem SamplePath.partner_cost (P : SamplePath L ω 1) (t : ℝ) :
    reward K (P.sharp.input t) 1=0 := by
  rw [P.input]
  change reward K (r.rawInput t.toNNReal ω 1) 1=0
  rw [actual_stream t.toNNReal t.toNNReal le_rfl ω]
  exact word_partner_cost hK epsilon _ _

theorem SamplePath.partner_targets (S : Scale epsilon) (P : SamplePath L ω 1)
    (hn : ∀ t ∈ Icc 0 (horizon epsilon),∀ c,|P.sharp.driver t.toNNReal c| ≤ epsilon^11)
    (hcarrier : 28/(K:ℝ) ≤ 1/1000000000) :
    ∀ t ∈ Icc 0 (horizon epsilon),∀ kind,offers epsilon t 1=partnerOffer kind →
      ∀ i,|P.sharp.target i t-partnerTarget kind i| ≤ 1/1000000 := by
  intro t ht kind ho
  have hab := P.activity_trace S hn t ht
  apply partner_target_error P.sharp S.range.1 P.data kind hab.1
    (fun i ↦ hab.2 i ()) S.sixth
  · simpa [start,mindRelation,partnerStart] using P.relations S hn t ht
  · intro i
    rw [P.stream (nativeHorizon epsilon he) ht]
    have hh := (word_near_offers hK epsilon t.toNNReal
      (fun a ↦ actionPast t (r.records (nativeHorizon epsilon he) ω a false).val) 1 i).trans hcarrier
    rw [Real.coe_toNNReal t ht.1,ho] at hh
    exact hh

theorem SamplePath.partner_fast (S : Scale epsilon) (P : SamplePath L ω 1) :
    Real.exp (-P.sharp.data.activity.ν*(1/4)) ≤ 1/100000000 ∧
      Real.exp (-P.sharp.data.activity.ν*(epsilon/2)) ≤ 1/100000000 := by
  rw [P.data,(native_parameters 1 K epsilon he).1]
  exact fast_activity S.range rfl

end
end MindFormal.A695GamesRoles.Learner
