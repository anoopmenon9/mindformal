import MindFormal.Run.A630TwoRaces.Quiet
import MindTag
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair FiniteData
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {P : Prefix.Parameters E a H}

/-- 03.20.21. P: the complete original finite-run experiment and its
constructed held reference. H: every stream, complete writer, trace,
bracket and clearance condition in C/Q; deterministic strict focus
ineligibility margins with the attention Lipschitz control; and the
zero-pulse terminal/all-rival action envelopes. C: a common measurable
event of the original certified probability on which the designated output
acts first and no native focus has occurred through its first act. In
particular this recovers the largest-reference-target case with every
other hypothesis retained, without conditioning on an observed silence. -/
@[clause "03.20" 21]
theorem result_03_20_21_L633 (C : FiniteData P) (Q : Prefix.Noise P)
    {Yx Yv Lv : ℝ} (hYx : 0 ≤ Yx) (hYv : 0 ≤ Yv)
    (hY : AttentionControl P Yx Yv) (hq : C.QuietMargins Yx Yv)
    (hLv : 0 ≤ Lv) (hO : OutputValueControl P Lv) (w : Fin (N a))
    (hout : (E.observed.member a).reads.outputs w = true)
    (hdeadline : (E.observed.member a).reads.actionBar < C.lowerScore 0 Lv 0 H w)
    (hrivals : ∀ t ∈ Icc 0 (H : ℝ), ∀ j, j ≠ w →
      (E.observed.member a).reads.outputs j = true →
        C.upperScore 0 Lv 0 t j < (E.observed.member a).reads.actionBar) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - Q.failure ≤ μ.real good ∧
      (∀ ω ∈ good, ω ∈ C.winner w ∧ Nonempty (CertifiedPath P ω) ∧
        ∀ t ≤ H, (t : WithTop ℝ≥0) ≤ P.endTime ω →
          (t : WithTop ℝ≥0) < firstQualification E.observed a true ω) := by
  let D := C.quietControl hYx hYv hY hq
  obtain ⟨good, hm, hp, hw, hg⟩ := C.winner_event D hLv hO w hout hdeadline hrivals Q
  refine ⟨good, hm, hp, fun ω hω ↦ ⟨hw hω, hg ω hω, ?_⟩⟩
  exact C.quiet_before_action (Classical.choice (hg ω hω)) hYx hYv hY hq

/-- 03.20.33. P/H: all the same no-focus finite-run conditions, plus
weights declared independently and the separate strict current-value
margin. C: the common original probability event has both the native
first winner, its weighted-value ranking at that act, and the derived
absence of focus. Setting the direct contribution to zero removes no
qualification, stream, writer or value-ranking condition. -/
@[clause "03.20" 33]
theorem result_03_20_33_L633 (C : FiniteData P) (Q : Prefix.Noise P)
    {Yx Yv Lv : ℝ} (hYx : 0 ≤ Yx) (hYv : 0 ≤ Yv)
    (hY : AttentionControl P Yx Yv) (hq : C.QuietMargins Yx Yv)
    (hLv : 0 ≤ Lv) (hO : OutputValueControl P Lv) (winner : Fin (N a))
    (hout : (E.observed.member a).reads.outputs winner = true)
    (hdeadline : (E.observed.member a).reads.actionBar < C.lowerScore 0 Lv 0 H winner)
    (hrivals : ∀ t ∈ Icc 0 (H : ℝ), ∀ j, j ≠ winner →
      (E.observed.member a).reads.outputs j = true →
        C.upperScore 0 Lv 0 t j < (E.observed.member a).reads.actionBar)
    (w : Fin (n a) → V a → ℝ)
    (margin : ∀ j, j ≠ winner → (E.observed.member a).reads.outputs j = true →
      2 * weightNorm w * C.Ev < declaredValue w P.center winner - declaredValue w P.center j) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - Q.failure ≤ μ.real good ∧
      ∀ ω ∈ good, ω ∈ C.weightedWinner w winner ∧
        ∀ t ≤ H, (t : WithTop ℝ≥0) ≤ P.endTime ω →
          (t : WithTop ℝ≥0) < firstQualification E.observed a true ω := by
  obtain ⟨good, hm, hp, hg⟩ := result_03_20_21_L633 C Q hYx hYv hY hq
    hLv hO winner hout hdeadline hrivals
  refine ⟨good, hm, hp, fun ω hω ↦ ?_⟩
  obtain ⟨hw, hG, hquiet⟩ := hg ω hω
  obtain ⟨t, hit⟩ := hw
  have ht := (firstSearch E.observed H ω a false (C.release ω false)).attained t winner hit
  have hU : (t.toNNReal : WithTop ℝ≥0) ≤ P.endTime ω := by
    rw [C.endTime ω, firstQualification_of_event E.observed a false H ω
      (C.release ω false) hit]
  exact ⟨⟨t, hit, C.value_ranking (Classical.choice hG) w winner margin _
    (Real.toNNReal_le_iff_le_coe.mpr ht.2.1) hU⟩, hquiet⟩

end
end MindFormal.A630TwoRaces
