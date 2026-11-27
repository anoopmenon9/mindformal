import MindFormal.Run.CalibrationTransfer.Ordinary
import MindFormal.Run.GroupsWorld.NativeMargins
import MindFormal.Equations.FiniteRaceTransfer

set_option linter.style.header false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CalibrationTransfer
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- Adapt the *entire* actual V search, including non-menu ports, to
the finite raised/lowered test. No winner/search is supplied. The release
and earlier-slot conditions are the declared clock enclosure. -/
theorem full_inner_record {ω : Ω} (index : ℕ) (winner : Fin (N a))
    (ν : ℝ) (error target need : Fin (N a) → ℝ)
    (release : E.observed.nativeRelease H ω a false index = 0)
    (hν : 0 < ν) (he : ∀ j, 0 ≤ error j) (hn : ∀ j, error j < need j)
    (enclosure : ∀ t ∈ Icc (0 : ℝ) H, ∀ j,
      |E.observed.nativeScore H ω a false t j -
        (referenceActivity ν (target j) 0 t + (E.observed.member a).reads.actionBar - need j)|
          ≤ error j)
    (enabled : (E.observed.member a).reads.outputs winner = true)
    (deadline : need winner + error winner ≤ referenceActivity ν (target winner) 0 H)
    (pairs : ∀ j, j ≠ winner → (E.observed.member a).reads.outputs j = true → 0 < target j →
      (need winner + error winner) * target j < (need j - error j) * target winner) :
    ∃ t ∈ Icc (0 : ℝ) H,
      (E.observed.records H ω a false).val.val index=(t,Sum.inl winner) := by
  have hg : E.observed.nativeGuard H ω a false =
      (fun t i ↦ if (E.observed.member a).reads.outputs i then
        E.observed.nativeScore H ω a false t i-(E.observed.member a).reads.actionBar else -1) := rfl
  let S := (E.observed.nativeSearch H ω a false index).reindex hg rfl release
  obtain ⟨t,ht,hh⟩ := native_finite_inner_coordinates
    (E.observed.member a).reads.outputs (E.observed.member a).reads.actionBar ν H
    error target need (E.observed.nativeScore H ω a false) S rfl hν H.coe_nonneg
    he hn enclosure winner enabled deadline pairs
  refine ⟨t,ht,?_⟩
  rw [E.observed.native_record_slot]
  have he := (E.observed.nativeSearch H ω a false index).reindex_event hg rfl release
  rw [he] at hh
  rw [hh]

/-- A checked interior deadline bounds the actual full-record time too. -/
theorem full_inner_record_before {ω : Ω} (index : ℕ) (winner : Fin (N a))
    (ν cut : ℝ) (error target need : Fin (N a) → ℝ)
    (release : E.observed.nativeRelease H ω a false index = 0)
    (hν : 0 < ν) (hcut : cut ∈ Icc (0 : ℝ) H)
    (he : ∀ j, 0 ≤ error j) (hn : ∀ j, error j < need j)
    (enclosure : ∀ t ∈ Icc (0 : ℝ) H, ∀ j,
      |E.observed.nativeScore H ω a false t j -
        (referenceActivity ν (target j) 0 t + (E.observed.member a).reads.actionBar - need j)|
          ≤ error j)
    (enabled : (E.observed.member a).reads.outputs winner = true)
    (deadline : need winner + error winner ≤ referenceActivity ν (target winner) 0 cut)
    (pairs : ∀ j, j ≠ winner → (E.observed.member a).reads.outputs j = true → 0 < target j →
      (need winner + error winner) * target j < (need j - error j) * target winner) :
    ∃ t ∈ Icc (0 : ℝ) H, t ≤ cut ∧
      (E.observed.records H ω a false).val.val index=(t,Sum.inl winner) := by
  have ht : 0 < target winner := by
    by_contra hh
    have hp : 0 < need winner + error winner := by linarith [hn winner,he winner]
    exact (not_lt_of_ge deadline) (unreachable_reference hν hp
      ((not_lt.mp hh).trans hp.le) hcut.1)
  have hg : E.observed.nativeGuard H ω a false =
      (fun t i ↦ if (E.observed.member a).reads.outputs i then
        E.observed.nativeScore H ω a false t i-(E.observed.member a).reads.actionBar else -1) := rfl
  let S := (E.observed.nativeSearch H ω a false index).reindex hg rfl release
  obtain ⟨t,htH,hit⟩ := native_finite_inner_coordinates
    (E.observed.member a).reads.outputs (E.observed.member a).reads.actionBar ν H
    error target need (E.observed.nativeScore H ω a false) S rfl hν H.coe_nonneg he hn
    enclosure winner enabled
    (deadline.trans ((referenceActivity_strictMono hν ht).monotone hcut.2)) pairs
  have hq : 0 ≤ (if (E.observed.member a).reads.outputs winner then
      E.observed.nativeScore H ω a false cut winner-(E.observed.member a).reads.actionBar
      else -1) := by
    rw [ite_eq_left enabled]
    linarith [(abs_le.mp (enclosure cut hcut winner)).1]
  obtain ⟨t',j,hit',ht'⟩ := native_qualified_by S hcut winner hq
  have hh := Option.some.inj (hit.symm.trans hit')
  have htime : t=t' := congrArg Prod.fst hh
  refine ⟨t,htH,htime ▸ ht',?_⟩
  rw [E.observed.native_record_slot]
  have htransport := (E.observed.nativeSearch H ω a false index).reindex_event hg rfl release
  rw [htransport] at hit
  rw [hit]

end
end MindFormal.A654StandardsWhole
