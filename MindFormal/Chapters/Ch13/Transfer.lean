import MindFormal.Run.ComparisonRace
import MindFormal.Equations.FiniteRaceTransfer
set_option linter.style.header false

namespace MindFormal.Choice
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- RT1.7 on the full moving own-noise mind. A coefficient-computed score
reference which has the held form, and a uniform bound on its computed error,
give all three finite tests on ONE event with the full box bill. The held
identity concerns only the reference; no actual writer or focus is frozen.
The inner test is strict; the outer test retains weak inequalities and ties. -/
theorem finite_race_own {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    {B : OwnBox E H} {C : LoadComparison B} (R : OutputComparison C)
    (hH : H ≤ E.horizon) (ν e : ℝ) (target need : Fin N → ℝ)
    (hν : 0 < ν) (he : 0 ≤ e) (hn : ∀ j, e < need j)
    (held : ∀ t ∈ Icc (0 : ℝ) H, ∀ j,
      R.score t j = referenceActivity ν (target j) 0 t + E.mind.reads.actionBar - need j)
    (error : ∀ t ∈ Icc (0 : ℝ) H, ∀ j, R.error t j ≤ e) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
      (∀ w, E.mind.reads.outputs w = true →
        need w + e ≤ referenceActivity ν (target w) 0 H →
        (∀ j, j ≠ w → E.mind.reads.outputs j = true → 0 < target j →
          (need w + e) * target j < (need j - e) * target w) →
        ∃ t ∈ Icc (0 : ℝ) H, E.supportRecord H false 0 ω = (t, Sum.inl w)) ∧
      (∀ t w, (((E.supportHistory ω).native H false).search 0).event = some (t, w) →
        need w - e ≤ referenceActivity ν (target w) 0 H ∧
        ∀ j, E.mind.reads.outputs j = true → 0 < target j →
          (need w - e) * target j ≤ (need j + e) * target w) ∧
      ((∀ j, E.mind.reads.outputs j = true →
        referenceActivity ν (target j) 0 H + e < need j) →
        E.supportRecord H false 0 ω = emptyActionSlot (Fin N)) := by
  obtain ⟨good,hgm,-,hm,hbounds⟩ := R.event hH
  refine ⟨good,hgm,hm,fun ω hω ↦ ?_⟩
  let G := E.supportHistory ω
  let S := (G.native H false).search 0
  have hr : (G.native H false).release 0 = 0 := NativeSchedule.initial_release _
  let S₀ := S.reindex rfl rfl hr
  have enc : ∀ t ∈ Icc (0 : ℝ) H, ∀ j,
      |G.reads.scores false (G.realPath t) j -
        (referenceActivity ν (target j) 0 t + E.mind.reads.actionBar - need j)| ≤ e := by
    intro t ht j
    rw [← held t ht j]
    exact (hbounds ω hω t ht j).trans (error t ht j)
  refine ⟨?_,?_,?_⟩
  · intro w hw hd hp
    obtain ⟨t,ht,hit⟩ := native_finite_inner E.mind.reads.outputs E.mind.reads.actionBar
      ν H e target need _ S₀ hν H.coe_nonneg he hn enc w hw hd hp
    have hit' : S.event = some (t, w) := (S.reindex_event rfl rfl hr).symm.trans hit
    exact ⟨t,ht,by rw [E.support_record_eq H false 0 ω,hit']; rfl⟩
  · intro t w hit
    exact native_finite_outer E.mind.reads.outputs E.mind.reads.actionBar ν H e
      target need _ S₀ hν hn enc ((S.reindex_event rfl rfl hr).trans hit)
  · intro hd
    have hit := native_finite_deferral E.mind.reads.outputs E.mind.reads.actionBar ν H e
      target need _ S₀ hν hn enc hd
    have hit' : S.event = none := (S.reindex_event rfl rfl hr).symm.trans hit
    rw [E.support_record_eq H false 0 ω,hit']
    rfl

end
end MindFormal.Choice
