import MindFormal.Run.A640ImaginedGoal.Disagreement
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

local instance markSingleton (N : ℕ) : MeasurableSingletonClass (Fin N ⊕ Unit) where
  measurableSet_singleton x := by
    apply measurableSet_sum_iff.mpr
    cases x <;> constructor <;> simp

theorem slot_eq_measurable {Ω : Type*} {m : MeasurableSpace Ω} {N : ℕ}
    {f g : Ω → ActionSlot (Fin N)} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {ω | f ω = g ω} := by
  have h := (measurableSet_eq_fun hf.fst hg.fst).inter (measurableSet_eq_fun hf.snd hg.snd)
  convert h using 1
  ext ω
  exact Prod.ext_iff

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
  {N n : ℕ} {V Λ : Type*} [Finite V] [Finite Λ]
  (reads : PhysicalNativeReads N n V) (pause : Bool → ℝ) (hp : ∀ c, 0 < pause c)
  {X Y : ℝ≥0 → Ω → MindState (Fin N) n V Λ}
  (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
  (hX : ∀ ω, Continuous fun t ↦ X t ω) (hY : ∀ ω, Continuous fun t ↦ Y t ω)
  (H : ℝ≥0)

include hXa in
theorem censored_slot_measurable (t : ℝ≥0) (c : Bool) (j : ℕ) :
    Measurable[ℱ t] fun ω ↦
      (censorHistory t (procRecord reads pause hp hX H ω c)).val j := by
  have hm := knownAt_procRecords reads pause hp hXa hX H
    (isStoppingTime_const ℱ t) t
  simp only [le_refl, ite_true] at hm
  exact (measurable_pi_apply j).comp (measurable_subtype_coe.comp
    (measurable_subtype_coe.comp ((measurable_pi_apply c).comp hm)))

def differenceStop (cap : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  firstDifference cap (procRecord reads pause hp hX H ω false)
    (procRecord reads pause hp hY H ω false)

include hXa hYa in
theorem differenceStop_isStoppingTime (cap : ℕ) :
    IsStoppingTime ℱ (differenceStop reads pause hp hX hY H cap) := by
  intro t
  have he : {ω | differenceStop reads pause hp hX hY H cap ω ≤ t} =
      {ω | ∃ j < cap,
        (censorHistory t (procRecord reads pause hp hX H ω false)).val j ≠
        (censorHistory t (procRecord reads pause hp hY H ω false)).val j} := by
    ext ω
    exact firstDifference_le cap _ _ (pathRecord_chronological _ _ _ _ _ _)
      (pathRecord_chronological _ _ _ _ _ _) t
  rw [he]
  simp only [ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  by_cases hj : j < cap
  · simp only [hj, true_and]
    exact (slot_eq_measurable
      (censored_slot_measurable reads pause hp hXa hX H t false j)
      (censored_slot_measurable reads pause hp hYa hY H t false j)).compl
  · simp only [hj, false_and, ofPred_false]
    exact @MeasurableSet.empty Ω (ℱ t)

def focusStop (ω : Ω) : WithTop ℝ≥0 :=
  eventTime ((procRecord reads pause hp hX H ω true).val 0)

include hXa in
theorem focusStop_isStoppingTime : IsStoppingTime ℱ (focusStop reads pause hp hX H) := by
  intro t
  have he : {ω | focusStop reads pause hp hX H ω ≤ t} =
      {ω | SlotFull ((censorHistory t (procRecord reads pause hp hX H ω true)).val 0)} := by
    ext ω
    change eventTime ((procRecord reads pause hp hX H ω true).val 0) ≤ t ↔
      SlotFull ((censorHistory t (procRecord reads pause hp hX H ω true)).val 0)
    have hc := censor_visible (procRecord reads pause hp hX H ω true)
      (pathRecord_chronological _ _ _ _ _ _) t 0
    rw [eventTime_le, hc, visible_full]
  rw [he]
  have hm := censored_slot_measurable reads pause hp hXa hX H t true 0
  exact measurableSet_slotFull hm

end
end MindFormal.A640ImaginedGoal
