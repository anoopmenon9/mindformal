import MindFormal.Tools.CarrierReads
set_option linter.style.header false

namespace MindFormal
noncomputable section
open MeasureTheory Set
open scoped NNReal
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}

/-- A continuous adapted path's closed-level hit in any closed interval
is measurable, including a singleton interval. -/
theorem measurableSet_interval_hit {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous fun t ↦ X t ω)
    (a b : ℝ≥0) (level : ℝ) :
    MeasurableSet {ω | ∃ t ∈ Icc a b, level ≤ X t ω} := by
  let G := fun t ω (_ : Unit) ↦ X t ω - level
  have hs : IsStoppingTime ℱ (nativeTime G (fun _ ↦ (a : WithTop ℝ≥0))) :=
    isStoppingTime_nativeTime (fun _ t ↦ (hX t).sub stronglyMeasurable_const)
      (fun ω _ ↦ (hc ω).sub continuous_const) (isStoppingTime_const ℱ a)
  have he : {ω | ∃ t ∈ Icc a b, level ≤ X t ω} =
      {ω | nativeTime G (fun _ ↦ (a : WithTop ℝ≥0)) ω ≤ b} := by
    ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, nativeTime_le_iff (fun _ ↦ (hc ω).sub continuous_const) b]
    simp only [G, WithTop.coe_le_coe, sub_nonneg, exists_const, mem_Icc]
    constructor
    · rintro ⟨t,⟨h1,h2⟩,h3⟩
      exact ⟨t,h2,h1,h3⟩
    · rintro ⟨t,h2,h1,h3⟩
      exact ⟨t,⟨h1,h2⟩,h3⟩
  rw [he]
  exact ℱ.le b _ (hs b)

/-- Strict positive excursions are a countable union of closed positive
level hits. No discreteness or sampling assumption replaces continuity. -/
theorem measurableSet_interval_positive {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous fun t ↦ X t ω)
    (a b : ℝ≥0) : MeasurableSet {ω | ∃ t ∈ Icc a b, 0 < X t ω} := by
  have he : {ω | ∃ t ∈ Icc a b, 0 < X t ω} =
      ⋃ k : ℕ, {ω | ∃ t ∈ Icc a b, 1 / ((k : ℝ) + 1) ≤ X t ω} := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨t,ht,hp⟩
      obtain ⟨k,hk⟩ := exists_nat_one_div_lt hp
      exact ⟨k,t,ht,hk.le⟩
    · rintro ⟨k,t,ht,hk⟩
      exact ⟨t,ht,(by positivity : 0 < (1 : ℝ) / ((k : ℝ) + 1)).trans_le hk⟩
  rw [he]
  exact MeasurableSet.iUnion fun k ↦ measurableSet_interval_hit hX hc a b _

/-- Whole-interval cue presence and absence of every fixed meaning
carrier form a measurable event. The empty carrier set is allowed. -/
theorem measurableSet_unrecognized_interval {C : Type*} [Finite C]
    (X : ℝ≥0 → Ω → C → ℝ) (hX : ∀ i, StronglyAdapted ℱ fun t ω ↦ X t ω i)
    (hc : ∀ ω i, Continuous fun t ↦ X t ω i) (cue : C) (carriers : Finset C)
    (a b : ℝ≥0) :
    MeasurableSet {ω | ∀ t ∈ Icc a b, 0 ≤ X t ω cue ∧ ∀ i ∈ carriers, X t ω i < 0} := by
  have hcue : MeasurableSet {ω | ¬ ∃ t ∈ Icc a b, 0 < -X t ω cue} :=
    (measurableSet_interval_positive (fun t ↦ (hX cue t).neg)
      (fun ω ↦ (hc ω cue).neg) a b).compl
  have hmean (i : C) : MeasurableSet {ω | ¬ ∃ t ∈ Icc a b, 0 ≤ X t ω i} :=
    (measurableSet_interval_hit (hX i) (fun ω ↦ hc ω i) a b 0).compl
  have he : {ω | ∀ t ∈ Icc a b, 0 ≤ X t ω cue ∧ ∀ i ∈ carriers, X t ω i < 0} =
      {ω | ¬ ∃ t ∈ Icc a b, 0 < -X t ω cue} ∩
        ⋂ i ∈ carriers, {ω | ¬ ∃ t ∈ Icc a b, 0 ≤ X t ω i} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · intro h
      exact ⟨fun ⟨t,ht,hn⟩ ↦ (not_lt_of_ge (h t ht).1) (neg_pos.mp hn),
        fun i hi ⟨t,ht,hn⟩ ↦ (not_le_of_gt ((h t ht).2 i hi)) hn⟩
    · rintro ⟨hcue,hmean⟩ t ht
      exact ⟨le_of_not_gt (fun hn ↦ hcue ⟨t,ht,neg_pos.mpr hn⟩),
        fun i hi ↦ lt_of_not_ge (fun hn ↦ hmean i hi ⟨t,ht,hn⟩)⟩
  rw [he]
  exact hcue.inter (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ hmean i)

end
end MindFormal
