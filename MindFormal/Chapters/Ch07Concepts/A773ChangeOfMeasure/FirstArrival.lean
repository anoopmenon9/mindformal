import MindFormal.Run.A773ChangeOfMeasure.Continuation
import MindFormal.Chapters.Ch07Concepts.ConceptRuns

set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! CC1.6 on the native run: the continuation after the first concept arrival.

The tested concepts are any finite family `c` of contents of one member under
a declared priority (the order of the index); `t_k` is each one's first
awareness time (`arrival`, time zero counted), and the first concept arrival
`t_*` is their minimum. The cut is `t_*` localized on the deadline `H`, a
stopping time (`firstCut_stopping`); the exclusive first label `i` by `H` is an
event known at it (`first_known`). The complete history at the cut is the
restart's retained state (every mind's state, both remaining releases, live
pulses, the calendar time `t_*`) with the flag that the second content has
already arrived. -/

namespace MindFormal.A773ChangeOfMeasure
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A699Shared A759CompleteRestart
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  {ι : Type*} [Finite ι] [LinearOrder ι]

/-- The first awareness time of each tested concept. -/
abbrev conceptArrival (a : A) (c : ι → Fin (N a)) (α : ℝ) (k : ι) : Ω → ℝ≥0∞ :=
  GivenHistoryRecords.arrival E.observed a (c k) α

/-- The first concept arrival localized on the deadline: the earliest first
awareness time of the tested concepts, or the deadline if none arrives by it. -/
def firstCut (a : A) (c : ι → Fin (N a)) (α : ℝ) (H : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (min (⨅ k, conceptArrival E a c α k ω) (H : ℝ≥0∞)).toNNReal

omit [Countable J] [Finite ι] [LinearOrder ι] in
theorem firstCut_coe (a : A) (c : ι → Fin (N a)) (α : ℝ) (H : ℝ≥0) (ω : Ω) :
    (firstCut E a c α H ω : ℝ≥0∞) = min (⨅ k, conceptArrival E a c α k ω) (H : ℝ≥0∞) :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))

omit [Countable J] [Finite ι] [LinearOrder ι] in
theorem firstCut_le (a : A) (c : ι → Fin (N a)) (α : ℝ) (H : ℝ≥0) (ω : Ω) :
    firstCut E a c α H ω ≤ H := by
  have h := firstCut_coe E a c α H ω
  have h2 : (firstCut E a c α H ω : ℝ≥0∞) ≤ H := h ▸ min_le_right _ _
  exact_mod_cast h2

omit [Countable J] [Finite ι] [LinearOrder ι] in
theorem conceptArrival_stopping (a : A) (c : ι → Fin (N a)) (α : ℝ) (k : ι) :
    IsStoppingTime ℱ (conceptArrival E a c α k) :=
  isStoppingTime_levelHit (GivenCompleteHistory.activity_adapted E.observed a (c k))
    (fun ω ↦ GivenCompleteHistory.activity_continuous E.observed a ω (c k)) α

omit [Countable J] [LinearOrder ι] in
theorem iInf_le_iff_exists [Nonempty ι] (f : ι → ℝ≥0∞) (t : ℝ≥0∞) :
    ⨅ k, f k ≤ t ↔ ∃ k, f k ≤ t := by
  obtain ⟨k0, hk0⟩ := Finite.exists_min f
  have h : ⨅ k, f k = f k0 := le_antisymm (iInf_le _ _) (le_iInf hk0)
  rw [h]
  exact ⟨fun h ↦ ⟨k0, h⟩, fun ⟨k, hk⟩ ↦ (hk0 k).trans hk⟩

omit [Countable J] [LinearOrder ι] in
/-- The first concept arrival localized on the deadline is a stopping time. -/
theorem firstCut_stopping [Nonempty ι] (a : A) (c : ι → Fin (N a)) (α : ℝ) (H : ℝ≥0) :
    IsStoppingTime ℱ (fun ω ↦ (firstCut E a c α H ω : WithTop ℝ≥0)) := by
  have heq : (fun ω ↦ (firstCut E a c α H ω : WithTop ℝ≥0)) =
      fun ω ↦ min (⨅ k, conceptArrival E a c α k ω) (H : WithTop ℝ≥0) :=
    funext fun ω ↦ firstCut_coe E a c α H ω
  rw [heq]
  refine IsStoppingTime.min_const ?_ H
  intro t
  have hset : {ω | ⨅ k, conceptArrival E a c α k ω ≤ (t : WithTop ℝ≥0)} =
      ⋃ k, {ω | conceptArrival E a c α k ω ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    exact iInf_le_iff_exists _ _
  rw [hset]
  exact MeasurableSet.iUnion fun k ↦ conceptArrival_stopping E a c α k t

omit [Countable J] [Finite ι] in
/-- On the exclusive first label `i` by `H`, the cut is `i`'s arrival. -/
theorem firstCut_eq_of_first [Nonempty ι] (a : A) (c : ι → Fin (N a)) (α : ℝ) (H : ℝ≥0)
    (i : ι) {ω : Ω} (h : exclusiveFirst (fun k ↦ conceptArrival E a c α k ω) (H : ℝ≥0∞) i) :
    (firstCut E a c α H ω : ℝ≥0∞) = conceptArrival E a c α i ω := by
  rw [firstCut_coe]
  have hle : ∀ k, conceptArrival E a c α i ω ≤ conceptArrival E a c α k ω := by
    intro k
    by_cases hk : k = i
    · rw [hk]
    · rcases h.2 k hk with h1 | ⟨h1, -⟩
      · exact h1.le
      · exact h1.le
  have hinf : ⨅ k, conceptArrival E a c α k ω = conceptArrival E a c α i ω :=
    le_antisymm (iInf_le _ _) (le_iInf hle)
  rw [hinf]
  exact min_eq_left h.1

omit [Countable J] in
/-- The exclusive first label by the deadline is known at the cut. -/
theorem first_known [Nonempty ι] (a : A) (c : ι → Fin (N a)) (α : ℝ) (H : ℝ≥0) (i : ι) :
    MeasurableSet[(firstCut_stopping E a c α H).measurableSpace]
      {ω | exclusiveFirst (fun k ↦ conceptArrival E a c α k ω) (H : ℝ≥0∞) i} := by
  set s := {ω | exclusiveFirst (fun k ↦ conceptArrival E a c α k ω) (H : ℝ≥0∞) i} with hsdef
  have hτ := conceptArrival_stopping E a c α
  -- the event is known at `i`'s own arrival
  have hs : MeasurableSet[(hτ i).measurableSpace] s := by
    have hrep : s = {ω | conceptArrival E a c α i ω ≤ (H : WithTop ℝ≥0)} ∩
        ⋂ k, ({_ω | k = i} ∪ (({ω | conceptArrival E a c α i ω ≤ conceptArrival E a c α k ω} \
          {ω | conceptArrival E a c α i ω = conceptArrival E a c α k ω}) ∪
          ({ω | conceptArrival E a c α i ω = conceptArrival E a c α k ω} ∩ {_ω | i < k}))) := by
      ext ω
      simp only [hsdef, exclusiveFirst, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union,
        mem_sdiff]
      refine and_congr Iff.rfl (forall_congr' fun k ↦ ?_)
      by_cases hk : k = i
      · simp [hk]
      · simp only [hk, false_or, ne_eq, not_false_eq_true, forall_const]
        constructor
        · rintro (h | h)
          · exact Or.inl ⟨h.le, h.ne⟩
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl (lt_of_le_of_ne h.1 h.2)
          · exact Or.inr h
    rw [hrep]
    refine ((hτ i).measurableSet_le' H).inter (MeasurableSet.iInter fun k ↦ ?_)
    refine (MeasurableSet.const _).union (MeasurableSet.union ?_ ?_)
    · exact (IsStoppingTime.measurableSet_le_stopping_time (hτ i) (hτ k)).diff
        (IsStoppingTime.measurableSet_eq_stopping_time (hτ i) (hτ k))
    · exact (IsStoppingTime.measurableSet_eq_stopping_time (hτ i) (hτ k)).inter
        (MeasurableSet.const _)
  -- transfer to the cut, which equals `i`'s arrival on the event
  rw [IsStoppingTime.measurableSet] at hs ⊢
  refine ⟨hs.1, fun t ↦ ?_⟩
  have hset : s ∩ {ω | (firstCut E a c α H ω : WithTop ℝ≥0) ≤ t} =
      s ∩ {ω | conceptArrival E a c α i ω ≤ t} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have he := firstCut_eq_of_first E a c α H i h1
      change (firstCut E a c α H ω : ℝ≥0∞) ≤ t at h2
      rwa [he] at h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have he := firstCut_eq_of_first E a c α H i h1
      change (firstCut E a c α H ω : ℝ≥0∞) ≤ t
      rwa [he]
  rw [hset]
  exact hs.2 t

/-- The complete history at the first concept arrival: the restart's retained
state (with the calendar time `t_*`) and the flag that the second content has
already arrived. -/
def firstHistory [Nonempty ι] (a : A) (c : ι → Fin (N a)) (α : ℝ) (H : ℝ≥0)
    (ℓ : Fin (N a)) (ω : Ω) : (MindsEntering A N n V Λ × ℝ≥0) × Bool :=
  (cutRetained hB E (firstCut_stopping E a c α H) (firstCut E a c α H) ω,
    @decide (GivenHistoryRecords.arrival E.observed a ℓ α ω ≤ firstCut E a c α H ω)
      (Classical.propDecidable _))

variable [Finite J] {Rec : Type*} [MeasurableSpace Rec]

/-- CC1.6's continuation function: one if the second content has already
arrived; otherwise the restart kernel's chance, from the retained state, that
the continuation brings it to the level within the remaining time `H - t_*`. -/
def continuationChance (u : ℝ≥0 → GroupInput A N) {I : Instrument A N n V Λ ℝ≥0 Unit Rec}
    (P : WellPosed hB E.observed.member (presentationWorld u) I) (a : A) (ℓ : Fin (N a))
    (α : ℝ) (H : ℝ≥0) (h : (MindsEntering A N n V Λ × ℝ≥0) × Bool) : ℝ≥0∞ :=
  if h.2 then 1 else
    cutKernel hB noData P h.1 {ρ | recordArrival a ℓ α ρ ≤ ((H - h.1.2 : ℝ≥0) : WithTop ℝ≥0)}

/-- CC1.6 on the native run. For every complete native experiment with the
activity-only floor under a declared action-independent presentation, any
finite tested-concept family with a declared priority, level `α`, deadline `H`,
second content `ℓ` and first label `i`: the cut at the first concept arrival
localized on `H` is a stopping time, the complete history there (retained state
with `t_*`, and the already-arrived flag) and the first-label event are known
at it; the chance that `i` is first by `H` and `ℓ` arrives by `H` is the
integral over the first-label event of the continuation function of the
complete history; and, for a first label of positive probability, the
conditional arrival chance is that integral over the first label's chance. -/
theorem first_arrival_continuation [Nonempty ι] (floor : A674GeneralNoise.FloorOnly E)
    (u : ℝ≥0 → GroupInput A N) (hpres : ∀ t h ω, E.receipts.emit t h ω = u t)
    (I : Instrument A N n V Λ ℝ≥0 Unit Rec)
    (P : WellPosed hB E.observed.member (presentationWorld u) I)
    (a : A) (c : ι → Fin (N a)) (α : ℝ) (H : ℝ≥0) (ℓ : Fin (N a)) (i : ι) :
    (Measurable[(firstCut_stopping E a c α H).measurableSpace]
        (firstHistory E a c α H ℓ) ∧
      MeasurableSet[(firstCut_stopping E a c α H).measurableSpace]
        {ω | exclusiveFirst (fun k ↦ conceptArrival E a c α k ω) (H : ℝ≥0∞) i}) ∧
    μ ({ω | exclusiveFirst (fun k ↦ conceptArrival E a c α k ω) (H : ℝ≥0∞) i} ∩
        {ω | GivenHistoryRecords.arrival E.observed a ℓ α ω ≤ H}) =
      ∫⁻ ω in {ω | exclusiveFirst (fun k ↦ conceptArrival E a c α k ω) (H : ℝ≥0∞) i},
        continuationChance E u P a ℓ α H (firstHistory E a c α H ℓ ω) ∂μ ∧
    (μ {ω | exclusiveFirst (fun k ↦ conceptArrival E a c α k ω) (H : ℝ≥0∞) i} ≠ 0 →
      μ[{ω | GivenHistoryRecords.arrival E.observed a ℓ α ω ≤ H} |
          {ω | exclusiveFirst (fun k ↦ conceptArrival E a c α k ω) (H : ℝ≥0∞) i}] =
        (∫⁻ ω in {ω | exclusiveFirst (fun k ↦ conceptArrival E a c α k ω) (H : ℝ≥0∞) i},
          continuationChance E u P a ℓ α H (firstHistory E a c α H ℓ ω) ∂μ) /
          μ {ω | exclusiveFirst (fun k ↦ conceptArrival E a c α k ω) (H : ℝ≥0∞) i}) := by
  set hσ := firstCut_stopping E a c α H
  set σ := firstCut E a c α H
  set F := {ω | exclusiveFirst (fun k ↦ conceptArrival E a c α k ω) (H : ℝ≥0∞) i}
  have hF : MeasurableSet[hσ.measurableSpace] F := first_known E a c α H i
  have hσm : Measurable[hσ.measurableSpace] σ := by
    simpa only [WithTop.untopD_coe] using hσ.measurable.untopD 0
  have hτℓ : IsStoppingTime ℱ (GivenHistoryRecords.arrival E.observed a ℓ α) :=
    isStoppingTime_levelHit (GivenCompleteHistory.activity_adapted E.observed a ℓ)
      (fun ω ↦ GivenCompleteHistory.activity_continuous E.observed a ω ℓ) α
  have hflag : MeasurableSet[hσ.measurableSpace]
      {ω | GivenHistoryRecords.arrival E.observed a ℓ α ω ≤ (σ ω : WithTop ℝ≥0)} :=
    IsStoppingTime.measurableSet_stopping_time_le hτℓ hσ
  have hhist : Measurable[hσ.measurableSpace] (firstHistory E a c α H ℓ) := by
    refine (cutRetained_known hB E hσ hσm).prodMk ?_
    let _ : MeasurableSpace Ω := hσ.measurableSpace
    refine measurable_to_bool ?_
    convert hflag using 1
    ext ω
    simp only [mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_ofPred_eq]
    rfl
  have hnum := continuation_arrival hB E floor u hpres hσ (firstCut_le E a c α H) I P a ℓ α hF
  have hnum' : μ (F ∩ {ω | GivenHistoryRecords.arrival E.observed a ℓ α ω ≤ H}) =
      ∫⁻ ω in F, continuationChance E u P a ℓ α H (firstHistory E a c α H ℓ ω) ∂μ := by
    rw [hnum]
    refine lintegral_congr fun ω ↦ ?_
    simp only [continuationChance, firstHistory, decide_eq_true_eq]
    rfl
  refine ⟨⟨hhist, hF⟩, hnum', fun hpos ↦ ?_⟩
  rw [cond_apply (hσ.measurableSpace_le _ hF), hnum', ENNReal.div_eq_inv_mul]

end
end MindFormal.A773ChangeOfMeasure
