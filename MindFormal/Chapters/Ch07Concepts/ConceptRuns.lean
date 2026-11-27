import MindFormal.Run.OwnLoading
import MindFormal.Chapters.Ch06.MovingTargetComparison
import MindFormal.Chapters.Ch06.NoiseThreshold
import MindFormal.Chapters.Ch07.PairingHistory
import MindFormal.Chapters.Ch08.ValueCurves
import MindFormal.Chapters.Ch07.CouplingReads
import MindFormal.Chapters.Ch07.ActRace
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
Chapter 7's (Concepts) statements about the actual run: the exclusive and non-exclusive first labels
(10.10's observables), the chance of a path event as the limit over the truncations (10.10
(CC1.G1)–(CC1.G2)), the activity bounds by the moving-target comparison with the run's own
innovation (10.17 (CC9.12), (CC9.15)), and the signed write bound along two runs (10.17 (CC9.5),
10.18 (AB1.4)). Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal ENNReal BigOperators Topology

/-! ### First labels -/

section labels

variable {ι : Type*} [LinearOrder ι]

/-- The exclusive first label by H under the declared priority (the order of ι): i arrives by H, and
every other concept arrives strictly later, or at the same time but later in priority. -/
def exclusiveFirst (τ : ι → ℝ≥0∞) (H : ℝ≥0∞) (i : ι) : Prop :=
  τ i ≤ H ∧ ∀ ℓ, ℓ ≠ i → τ i < τ ℓ ∨ (τ i = τ ℓ ∧ i < ℓ)

theorem exclusiveFirst_unique (τ : ι → ℝ≥0∞) (H : ℝ≥0∞) {i j : ι}
    (hi : exclusiveFirst τ H i) (hj : exclusiveFirst τ H j) : i = j := by
  by_contra hij
  rcases hi.2 j (Ne.symm hij) with h1 | ⟨h1, h2⟩ <;>
    rcases hj.2 i hij with h3 | ⟨h3, h4⟩
  · exact absurd (h1.trans h3) (lt_irrefl _)
  · rw [h3] at h1; exact lt_irrefl _ h1
  · rw [h1] at h3; exact lt_irrefl _ h3
  · exact absurd (h2.trans h4) (lt_irrefl _)

theorem exists_exclusiveFirst_iff [Finite ι] (τ : ι → ℝ≥0∞) (H : ℝ≥0∞) :
    (∃ i, exclusiveFirst τ H i) ↔ ∃ i, τ i ≤ H := by
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i, hi.1⟩
  · rintro ⟨i0, hi0⟩
    have := Fintype.ofFinite ι
    obtain ⟨i, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun i ↦ toLex (τ i, i))
      ⟨i0, Finset.mem_univ _⟩
    refine ⟨i, ?_, fun ℓ hℓ ↦ ?_⟩
    · have h := hmin i0 (Finset.mem_univ _)
      have : τ i ≤ τ i0 := by
        rcases (Prod.Lex.le_iff).1 h with h | ⟨h, -⟩
        · exact h.le
        · exact h.le
      exact this.trans hi0
    · have h := hmin ℓ (Finset.mem_univ _)
      have hne : toLex (τ i, i) ≠ toLex (τ ℓ, ℓ) := fun he ↦ hℓ (by
        have := congrArg (fun p ↦ (ofLex p).2) he; exact this.symm)
      exact Prod.Lex.lt_iff.1 (lt_of_le_of_ne h hne)

/-- With some concept aware at the start (τ_ℓ=0), the exclusive first label is exactly the
highest-priority initially aware concept, and the non-exclusive read holds exactly for the initially
aware concepts. -/
theorem initially_aware_labels (τ : ι → ℝ≥0∞) (H : ℝ≥0∞) (h0 : ∃ ℓ, τ ℓ = 0) (i : ι) :
    (exclusiveFirst τ H i ↔ τ i = 0 ∧ ∀ ℓ, ℓ < i → τ ℓ ≠ 0) ∧
    ((τ i ≤ H ∧ ∀ ℓ, τ i ≤ τ ℓ) ↔ τ i = 0) := by
  obtain ⟨ℓ0, hℓ0⟩ := h0
  constructor
  · constructor
    · rintro ⟨hH, h⟩
      have hi0 : τ i = 0 := by
        by_cases hl : ℓ0 = i
        · rw [← hl]; exact hℓ0
        · rcases h ℓ0 hl with h1 | ⟨h1, -⟩
          · rw [hℓ0] at h1; exact absurd h1 (not_lt.2 (zero_le))
          · rw [h1, hℓ0]
      refine ⟨hi0, fun ℓ hℓ h ↦ ?_⟩
      rcases (‹∀ ℓ, ℓ ≠ i → _› ℓ (ne_of_lt hℓ)) with h1 | ⟨-, h2⟩
      · rw [hi0, h] at h1; exact lt_irrefl _ h1
      · exact absurd (hℓ.trans h2) (lt_irrefl _)
    · rintro ⟨hi0, hbefore⟩
      refine ⟨by rw [hi0]; exact zero_le, fun ℓ hℓ ↦ ?_⟩
      rcases lt_or_gt_of_ne hℓ with h | h
      · exact Or.inl (by rw [hi0]; exact pos_iff_ne_zero.2 (hbefore ℓ h))
      · by_cases hz : τ ℓ = 0
        · exact Or.inr ⟨by rw [hi0, hz], h⟩
        · exact Or.inl (by rw [hi0]; exact pos_iff_ne_zero.2 hz)
  · constructor
    · rintro ⟨-, h⟩
      have := h ℓ0
      rw [hℓ0] at this
      exact le_antisymm this (zero_le)
    · intro hi0
      exact ⟨by rw [hi0]; exact zero_le, fun ℓ ↦ by rw [hi0]; exact zero_le⟩

open Classical in
/-- The first record (label, time) by H under the declared priority: the exclusive first label with
its arrival time, or the missing label o (at time zero) when nothing arrives by H. -/
noncomputable def firstRecord {L : Type*} (lab : ι → L) (o : L) (τ : ι → ℝ≥0∞) (H : ℝ≥0∞) : L × ℝ :=
  if h : ∃ i, exclusiveFirst τ H i then (lab h.choose, (τ h.choose).toReal) else (o, 0)

theorem firstRecord_of_exclusive {L : Type*} (lab : ι → L) (o : L) (τ : ι → ℝ≥0∞) (H : ℝ≥0∞)
    {i : ι} (hi : exclusiveFirst τ H i) : firstRecord lab o τ H = (lab i, (τ i).toReal) := by
  have h : ∃ i, exclusiveFirst τ H i := ⟨i, hi⟩
  have he : h.choose = i := exclusiveFirst_unique τ H h.choose_spec hi
  simp only [firstRecord, h, dite_true, he]

theorem firstRecord_of_none {L : Type*} (lab : ι → L) (o : L) (τ : ι → ℝ≥0∞) (H : ℝ≥0∞)
    (hn : ∀ i, ¬ exclusiveFirst τ H i) : firstRecord lab o τ H = (o, 0) := by
  have h : ¬ ∃ i, exclusiveFirst τ H i := not_exists.2 hn
  simp only [firstRecord, h, dite_false]

/-- The exclusive first-label events of measurable arrival times are measurable. -/
theorem measurableSet_exclusiveFirst {Ω : Type*} [MeasurableSpace Ω] [Countable ι]
    (τ : ι → Ω → ℝ≥0∞) (hτ : ∀ k, Measurable (τ k)) (H : ℝ≥0∞) (i : ι) :
    MeasurableSet {z | exclusiveFirst (fun k ↦ τ k z) H i} := by
  have h1 : ∀ k ℓ, Measurable fun z ↦ τ k z < τ ℓ z := fun k ℓ ↦
    measurableSet_setOfPred.1 (measurableSet_lt (hτ k) (hτ ℓ))
  have h3 : Measurable fun z ↦ τ i z ≤ H :=
    measurableSet_setOfPred.1 (measurableSet_le (hτ i) measurable_const)
  exact measurableSet_setOfPred.2 (h3.and (Measurable.forall fun ℓ ↦ measurable_const.imp
    ((h1 i ℓ).or (((hτ i).eq (hτ ℓ)).and measurable_const))))

/-- Exclusive first-arrival chances sum to the chance that at least one concept arrives by H,
leaving the no-arrival mass. -/
theorem exclusive_partition {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    [Fintype ι] (τ : ι → Ω → ℝ≥0∞) (hτ : ∀ k, Measurable (τ k)) (H : ℝ≥0∞) :
    ∑ k, μ.real {z | exclusiveFirst (fun k ↦ τ k z) H k} = μ.real {z | ∃ k, τ k z ≤ H} := by
  have hset : {z | ∃ k, τ k z ≤ H} = ⋃ k, {z | exclusiveFirst (fun k ↦ τ k z) H k} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact (exists_exclusiveFirst_iff (fun k ↦ τ k z) H).symm
  have hdisj : Pairwise fun k ℓ ↦ Disjoint {z | exclusiveFirst (fun k ↦ τ k z) H k}
      {z | exclusiveFirst (fun k ↦ τ k z) H ℓ} := by
    intro k ℓ hkℓ
    refine Set.disjoint_left.2 fun z hk hℓ ↦ hkℓ ?_
    exact exclusiveFirst_unique (fun k ↦ τ k z) H hk hℓ
  rw [hset, measureReal_iUnion_fintype hdisj fun k ↦ measurableSet_exclusiveFirst τ hτ H k]

end labels

/-- Joint holding through an infimum: on a nonempty interval a continuous activity has infimum at
least α exactly when it is at least α throughout. -/
theorem holding_iff_inf {x : ℝ → ℝ} {H0 H : ℝ} (h : H0 ≤ H) (hx : ContinuousOn x (Icc H0 H))
    (α : ℝ) : α ≤ ⨅ t : Icc H0 H, x t ↔ ∀ t ∈ Icc H0 H, α ≤ x t := by
  have : Nonempty (Icc H0 H) := ⟨⟨H0, le_rfl, h⟩⟩
  have hb : BddBelow (range fun t : Icc H0 H ↦ x t) := by
    rw [← Set.image_eq_range]
    exact (isCompact_Icc.image_of_continuousOn hx).bddBelow
  rw [le_ciInf_iff hb]
  exact ⟨fun h' t ht ↦ h' ⟨t, ht⟩, fun h' t ↦ h' t t.2⟩

/-! ### The chance of a path event as the limit over the truncations -/

namespace StateExperiment

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- 02.12: almost surely, at every level whose exit is at or beyond the horizon, the run on the
mind's own driver is that level's run. -/
theorem own_run_levels : ∀ᵐ ω ∂E.ground.μ, ∀ k : ℕ,
    (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω →
      E.own.data.toPhysicalNoiseData.globalData ω =
        (E.level k).toNoise.data.toPhysicalNoiseData.globalData ω := by
  filter_upwards [E.ownPath_eq] with ω h1 k hk
  set S := E.own.data.toPhysicalNoiseData
  set S' := (E.level k).toNoise.data.toPhysicalNoiseData
  have hp : (fun t ↦ S.driver.path t ω) = fun t ↦ S'.driver.path t ω :=
    funext fun t ↦ funext fun c ↦ h1 k hk t c
  have h0 : S.driver.path 0 ω = S'.driver.path 0 ω := congrFun hp 0
  have hgood : S.Good ω ↔ S'.Good ω := by
    unfold PhysicalNoiseData.Good
    rw [hp, h0]
    exact Iff.rfl
  refine PhysicalGlobalData.ext_of rfl rfl ?_ ?_ rfl rfl
  · simp only [PhysicalNoiseData.globalData]
    by_cases hg : S'.Good ω
    · simp only [hg, hgood.mpr hg, dite_true]
      ext t : 1
      exact congrFun hp t
    · have hg' : ¬ S.Good ω := fun h ↦ hg (hgood.mp h)
      simp only [hg, hg', dite_false]
  · simp only [PhysicalNoiseData.globalData]
    by_cases hg : S'.Good ω
    · simp only [hg, hgood.mpr hg, ite_true]
      rfl
    · have hg' : ¬ S.Good ω := fun h ↦ hg (hgood.mp h)
      funext t h
      simp only [hg, hg', ite_false]

/-- (CC1.G2): the chance of any path event of the run on the mind's own noise is the limit over the
truncation levels of the chance that the level's exit is at or beyond the horizon and the level's
own run has the event. -/
theorem own_event_limit (Q : PhysicalGlobalData N n T Λ → Prop) :
    Tendsto (fun k : ℕ ↦ E.ground.μ {ω | (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω ∧
        Q ((E.level k).toNoise.data.toPhysicalNoiseData.globalData ω)}) atTop
      (𝓝 (E.ground.μ {ω | Q (E.own.data.toPhysicalNoiseData.globalData ω)})) := by
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  set D := {ω | Q (E.own.data.toPhysicalNoiseData.globalData ω)}
  set A : ℕ → Set Ω := fun k ↦ {ω | (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω}
  have hae : ∀ k, {ω | (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω ∧
      Q ((E.level k).toNoise.data.toPhysicalNoiseData.globalData ω)} =ᵐ[E.ground.μ] D ∩ A k := by
    intro k
    filter_upwards [E.own_run_levels] with ω hω
    apply propext
    change (_ ∧ _) ↔ (_ ∧ _)
    constructor
    · rintro ⟨hk, hq⟩; exact ⟨by change Q _; rw [hω k hk]; exact hq, hk⟩
    · rintro ⟨hq, hk⟩; exact ⟨hk, by rw [← hω k hk]; exact hq⟩
  simp_rw [measure_congr (hae _)]
  have hc : ∀ k, (A k)ᶜ = {ω | (E.bridge.level k).ownExit ω < E.horizon} := fun k ↦ by
    ext ω
    simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hlim := E.level_exit_tendsto
  have hup : ∀ k, E.ground.μ (D ∩ A k) ≤ E.ground.μ D := fun k ↦ measure_mono inter_subset_left
  have hlow : ∀ k, E.ground.μ D - E.ground.μ {ω | (E.bridge.level k).ownExit ω < E.horizon} ≤
      E.ground.μ (D ∩ A k) := by
    intro k
    rw [tsub_le_iff_right, ← hc k]
    calc E.ground.μ D ≤ E.ground.μ ((D ∩ A k) ∪ (A k)ᶜ) := measure_mono fun ω hω ↦ by
          by_cases h : ω ∈ A k
          · exact Or.inl ⟨hω, h⟩
          · exact Or.inr h
      _ ≤ _ := measure_union_le _ _
  have hl : Tendsto (fun k ↦ E.ground.μ D -
      E.ground.μ {ω | (E.bridge.level k).ownExit ω < E.horizon}) atTop (𝓝 (E.ground.μ D)) := by
    have := ENNReal.Tendsto.sub tendsto_const_nhds hlim (Or.inl (measure_ne_top E.ground.μ D))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds hlow hup

end StateExperiment

/-! ### First-label and latency certificates on the corridor (10.14 (CC5.1), 10.10 (CC1.9)) -/

namespace StateLearning

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J] (S : StateLearning Ω N n T Λ J)

/-- (CC1.9), the first-label/latency certificates on the mind's run on its own noise: when the
truncation contains the corridor and the input is known within its bound (ε_u=0), almost surely on
the corridor's event, if the reference activity of concept i is above α+𝓔_H at t₊ ≤ H, every
rival's stays below α−𝓔_H on [0,t₊] and i's own stays below α−𝓔_H on [0,t₋), then on the run on
the mind's own driver i holds the exclusive first label by H and the first record is (i,t) with t in
[t₋,t₊]; if every concept's reference stays below α−𝓔_H on [0,H], the record is the missing label.
On that event the run on the mind's own driver is the learning run through the corridor's horizon
(`own_eq_run`), within 𝓔_H of the reference. -/
theorem own_record_certificates (hC : S.Contained) (hεu : S.control.εu = 0) {ι L : Type*}
    [LinearOrder ι] (c : ι → Fin N) (lab : ι → L) (o : L) (α : ℝ) {H : ℝ≥0} (hH : H ≤ S.horizon) :
    ∀ᵐ z ∂S.run.data.μ, z ∈ S.run.good →
    (∀ (i : ι) (tm tp : ℝ≥0), tm ≤ tp → tp ≤ H →
      α + S.run.control.error < S.run.refCoordinate z (.inr (.inl (c i))) tp →
      (∀ ℓ, ℓ ≠ i → ∀ s ∈ Icc 0 (tp : ℝ),
        S.run.refCoordinate z (.inr (.inl (c ℓ))) s < α - S.run.control.error) →
      (∀ s ∈ Ico 0 (tm : ℝ),
        S.run.refCoordinate z (.inr (.inl (c i))) s < α - S.run.control.error) →
      exclusiveFirst
        (fun k ↦ awarenessTime S.experiment.own.data.toPhysicalNoiseData (c k) α z) H i ∧
      ∃ t ∈ Icc (tm : ℝ) tp, firstRecord lab o
        (fun k ↦ awarenessTime S.experiment.own.data.toPhysicalNoiseData (c k) α z) H =
          (lab i, t)) ∧
    ((∀ k, ∀ s ∈ Icc 0 (H : ℝ),
        S.run.refCoordinate z (.inr (.inl (c k))) s < α - S.run.control.error) →
      firstRecord lab o
        (fun k ↦ awarenessTime S.experiment.own.data.toPhysicalNoiseData (c k) α z) H =
          (o, 0)) := by
  filter_upwards [S.own_eq_run hC hεu] with z hown hz
  set P := S.experiment.own.data.toPhysicalNoiseData
  set τ := fun k ↦ awarenessTime P (c k) α z
  set E := S.run.control.error
  have dist : ∀ (j : Fin N) (t : ℝ), t ∈ Icc 0 (H : ℝ) →
      |mindActivity ((P.globalData z).state t) j - S.run.refCoordinate z (.inr (.inl j)) t| ≤
        E := by
    intro j t ht
    have ht' : t ∈ Icc 0 (S.horizon : ℝ) := ⟨ht.1, ht.2.trans (by exact_mod_cast hH)⟩
    have h := learningRun_coordinate_distance S.run z hz (.inr (.inl j)) t ht'
    change |(P.globalData z).state t (.inr (.inl j)) - _| ≤ E
    rw [hown hz t ht']
    exact h
  have hle : ∀ k (q : ℝ≥0), q ≤ H → τ k ≤ q →
      ∃ s ∈ Icc 0 (q : ℝ), α ≤ mindActivity ((P.globalData z).state s) (c k) := fun k q _ h ↦
    (awarenessTime_le_iff P (c k) α z q).1 h
  have hnot : ∀ k (q : ℝ≥0), q ≤ H →
      (∀ s ∈ Icc 0 (q : ℝ), S.run.refCoordinate z (.inr (.inl (c k))) s < α - E) →
        (q : ℝ≥0∞) < τ k := by
    intro k q hq hb
    by_contra hc
    push Not at hc
    obtain ⟨s, hs, hα⟩ := hle k q hq hc
    have := abs_le.mp (dist (c k) s ⟨hs.1, hs.2.trans (by exact_mod_cast hq)⟩)
    linarith [hb s hs]
  refine ⟨fun i tm tp htmp htp hup hriv hownc ↦ ?_, fun hall ↦ ?_⟩
  · have hτp : τ i ≤ tp := (awarenessTime_le_iff P (c i) α z tp).2 ⟨tp, ⟨tp.coe_nonneg, le_rfl⟩, by
      have := abs_le.mp (dist (c i) tp ⟨tp.coe_nonneg, by exact_mod_cast htp⟩); linarith⟩
    have hex : exclusiveFirst τ H i := ⟨hτp.trans (by exact_mod_cast htp), fun ℓ hℓ ↦
      Or.inl (hτp.trans_lt (hnot ℓ tp htp (hriv ℓ hℓ)))⟩
    have hτm : (tm : ℝ≥0∞) ≤ τ i := by
      by_contra hc
      push Not at hc
      obtain ⟨q, hq1, hq2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
      have hqm : q < tm := by exact_mod_cast hq2
      obtain ⟨s, hs, hα⟩ := hle i q (hqm.le.trans (htmp.trans htp)) hq1.le
      have hsm : s < tm := lt_of_le_of_lt hs.2 (by exact_mod_cast hqm)
      have := abs_le.mp (dist (c i) s ⟨hs.1, (hsm.le.trans (by exact_mod_cast htmp)).trans
        (by exact_mod_cast htp)⟩)
      linarith [hownc s ⟨hs.1, hsm⟩]
    have hfin : τ i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hτp
    refine ⟨hex, (τ i).toReal, ⟨?_, ?_⟩, firstRecord_of_exclusive lab o τ H hex⟩
    · have := ENNReal.toReal_mono hfin hτm; simpa using this
    · have := ENNReal.toReal_mono ENNReal.coe_ne_top hτp; simpa using this
  · exact firstRecord_of_none lab o τ H fun i hi ↦
      (not_le.2 (hnot i H le_rfl (hall i))) hi.1

end StateLearning

/-! ### Activity bounds by the moving-target comparison -/

section bounds

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J] {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- (CC9.15): through any time t at which the actual complete target of i has stayed at least θ ≥ 0
and its activity innovation within δ of its start, the activity is at least
e^{−νt}x(0)+θ(1−e^{−νt})−2δ. -/
theorem activity_lower_comparison (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (H : ℝ≥0) (i : Fin N)
    (z : Ω) {θ δ : ℝ} (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (t : HorizonTime (H : ℝ))
    (htg : ∀ s : HorizonTime (H : ℝ), s ≤ t → θ ≤ actualTarget S i z s)
    (hw : ∀ s, s ≤ t → |actualScalarDriver S H i z s -
      actualScalarDriver S H i z ⟨0, le_rfl, H.coe_nonneg⟩| ≤ δ) :
    Real.exp (-S.data.activity.ν * t) * mindActivity (S.start z).val i +
      θ * (1 - Real.exp (-S.data.activity.ν * t)) - 2 * δ ≤ actualScalarPath S H i z t := by
  have hlo : IntervalIntegrable (fun _ : ℝ ↦ θ) volume 0 H := intervalIntegrable_const
  have hhi : IntervalIntegrable (fun _ : ℝ ↦ 1 - S.data.activity.g) volume 0 H :=
    intervalIntegrable_const
  have hcmp := (actualScalar_path_comparison S H i z hlo hhi t (fun s hs ↦ ⟨htg s hs, by
    have hb := assembledTarget_bounds (S.globalData z).data ((S.globalData z).input s)
      ((S.globalData z).pulse s) ((S.globalData z).state s) i
    exact hb.2.le⟩)).1
  have hs0 : 0 ≤ mindActivity (S.start z).val i := (S.start z).property.1 i
  have hdev := scalarOUPath_deviation H.coe_nonneg (actualScalarRate S) (fun _ ↦ θ) hlo hs0 hδ
    (actualScalarDriver S H i z) t hw
  rw [scalarOUPath_zero H.coe_nonneg _ _ hlo (fun _ _ ↦ hθ) hs0 t] at hdev
  have hc : expConv (actualScalarRate S) (mindActivity (S.start z).val i) (fun _ ↦ θ) t =
      θ + (mindActivity (S.start z).val i - θ) * Real.exp (-S.data.activity.ν * t) :=
    expConv_const _ _ _ _ S.data.activity.ν_pos
  rw [hc] at hdev
  have h1 := (abs_le.mp hdev).1
  change scalarOUPath H.coe_nonneg (actualScalarRate S) (fun _ ↦ θ) hlo
    (mindActivity (S.start z).val i) (actualScalarDriver S H i z) t ≤ _ at hcmp
  nlinarith

/-- CA5: the sharp constant-upper-target envelope on the original
reflected run, retaining the entering activity and exponential decay.
The target and innovation conditions concern the actual native history. -/
theorem activity_upper_comparison_sharp (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (H : ℝ≥0) (i : Fin N)
    (z : Ω) {θ δ : ℝ} (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (t : HorizonTime (H : ℝ))
    (htg : ∀ s : HorizonTime (H : ℝ), s ≤ t → actualTarget S i z s ≤ θ)
    (hw : ∀ s, s ≤ t → |actualScalarDriver S H i z s -
      actualScalarDriver S H i z ⟨0, le_rfl, H.coe_nonneg⟩| ≤ δ) :
    actualScalarPath S H i z t ≤ θ +
      (mindActivity (S.start z).val i - θ) * Real.exp (-S.data.activity.ν * t) + 2 * δ := by
  have hlo : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 H := intervalIntegrable_const
  have hhi : IntervalIntegrable (fun _ : ℝ ↦ θ) volume 0 H := intervalIntegrable_const
  have hcmp := (actualScalar_path_comparison S H i z hlo hhi t (fun s hs ↦ ⟨by
    have hb := assembledTarget_bounds (S.globalData z).data ((S.globalData z).input s)
      ((S.globalData z).pulse s) ((S.globalData z).state s) i
    exact hb.1, htg s hs⟩)).2
  have hs0 : 0 ≤ mindActivity (S.start z).val i := (S.start z).property.1 i
  have hdev := scalarOUPath_deviation H.coe_nonneg (actualScalarRate S) (fun _ ↦ θ) hhi hs0 hδ
    (actualScalarDriver S H i z) t hw
  rw [scalarOUPath_zero H.coe_nonneg _ _ hhi (fun _ _ ↦ hθ) hs0 t] at hdev
  have hc : expConv (actualScalarRate S) (mindActivity (S.start z).val i) (fun _ ↦ θ) t =
      θ + (mindActivity (S.start z).val i - θ) * Real.exp (-S.data.activity.ν * t) :=
    expConv_const _ _ _ _ S.data.activity.ν_pos
  rw [hc] at hdev
  have h1 := (abs_le.mp hdev).2
  change _ ≤ scalarOUPath H.coe_nonneg (actualScalarRate S) (fun _ ↦ θ) hhi
    (mindActivity (S.start z).val i) (actualScalarDriver S H i z) t at hcmp
  linarith

/-- (CC9.12), (CC9.15): through any time t at which the actual complete target of i has stayed at
most θ ≥ 0 and its activity innovation within δ of its start, the activity is at most
max(x(0),θ)+2δ; with θ=1−g no condition on the target is needed. -/
theorem activity_upper_comparison (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (H : ℝ≥0) (i : Fin N)
    (z : Ω) {θ δ : ℝ} (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (t : HorizonTime (H : ℝ))
    (htg : ∀ s : HorizonTime (H : ℝ), s ≤ t → actualTarget S i z s ≤ θ)
    (hw : ∀ s, s ≤ t → |actualScalarDriver S H i z s -
      actualScalarDriver S H i z ⟨0, le_rfl, H.coe_nonneg⟩| ≤ δ) :
    actualScalarPath S H i z t ≤ max (mindActivity (S.start z).val i) θ + 2 * δ := by
  have hsharp := activity_upper_comparison_sharp S H i z hθ hδ t htg hw
  have he0 : 0 < Real.exp (-S.data.activity.ν * t) := Real.exp_pos _
  have he1 : Real.exp (-S.data.activity.ν * t) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := S.data.activity.ν_pos; have := t.property.1; nlinarith)
  have hconv : θ + (mindActivity (S.start z).val i - θ) * Real.exp (-S.data.activity.ν * t) ≤
      max (mindActivity (S.start z).val i) θ := by
    rcases le_total (mindActivity (S.start z).val i) θ with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  linarith

end bounds

/-! ### The signed write bound -/

/-- (CC9.5), (AB1.4): a path Z on [0,H] with Z(t)=Z(0)+∫_0^t(b−aZ)+𝒩(t), damping 0 ≤ a ≤ L, forcing
b ≥ γ ≥ 0, Z(0) ≥ 0, 𝒩(0)=0 and |𝒩| ≤ χ on [0,H], has Z(H) ≥ e^{−LH}Z(0)+γ(1−e^{−LH})/L−2χ: the
integrating factor of the adapted damping is at least e^{−L(H−s)}, and integration by parts costs at
most 2χ. -/
theorem signed_write_bound {H L γ χ : ℝ} (hH : 0 ≤ H) (hL : 0 < L) (Z Nz a b : ℝ → ℝ)
    (hZ : ContinuousOn Z (Icc 0 H)) (hNc : ContinuousOn Nz (Icc 0 H))
    (ha : IntervalIntegrable a volume 0 H) (hb : IntervalIntegrable b volume 0 H)
    (heq : ∀ t ∈ Icc 0 H, Z t = Z 0 + (∫ w in (0:ℝ)..t, (b w - a w * Z w)) + Nz t)
    (hN0 : Nz 0 = 0) (ha0 : ∀ t ∈ Icc 0 H, 0 ≤ a t) (haL : ∀ t ∈ Icc 0 H, a t ≤ L)
    (hbγ : ∀ t ∈ Icc 0 H, γ ≤ b t) (hγ : 0 ≤ γ) (hZ0 : 0 ≤ Z 0)
    (hχ : ∀ t ∈ Icc 0 H, |Nz t| ≤ χ) :
    Real.exp (-(L * H)) * Z 0 + γ * ((1 - Real.exp (-(L * H))) / L) - 2 * χ ≤ Z H := by
  set A : ℝ → ℝ := fun s ↦ ∫ w in (0:ℝ)..s, a w with hAdef
  have hsub : ∀ s ∈ Icc 0 H, uIcc 0 s ⊆ uIcc 0 H := fun s hs ↦ by
    rw [uIcc_of_le hs.1, uIcc_of_le hH]; exact Icc_subset_Icc le_rfl hs.2
  have hNa : IntervalIntegrable (fun w ↦ a w * Nz w) volume 0 H := by
    have := ha.mul_continuousOn (by rwa [uIcc_of_le hH])
    exact this
  -- Y = Z − 𝒩 solves the linear equation with forcing b − a𝒩
  set Y : ℝ → ℝ := fun t ↦ Z t - Nz t
  have hY : ContinuousOn Y (Icc 0 H) := hZ.sub hNc
  have hYeq : ∀ t ∈ Icc 0 H, Y t = Y 0 + ∫ w in (0:ℝ)..t, ((b w - a w * Nz w) - a w * Y w) := by
    intro t ht
    have h1 := heq t ht
    simp only [Y, hN0, sub_zero]
    have hcong : ∫ w in (0:ℝ)..t, ((b w - a w * Nz w) - a w * (Z w - Nz w)) =
        ∫ w in (0:ℝ)..t, (b w - a w * Z w) :=
      intervalIntegral.integral_congr fun w _ ↦ by ring
    rw [hcong]
    linarith
  have hlin := segment_linear hH Y a (fun w ↦ b w - a w * Nz w) hY ha (hb.sub hNa) hYeq
  -- the constant path gives ∫ e^{A}a = e^{A(H)}−1
  have hone := segment_linear hH (fun _ ↦ (1:ℝ)) a a continuousOn_const ha ha (fun t _ ↦ by
    simp only [mul_one, sub_self, intervalIntegral.integral_zero, add_zero])
  change (1:ℝ) = Real.exp (-A H) * (1 + ∫ s in (0:ℝ)..H, Real.exp (A s) * a s) at hone
  change Y H = Real.exp (-A H) * (Y 0 + ∫ s in (0:ℝ)..H, Real.exp (A s) * (b s - a s * Nz s))
    at hlin
  have hAcont : ContinuousOn A (Icc 0 H) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := H)
      (by rw [uIcc_of_le hH]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hH).mp ha)
    rwa [uIcc_of_le hH] at this
  have hEcont : ContinuousOn (fun s ↦ Real.exp (A s)) (uIcc 0 H) := by
    rw [uIcc_of_le hH]; exact Real.continuous_exp.comp_continuousOn hAcont
  -- bounds on A
  have hAs : ∀ s ∈ Icc 0 H, A H - A s ≤ L * (H - s) ∧ 0 ≤ A H - A s := by
    intro s hs
    have hsplit : A H - A s = ∫ w in s..H, a w := by
      simp only [A]
      rw [intervalIntegral.integral_interval_sub_left ha
        (ha.mono_set (hsub s hs))]
    have hint : IntervalIntegrable a volume s H := by
      apply ha.mono_set
      rw [uIcc_of_le hs.2, uIcc_of_le hH]; exact Icc_subset_Icc hs.1 le_rfl
    rw [hsplit]
    constructor
    · have := intervalIntegral.integral_mono_on hs.2 hint intervalIntegrable_const
        (fun w hw ↦ haL w ⟨hs.1.trans hw.1, hw.2⟩)
      simpa [mul_comm] using this
    · exact intervalIntegral.integral_nonneg hs.2 fun w hw ↦ ha0 w ⟨hs.1.trans hw.1, hw.2⟩
  have hA0 : A 0 = 0 := by simp [A]
  have hAH := hAs 0 ⟨le_rfl, hH⟩
  rw [hA0, sub_zero, sub_zero] at hAH
  -- the forcing term
  have hEb : IntervalIntegrable (fun s ↦ Real.exp (A s) * b s) volume 0 H :=
    hb.continuousOn_mul hEcont
  have hEaN : IntervalIntegrable (fun s ↦ Real.exp (A s) * (a s * Nz s)) volume 0 H :=
    hNa.continuousOn_mul hEcont
  have hEa : IntervalIntegrable (fun s ↦ Real.exp (A s) * a s) volume 0 H :=
    ha.continuousOn_mul hEcont
  have hforce : γ * ((1 - Real.exp (-(L * H))) / L) ≤
      Real.exp (-A H) * ∫ s in (0:ℝ)..H, Real.exp (A s) * b s := by
    have hdec := integral_exp_decay (γ := L) (t := H) hL.ne'
    simp only [neg_mul] at hdec
    rw [show -(L * H) = -(L * H) from rfl, ← hdec, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hH
    · exact (Continuous.intervalIntegrable (by fun_prop) _ _).const_mul _
    · exact hEb.const_mul _
    · intro s hs
      have h1 := (hAs s hs).1
      have hexp : Real.exp (-(L * (H - s))) ≤ Real.exp (-A H) * Real.exp (A s) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      calc γ * Real.exp (-(L * (H - s))) ≤ b s * (Real.exp (-A H) * Real.exp (A s)) :=
            mul_le_mul (hbγ s hs) hexp (Real.exp_pos _).le (le_trans hγ (hbγ s hs))
        _ = _ := by ring
  -- the noise term
  have hnoise : |Real.exp (-A H) * ∫ s in (0:ℝ)..H, Real.exp (A s) * (a s * Nz s)| ≤ χ := by
    have hχ0 : 0 ≤ χ := le_trans (abs_nonneg _) (hχ 0 ⟨le_rfl, hH⟩)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |∫ s in (0:ℝ)..H, Real.exp (A s) * (a s * Nz s)| ≤
        ∫ s in (0:ℝ)..H, χ * (Real.exp (A s) * a s) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hH).trans ?_
      apply intervalIntegral.integral_mono_on hH hEaN.abs (hEa.const_mul χ)
      intro s hs
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (ha0 s hs)]
      have hea : 0 ≤ Real.exp (A s) * a s := mul_nonneg (Real.exp_pos _).le (ha0 s hs)
      calc Real.exp (A s) * (a s * |Nz s|) = (Real.exp (A s) * a s) * |Nz s| := by ring
        _ ≤ (Real.exp (A s) * a s) * χ := mul_le_mul_of_nonneg_left (hχ s hs) hea
        _ = χ * (Real.exp (A s) * a s) := by ring
    rw [intervalIntegral.integral_const_mul] at h1
    have hEaval : ∫ s in (0:ℝ)..H, Real.exp (A s) * a s = Real.exp (A H) - 1 := by
      have := hone
      have he : Real.exp (-A H) * Real.exp (A H) = 1 := by rw [← Real.exp_add]; simp
      field_simp at this ⊢
      nlinarith [Real.exp_pos (A H), Real.exp_pos (-A H)]
    rw [hEaval] at h1
    calc Real.exp (-A H) * |∫ s in (0:ℝ)..H, Real.exp (A s) * (a s * Nz s)| ≤
        Real.exp (-A H) * (χ * (Real.exp (A H) - 1)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = χ * (1 - Real.exp (-A H)) := by
          rw [show Real.exp (-A H) * (χ * (Real.exp (A H) - 1)) =
            χ * (Real.exp (-A H) * Real.exp (A H) - Real.exp (-A H)) by ring, ← Real.exp_add]
          simp
      _ ≤ χ := by nlinarith [Real.exp_pos (-A H)]
  -- assemble
  have hZH : Z H = Y H + Nz H := by simp only [Y]; ring
  have hY0 : Y 0 = Z 0 := by simp only [Y, hN0, sub_zero]
  rw [hZH, hlin, hY0]
  have hsplitI : ∫ s in (0:ℝ)..H, Real.exp (A s) * (b s - a s * Nz s) =
      (∫ s in (0:ℝ)..H, Real.exp (A s) * b s) -
        ∫ s in (0:ℝ)..H, Real.exp (A s) * (a s * Nz s) := by
    rw [← intervalIntegral.integral_sub hEb hEaN]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hsplitI]
  have hz : Real.exp (-(L * H)) * Z 0 ≤ Real.exp (-A H) * Z 0 :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [hAH.1])) hZ0
  have hNH := abs_le.mp (hχ H ⟨hH, le_rfl⟩)
  have hn := abs_le.mp hnoise
  have hexp : Real.exp (-A H) * (Z 0 + ((∫ s in (0:ℝ)..H, Real.exp (A s) * b s) -
      ∫ s in (0:ℝ)..H, Real.exp (A s) * (a s * Nz s))) =
      Real.exp (-A H) * Z 0 + Real.exp (-A H) * (∫ s in (0:ℝ)..H, Real.exp (A s) * b s) -
        Real.exp (-A H) * ∫ s in (0:ℝ)..H, Real.exp (A s) * (a s * Nz s) := by ring
  rw [hexp]
  linarith



/-! ### The first-exit closure -/

/-- (CC9.12): a continuous violation φ on [0,H] that starts at most zero, and is at most −m<0 at
every time up to which it has stayed at most zero, stays at most zero on [0,H]: the first time it
reaches zero would have to be at most −m. -/
theorem first_exit_closure {H m : ℝ} (hH : 0 ≤ H) (hm : 0 < m) (φ : ℝ → ℝ)
    (hφ : ContinuousOn φ (Icc 0 H)) (h0 : φ 0 ≤ 0)
    (hcap : ∀ t ∈ Icc 0 H, (∀ s ∈ Icc 0 t, φ s ≤ 0) → φ t ≤ -m) :
    ∀ t ∈ Icc 0 H, φ t ≤ 0 := by
  have hφ0 : φ 0 ≤ -m := hcap 0 ⟨le_rfl, hH⟩ fun s hs ↦ by
    rw [le_antisymm hs.2 hs.1]; exact h0
  by_contra hc
  push Not at hc
  obtain ⟨t1, ht1, hpos⟩ := hc
  have hsub : Icc 0 t1 ⊆ Icc 0 H := Icc_subset_Icc le_rfl ht1.2
  have hcl : IsClosed (Icc 0 t1 ∩ φ ⁻¹' Ici 0) :=
    (hφ.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSc : IsCompact (Icc 0 t1 ∩ φ ⁻¹' Ici 0) :=
    isCompact_Icc.of_isClosed_subset hcl inter_subset_left
  have hne : (Icc 0 t1 ∩ φ ⁻¹' Ici 0).Nonempty := ⟨t1, ⟨ht1.1, le_rfl⟩, hpos.le⟩
  obtain ⟨T, hTS, hTmin⟩ := hSc.exists_isMinOn hne continuousOn_id
  have hT1 : T ≤ t1 := hTS.1.2
  have hTH : T ∈ Icc 0 H := ⟨hTS.1.1, hT1.trans ht1.2⟩
  have hφT : 0 ≤ φ T := hTS.2
  have hbefore : ∀ s ∈ Icc 0 T, φ s ≤ 0 := by
    intro s hs
    by_contra hs'
    push Not at hs'
    have hsS : s ∈ Icc 0 t1 ∩ φ ⁻¹' Ici 0 := ⟨⟨hs.1, hs.2.trans hT1⟩, hs'.le⟩
    have : T ≤ s := hTmin hsS
    have hsT : s = T := le_antisymm hs.2 this
    rw [hsT] at hs'
    -- φ T > 0 is impossible: the intermediate value at zero comes earlier
    have hT0 : 0 < T := by
      rcases eq_or_lt_of_le hTS.1.1 with h | h
      · rw [← h] at hs'; linarith
      · exact h
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hT0.le (hφ.mono (Icc_subset_Icc le_rfl hTH.2))
      (show (0 : ℝ) ∈ Icc (φ 0) (φ T) from ⟨by linarith, hs'.le⟩)
    have hrS : r ∈ Icc 0 t1 ∩ φ ⁻¹' Ici 0 := ⟨⟨hr.1, hr.2.trans hT1⟩, by
      change 0 ≤ φ r; rw [hr0]⟩
    have : T ≤ r := hTmin hrS
    have hrT : r = T := le_antisymm hr.2 this
    rw [hrT] at hr0
    linarith
  have := hcap T hTH hbefore
  linarith

/-! ### The trace error bound -/

/-- (AB1.10): two traces solving D4 along two activities on [0,T] differ in L¹ by at most the
entering error over λ plus the activities' L¹ error: ∫|Δr| ≤ |Δr(0)|/λ+∫|Δx|. The pointwise error is
at most the convolution of |Δx| from |Δr(0)|, whose own integral equation bounds its integral. -/
theorem trace_error_bound {lam T : ℝ} (hl : 0 < lam) (hT : 0 ≤ T) (x x' r r' : ℝ → ℝ)
    (hx : IntervalIntegrable x volume 0 T) (hx' : IntervalIntegrable x' volume 0 T)
    (hr : ContinuousOn r (Icc 0 T)) (hr' : ContinuousOn r' (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T, r t = r 0 + ∫ w in (0:ℝ)..t, lam * (x w - r w))
    (heq' : ∀ t ∈ Icc 0 T, r' t = r' 0 + ∫ w in (0:ℝ)..t, lam * (x' w - r' w)) :
    ∫ t in (0:ℝ)..T, |r t - r' t| ≤ |r 0 - r' 0| / lam + ∫ t in (0:ℝ)..T, |x t - x' t| := by
  set dx : ℝ → ℝ := fun w ↦ |x w - x' w|
  have hdx : IntervalIntegrable dx volume 0 T := (hx.sub hx').abs
  set g := expConv lam |r 0 - r' 0| dx
  obtain ⟨hac, hgeq⟩ := expConv_integral (ν := lam) (x₀ := |r 0 - r' 0|) hT hdx
  have hgc : ContinuousOn g (Icc 0 T) := by
    have := hac.continuousOn; rwa [uIcc_of_le hT] at this
  -- pointwise: |Δr(t)| ≤ g(t)
  have hpt : ∀ t ∈ Icc 0 T, |r t - r' t| ≤ g t := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have hsub' : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact hsub
    have h1 := trace_retention ht.1 x r (hx.mono_set hsub') (hr.mono hsub)
      (fun s hs ↦ heq s (hsub hs))
    have h2 := trace_retention ht.1 x' r' (hx'.mono_set hsub') (hr'.mono hsub)
      (fun s hs ↦ heq' s (hsub hs))
    have hk : Continuous fun w ↦ Real.exp (-lam * (t - w)) := by fun_prop
    have hi1 : IntervalIntegrable (fun w ↦ Real.exp (-lam * (t - w)) * x w) volume 0 t :=
      (hx.mono_set hsub').continuousOn_mul hk.continuousOn
    have hi2 : IntervalIntegrable (fun w ↦ Real.exp (-lam * (t - w)) * x' w) volume 0 t :=
      (hx'.mono_set hsub').continuousOn_mul hk.continuousOn
    have hdiff : r t - r' t = (r 0 - r' 0) * Real.exp (-lam * t) +
        lam * ∫ w in (0:ℝ)..t, Real.exp (-lam * (t - w)) * (x w - x' w) := by
      rw [h1, h2]
      have : ∫ w in (0:ℝ)..t, Real.exp (-lam * (t - w)) * (x w - x' w) =
          (∫ w in (0:ℝ)..t, Real.exp (-lam * (t - w)) * x w) -
            ∫ w in (0:ℝ)..t, Real.exp (-lam * (t - w)) * x' w := by
        rw [← intervalIntegral.integral_sub hi1 hi2]
        exact intervalIntegral.integral_congr fun w _ ↦ by ring
      rw [this]; ring
    rw [hdiff, show g t = Real.exp (-lam * t) * |r 0 - r' 0| +
      lam * ∫ w in (0:ℝ)..t, Real.exp (-lam * (t - w)) * dx w from expConv_eq _ _ _ _]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    · rw [abs_mul, abs_of_pos hl]
      apply mul_le_mul_of_nonneg_left _ hl.le
      refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
      apply le_of_eq
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      simp only [dx, abs_mul, abs_of_pos (Real.exp_pos _)]
  -- the convolution's integral equation bounds its integral
  have hgint : IntervalIntegrable g volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hT]
  have hT' := hgeq 0 T le_rfl hT le_rfl
  have hsplit : ∫ w in (0:ℝ)..T, lam * (dx w - g w) =
      lam * (∫ w in (0:ℝ)..T, dx w) - lam * ∫ w in (0:ℝ)..T, g w := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hdx hgint]; ring
  rw [hsplit] at hT'
  have hg0 : g 0 = |r 0 - r' 0| := expConv_zero _ _ _
  have hgT : 0 ≤ g T := by
    change 0 ≤ Real.exp (-lam * T) *
      (|r 0 - r' 0| + lam * ∫ w in (0:ℝ)..T, Real.exp (lam * w) * dx w)
    apply mul_nonneg (Real.exp_pos _).le
    apply add_nonneg (abs_nonneg _)
    apply mul_nonneg hl.le
    exact intervalIntegral.integral_nonneg hT fun w _ ↦
      mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hmono : ∫ t in (0:ℝ)..T, |r t - r' t| ≤ ∫ t in (0:ℝ)..T, g t := by
    apply intervalIntegral.integral_mono_on hT _ hgint hpt
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]; exact (hr.sub hr').abs
  have hT'' : g T - g 0 = lam * (∫ w in (0:ℝ)..T, dx w) - lam * ∫ w in (0:ℝ)..T, g w := hT'
  have : lam * ∫ t in (0:ℝ)..T, g t ≤ |r 0 - r' 0| + lam * ∫ t in (0:ℝ)..T, dx t := by
    rw [hg0] at hT''; linarith
  have hdiv : ∫ t in (0:ℝ)..T, g t ≤ |r 0 - r' 0| / lam + ∫ t in (0:ℝ)..T, dx t := by
    rw [div_add' _ _ _ hl.ne', le_div_iff₀ hl]; linarith
  exact hmono.trans hdiv

/-! ### The full-target convolution (10.10 (CC1.11), 10.11's sequence, 10.15's varying target) -/

/-- (CC1.11): a continuous path solving I's noise-free equation x(t)=x(t₀)+∫ν(𝒯̄−x) on [t₀,t₀+d]
with an interval-integrable complete target is the convolution
x(t₀+d)=e^{−νd}x(t₀)+ν∫_0^de^{−ν(d−z)}𝒯̄(t₀+z)dz. -/
theorem activity_convolution {ν t0 d : ℝ} (x Tg : ℝ → ℝ) (hd : 0 ≤ d)
    (hx : ContinuousOn x (Icc t0 (t0 + d))) (hT : IntervalIntegrable Tg volume t0 (t0 + d))
    (heq : ∀ t ∈ Icc t0 (t0 + d), x t = x t0 + ∫ w in t0..t, ν * (Tg w - x w)) :
    x (t0 + d) = Real.exp (-(ν * d)) * x t0 +
      ν * ∫ w in (0:ℝ)..d, Real.exp (-(ν * (d - w))) * Tg (t0 + w) := by
  have h := segment_linear_local hd x (fun _ ↦ ν) (fun w ↦ ν * Tg w) hx intervalIntegrable_const
    (hT.const_mul ν) (fun t ht ↦ by
      rw [heq t ht]; congr 1
      exact intervalIntegral.integral_congr fun w _ ↦ by ring)
  rw [h]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [mul_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  · rw [show -(d * ν) = -(ν * d) by ring]
  · refine intervalIntegral.integral_congr fun w _ ↦ ?_
    rw [show -(ν * (d - w)) = -(d * ν) + w * ν by ring, Real.exp_add]
    ring

/-- (CC1.11) on an interval [a,b]: for a continuation solving I's noise-free equation there, the
convolution from a equals the activity at every elapsed time, so the retention test (the
convolution at least α at every elapsed time) holds exactly when the activity is at least α
throughout [a,b], and the arrival test (at least α at some elapsed time) exactly when it reaches α
within [a,b]. -/
theorem convolution_reads {ν a b : ℝ} (hab : a ≤ b) (x Tg : ℝ → ℝ)
    (hx : ContinuousOn x (Icc a b)) (hT : IntervalIntegrable Tg volume a b)
    (heq : ∀ t ∈ Icc a b, x t = x a + ∫ w in a..t, ν * (Tg w - x w)) (α : ℝ) :
    (∀ d ∈ Icc 0 (b - a), Real.exp (-(ν * d)) * x a +
        ν * ∫ w in (0:ℝ)..d, Real.exp (-(ν * (d - w))) * Tg (a + w) = x (a + d)) ∧
    ((∀ d ∈ Icc 0 (b - a), α ≤ Real.exp (-(ν * d)) * x a +
        ν * ∫ w in (0:ℝ)..d, Real.exp (-(ν * (d - w))) * Tg (a + w)) ↔ ∀ t ∈ Icc a b, α ≤ x t) ∧
    ((∃ d ∈ Icc 0 (b - a), α ≤ Real.exp (-(ν * d)) * x a +
        ν * ∫ w in (0:ℝ)..d, Real.exp (-(ν * (d - w))) * Tg (a + w)) ↔ ∃ t ∈ Icc a b, α ≤ x t) := by
  have hconv : ∀ d ∈ Icc 0 (b - a), Real.exp (-(ν * d)) * x a +
      ν * ∫ w in (0:ℝ)..d, Real.exp (-(ν * (d - w))) * Tg (a + w) = x (a + d) := by
    intro d hd
    have hsub : Icc a (a + d) ⊆ Icc a b := Icc_subset_Icc le_rfl (by linarith [hd.2])
    exact (activity_convolution x Tg hd.1 (hx.mono hsub)
      (hT.mono_set (by rw [uIcc_of_le (by linarith [hd.1]), uIcc_of_le hab]; exact hsub))
      fun t ht ↦ heq t (hsub ht)).symm
  refine ⟨hconv, ⟨fun h t ht ↦ ?_, fun h d hd ↦ ?_⟩, ⟨fun ⟨d, hd, h⟩ ↦ ?_, fun ⟨t, ht, h⟩ ↦ ?_⟩⟩
  · have := h (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rwa [hconv (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩, add_sub_cancel] at this
  · rw [hconv d hd]; exact h _ ⟨by linarith [hd.1], by linarith [hd.2]⟩
  · rw [hconv d hd] at h; exact ⟨a + d, ⟨by linarith [hd.1], by linarith [hd.2]⟩, h⟩
  · refine ⟨t - a, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [hconv (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩, add_sub_cancel]; exact h

/-- (CC6.2)'s varying-target test: for a continuation solving I's noise-free equation on [0,H], the
maximum over [0,H] of the convolution e^{−νt}x⁰+ν∫_0^te^{−ν(t−s)}𝒯(s)ds is at least α exactly when
the activity arrives by H; and on [H₀,H₁] ⊆ [0,H] its infimum is at least α exactly when the
activity is retained there. -/
theorem varying_target_reads {ν H : ℝ} (hH : 0 ≤ H) (x Tg : ℝ → ℝ)
    (hx : ContinuousOn x (Icc 0 H)) (hT : IntervalIntegrable Tg volume 0 H)
    (heq : ∀ t ∈ Icc 0 H, x t = x 0 + ∫ w in (0:ℝ)..t, ν * (Tg w - x w)) (α : ℝ) :
    ((∃ t ∈ Icc 0 H, α ≤ x t) ↔ α ≤ sSup ((fun t ↦ Real.exp (-(ν * t)) * x 0 +
        ν * ∫ s in (0:ℝ)..t, Real.exp (-(ν * (t - s))) * Tg s) '' Icc 0 H)) ∧
    (∀ H0 H1 : ℝ, H0 ≤ H1 → Icc H0 H1 ⊆ Icc 0 H →
      ((∀ t ∈ Icc H0 H1, α ≤ x t) ↔ α ≤ sInf ((fun t ↦ Real.exp (-(ν * t)) * x 0 +
        ν * ∫ s in (0:ℝ)..t, Real.exp (-(ν * (t - s))) * Tg s) '' Icc H0 H1))) := by
  have hc := (convolution_reads hH x Tg hx hT heq α).1
  have heqon : ∀ t ∈ Icc 0 H, Real.exp (-(ν * t)) * x 0 +
      ν * ∫ s in (0:ℝ)..t, Real.exp (-(ν * (t - s))) * Tg s = x t := by
    intro t ht
    have := hc t (by simpa using ht)
    simpa using this
  have himg : ∀ A ⊆ Icc 0 H, (fun t ↦ Real.exp (-(ν * t)) * x 0 +
      ν * ∫ s in (0:ℝ)..t, Real.exp (-(ν * (t - s))) * Tg s) '' A = x '' A := fun A hA ↦
    Set.image_congr fun t ht ↦ heqon t (hA ht)
  refine ⟨?_, fun H0 H1 h01 hsub ↦ ?_⟩
  · rw [himg _ subset_rfl]
    have hK : IsCompact (x '' Icc 0 H) := isCompact_Icc.image_of_continuousOn hx
    have hne : (x '' Icc 0 H).Nonempty := ⟨x 0, 0, ⟨le_rfl, hH⟩, rfl⟩
    constructor
    · rintro ⟨t, ht, h⟩; exact h.trans (le_csSup hK.bddAbove ⟨t, ht, rfl⟩)
    · intro h
      obtain ⟨t, ht, he⟩ := hK.sSup_mem hne
      exact ⟨t, ht, he ▸ h⟩
  · rw [himg _ hsub]
    have hK : IsCompact (x '' Icc H0 H1) := isCompact_Icc.image_of_continuousOn (hx.mono hsub)
    have hne : (x '' Icc H0 H1).Nonempty := ⟨x H0, H0, ⟨le_rfl, h01⟩, rfl⟩
    constructor
    · intro h; exact le_csInf hne fun y ⟨t, ht, he⟩ ↦ he ▸ h t ht
    · intro h t ht; exact h.trans (csInf_le hK.bddBelow ⟨t, ht, rfl⟩)

/-! ### The box closure on the run, with nonnegative faces (10.17 (CC9.12)) -/

/-- The nonnegative faces of the state: activity and trace coordinates. -/
def nonnegFace {C T Λ : Type*} {n : ℕ} : CoordinateIndex C n T Λ → Bool :=
  Sum.elim (fun _ ↦ false) (Sum.elim (fun _ ↦ true) (Sum.elim (fun _ ↦ false) (fun _ ↦ true)))

/-- (CC9.12): on any global run of the mind, a proposed box with upper faces on every coordinate and
lower faces on the signed coordinates (relations and values) closes: if the run starts in it and,
at every time up to which it has stayed in it, every upper face and every signed lower face is
cleared by a margin m>0, the run stays in the box on [0,H], its activity and trace coordinates in
[0,hi] (reflection and the trace equation keep them nonnegative; no lower clearance and no negative
interior is used for them, so zero initial activity or trace is allowed). -/
theorem global_box_closure {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) {H m : ℝ} (hH : 0 ≤ H) (hm : 0 < m)
    (lo hi : CoordinateIndex (Fin N) n T Λ → ℝ)
    (h0 : ∀ c, (nonnegFace c = false → lo c ≤ G.state 0 c) ∧ G.state 0 c ≤ hi c)
    (hcap : ∀ t ∈ Icc 0 H, (∀ s ∈ Icc 0 t, ∀ c,
        (nonnegFace c = false → lo c ≤ G.state s c) ∧ G.state s c ≤ hi c) →
      ∀ c, (nonnegFace c = false → lo c + m ≤ G.state t c) ∧ G.state t c ≤ hi c - m) :
    ∀ t ∈ Icc 0 H, ∀ c,
      (if nonnegFace c then 0 ≤ G.state t c else lo c ≤ G.state t c) ∧ G.state t c ≤ hi c := by
  rcases isEmpty_or_nonempty (CoordinateIndex (Fin N) n T Λ) with hE | hE
  · intro t _ c; exact isEmptyElim c
  set g : CoordinateIndex (Fin N) n T Λ → ℝ → ℝ := fun c t ↦
    if nonnegFace c then G.state t c - hi c else max (lo c - G.state t c) (G.state t c - hi c)
  set φ : ℝ → ℝ := fun t ↦ Finset.univ.sup' Finset.univ_nonempty fun c ↦ g c t
  have hcoord : ∀ c, Continuous fun t ↦ G.state t c := fun c ↦
    (continuous_apply c).comp G.state.continuous
  have hbox : ∀ t, φ t ≤ 0 ↔ ∀ c,
      (nonnegFace c = false → lo c ≤ G.state t c) ∧ G.state t c ≤ hi c := by
    intro t
    simp only [φ, Finset.sup'_le_iff, Finset.mem_univ, true_implies]
    refine forall_congr' fun c ↦ ?_
    simp only [g]
    cases hc : nonnegFace c
    · simp only [Bool.false_eq_true, ite_false, max_le_iff, true_implies]
      exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
        fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    · simp only [ite_true, Bool.true_eq_false, false_implies, true_and]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hcapφ : ∀ t, φ t ≤ -m ↔ ∀ c,
      (nonnegFace c = false → lo c + m ≤ G.state t c) ∧ G.state t c ≤ hi c - m := by
    intro t
    simp only [φ, Finset.sup'_le_iff, Finset.mem_univ, true_implies]
    refine forall_congr' fun c ↦ ?_
    simp only [g]
    cases hc : nonnegFace c
    · simp only [Bool.false_eq_true, ite_false, max_le_iff, true_implies]
      exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
        fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    · simp only [ite_true, Bool.true_eq_false, false_implies, true_and]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hcont : ContinuousOn φ (Icc 0 H) := by
    refine ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun c _ ↦ ?_
    simp only [g]
    split_ifs
    · exact ((hcoord c).sub continuous_const).continuousOn
    · exact ((continuous_const.sub (hcoord c)).max ((hcoord c).sub continuous_const)).continuousOn
  have hres := first_exit_closure hH hm φ hcont ((hbox 0).2 h0) fun t ht hbefore ↦
    (hcapφ t).2 (hcap t ht fun s hs ↦ (hbox s).1 (hbefore s hs))
  intro t ht c
  have hin := (hbox t).1 (hres t ht) c
  have hnn := (physicalGlobal_coordinate_fields G).2 t ht.1
  refine ⟨?_, hin.2⟩
  cases hc : nonnegFace c
  · simp only [Bool.false_eq_true, ite_false]; exact hin.1 hc
  · simp only [ite_true]
    rcases c with ij | (i | (iba | il))
    · simp [nonnegFace] at hc
    · exact hnn.1 i
    · simp [nonnegFace] at hc
    · exact hnn.2 il.1 il.2

/-! ### The emitted strategy (10.19 (AB2.1)) -/

/-- Every act of a native schedule happens at a nonnegative time. -/
theorem native_event_nonneg {N : ℕ} {guard score : ℝ → Fin N → ℝ} {H pause : ℝ}
    (S : NativeSchedule guard score H pause) :
    ∀ k t i, (S.search k).event = some (t, i) → 0 ≤ t := by
  intro k
  induction k with
  | zero => intro t i he; exact S.initial_release ▸ ((S.search 0).attained t i he).1
  | succ k ih =>
    intro t i he
    cases hk : (S.search k).event with
    | none => rw [S.terminal k hk] at he; exact absurd he (by simp)
    | some p =>
      have hr := S.next_release k p.1 p.2 hk
      have h0 := ih p.1 p.2 hk
      have h1 := ((S.search (k + 1)).attained t i he).1
      rw [hr] at h1
      linarith [S.positive_pause]

section strategy

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J] {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- (AB2.1), the comparison arm, one draw of the run's good event: if an output o's lower score
O_o−E is at least the action threshold at t_* (o is then a strategy output), every non-strategy
output's upper score O_d+E stays below it from `phase` to t_*, and slot k releases in [phase,t_*],
then slot k acts on a strategy output at a time at most t_*: V emits a strategy by t_*. -/
theorem learningRun_strategy_act (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (hz : z ∈ C.good) (k : ℕ)
    (Os : Fin N → Prop) {phase ts : ℝ} (hphase : 0 ≤ phase) (hts : ts ≤ C.horizon) {o : Fin N}
    (hout : C.data.reads.outputs o = true)
    (winner : C.data.reads.actionBar ≤ C.score z o ts - C.error)
    (before : ∀ j, C.data.reads.outputs j = true → ¬ Os j → ∀ t ∈ Icc phase ts,
      C.score z j t + C.error < C.data.reads.actionBar)
    (hrelease : phase ≤ (C.schedule z).release k ∧ (C.schedule z).release k ≤ ts) :
    ∃ t j, ((C.schedule z).search k).event = some (t, j) ∧ t ≤ ts ∧ Os j := by
  let s := (C.schedule z).search k
  have dist : ∀ j t, t ∈ Icc 0 (C.horizon : ℝ) →
      |learningScoreActual C.data.toPhysicalNoiseData C.data.reads.output z j t -
        C.score z j t| ≤ C.error := fun j t ht ↦
    learning_score_distance C.control _ C.output_regular z hz j t ht
  have hts0 : 0 ≤ ts := hphase.trans (hrelease.1.trans hrelease.2)
  have hq : 0 ≤ C.data.reads.guards false
      ((C.data.toPhysicalNoiseData.globalData z).realPath ts) o := by
    rw [learningRun_action_guard, ite_eq_left hout]
    have := (abs_le.mp (dist o ts ⟨hts0, hts⟩)).1
    linarith [winner]
  obtain ⟨t, j, he, htt⟩ := native_qualified_by s ⟨hrelease.2, hts⟩ o hq
  have hat := s.attained t j he
  have ht0 : phase ≤ t := hrelease.1.trans hat.1
  have htH : t ∈ Icc 0 (C.horizon : ℝ) := ⟨hphase.trans ht0, htt.trans hts⟩
  have hgj := hat.2.2
  change 0 ≤ C.data.reads.guards false _ j at hgj
  rw [learningRun_action_guard] at hgj
  have hj : C.data.reads.outputs j = true := by
    by_contra hn
    rw [ite_eq_right (by simpa using hn)] at hgj
    norm_num at hgj
  rw [ite_eq_left hj] at hgj
  refine ⟨t, j, he, htt, ?_⟩
  by_contra hn
  have := before j hj hn t ⟨ht0, htt⟩
  have := (abs_le.mp (dist j t htH)).2
  linarith

/-- (AB2.1), the separate arm, one draw of the run's good event: if every strategy output's upper
score O_o+E stays below the action threshold on [0,H_test], no act at a time at most H_test is a
strategy act: V emits no strategy before the deadline. -/
theorem learningRun_no_strategy_act (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (hz : z ∈ C.good)
    (Os : Fin N → Prop) {Ht : ℝ} (hHt : Ht ≤ C.horizon)
    (below : ∀ o, C.data.reads.outputs o = true → Os o → ∀ t ∈ Icc 0 Ht,
      C.score z o t + C.error < C.data.reads.actionBar) :
    ∀ k t j, ((C.schedule z).search k).event = some (t, j) → t ≤ Ht → ¬ Os j := by
  intro k t j he htt hOj
  have hat := ((C.schedule z).search k).attained t j he
  have ht0 := native_event_nonneg (C.schedule z) k t j he
  have hgj := hat.2.2
  change 0 ≤ C.data.reads.guards false _ j at hgj
  rw [learningRun_action_guard] at hgj
  have hj : C.data.reads.outputs j = true := by
    by_contra hn
    rw [ite_eq_right (by simpa using hn)] at hgj
    norm_num at hgj
  rw [ite_eq_left hj] at hgj
  have hb := below j hj hOj t ⟨ht0, htt⟩
  have hd : |learningScoreActual C.data.toPhysicalNoiseData C.data.reads.output z j t -
      C.score z j t| ≤ C.error :=
    learning_score_distance C.control _ C.output_regular z hz j t ⟨ht0, htt.trans hHt⟩
  have := (abs_le.mp hd).2
  linarith

end strategy

end
end MindFormal
