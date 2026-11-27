import MindFormal.Run.GivenHistoryRecords.Awareness
import MindFormal.Run.GivenHistoryRecords.Laws
import MindFormal.Chapters.Ch07Concepts.ConceptRuns
import MindFormal.Chapters.Ch07Concepts.ConceptAlgebra
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.GivenHistoryRecords
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal ENNReal BigOperators
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]

/-- 10.10.4, L576/L585. P: the supplied complete history on its original
countable-source ground, with full moving state, input and both native clocks.
H: a finite concept list with declared priority, level and deadline; joint
holding on any closed interval. C: all arrival, nonexclusive minimum,
exclusive existence/uniqueness, initial awareness/priority and joint-infimum
identities; exact chance partition; measurable arrival times, arrival events,
exclusive events and joint holding. No event or scalar driver is assumed.
The read is awareness of actual activity, not an extra native output clock.
No step or additional freeze. -/
@[clause "10.10" 4]
theorem result_10_10_4_L576 (E : Candidate (Ω := Ω) (A := A) (J := J) (N := N)
      (n := n) (V := V) (Λ := Λ)) (a : A) {ι : Type*} [Fintype ι]
    [LinearOrder ι] (c : ι → Fin (N a)) (α : ℝ) (H : ℝ≥0) :
    (let S := E.history.observed
    let τ := fun z k ↦ arrival S a (c k) α z
    (∀ z,
      (∀ k, τ z k ≤ (H : ℝ≥0∞) ↔
        ∃ t ∈ Icc 0 (H : ℝ), α ≤ mindActivity (GivenCompleteHistory.state S a z t) (c k)) ∧
      (∀ k, (τ z k = ⨅ ℓ, τ z ℓ ∧ τ z k ≤ (H : ℝ≥0∞)) ↔
        (τ z k ≤ (H : ℝ≥0∞) ∧ ∀ ℓ, τ z k ≤ τ z ℓ)) ∧
      ((∃ k, exclusiveFirst (τ z) (H : ℝ≥0∞) k) ↔
        ∃ k, ∃ t ∈ Icc 0 (H : ℝ), α ≤ mindActivity (GivenCompleteHistory.state S a z t) (c k)) ∧
      (∀ k k', exclusiveFirst (τ z) (H : ℝ≥0∞) k → exclusiveFirst (τ z) (H : ℝ≥0∞) k' → k = k') ∧
      (∀ k, τ z k = 0 ↔ α ≤ mindActivity (GivenCompleteHistory.state S a z 0) (c k)) ∧
      ((∃ ℓ, α ≤ mindActivity (GivenCompleteHistory.state S a z 0) (c ℓ)) → ∀ k,
        (exclusiveFirst (τ z) (H : ℝ≥0∞) k ↔ α ≤ mindActivity (GivenCompleteHistory.state S a z 0) (c k) ∧
          ∀ ℓ, ℓ < k → mindActivity (GivenCompleteHistory.state S a z 0) (c ℓ) < α) ∧
        ((τ z k ≤ (H : ℝ≥0∞) ∧ ∀ ℓ, τ z k ≤ τ z ℓ) ↔
          α ≤ mindActivity (GivenCompleteHistory.state S a z 0) (c k))) ∧
      (∀ (i ℓ : Fin (N a)) (H0 H1 : ℝ), H0 ≤ H1 →
        ((α ≤ ⨅ t : Icc H0 H1, mindActivity (GivenCompleteHistory.state S a z t) i ∧
            α ≤ ⨅ t : Icc H0 H1, mindActivity (GivenCompleteHistory.state S a z t) ℓ) ↔
          ∀ t ∈ Icc H0 H1, α ≤ mindActivity (GivenCompleteHistory.state S a z t) i ∧
            α ≤ mindActivity (GivenCompleteHistory.state S a z t) ℓ))) ∧
    ∑ k, E.measure.real {z | exclusiveFirst (τ z) (H : ℝ≥0∞) k} =
      E.measure.real {z | ∃ k, τ z k ≤ (H : ℝ≥0∞)}) ∧
    (∀ i, Measurable (arrival E.history.observed a i α)) ∧
    (∀ i, MeasurableSet {ω | arrival E.history.observed a i α ω ≤ H}) ∧
    (∀ k, MeasurableSet {ω | exclusiveFirst
      (fun k ↦ arrival E.history.observed a (c k) α ω) (H : ℝ≥0∞) k}) ∧
    (∀ i ℓ H0 H1, MeasurableSet {ω | ∀ t ∈ Icc H0 H1,
      α ≤ mindActivity (GivenCompleteHistory.state E.history.observed a ω t) i ∧
      α ≤ mindActivity (GivenCompleteHistory.state E.history.observed a ω t) ℓ}) := by
  refine ⟨?_,fun i ↦ measurable_arrival _ a i α,
    fun i ↦ measurableSet_le (measurable_arrival _ a i α) measurable_const,
    fun k ↦ measurableSet_exclusiveFirst _ (fun k ↦ measurable_arrival _ a (c k) α) _ k,?_⟩
  · intro S τ
    have hz : ∀ z k, τ z k = 0 ↔ α ≤ mindActivity (GivenCompleteHistory.state S a z 0) (c k) := by
      intro z k
      have h := arrival_le_iff S a (c k) α z 0
      simp only [ENNReal.coe_zero, nonpos_iff_eq_zero, NNReal.coe_zero, Icc_self,
        mem_singleton_iff, exists_eq_left] at h
      exact h
    have hcont : ∀ z (i : Fin (N a)), Continuous fun t ↦ mindActivity (GivenCompleteHistory.state S a z t) i :=
      fun z i ↦ (continuous_apply _).comp ((S.continuous a z).comp continuous_real_toNNReal)
    refine ⟨fun z ↦ ⟨fun k ↦ arrival_le_iff S a (c k) α z H, fun k ↦ ?_, ?_,
      fun k k' hk hk' ↦ exclusiveFirst_unique (τ z) _ hk hk', hz z, fun h0 k ↦ ?_,
      fun i ℓ H0 H1 h01 ↦ ?_⟩, ?_⟩
    · constructor
      · rintro ⟨he, hH⟩; exact ⟨hH, fun ℓ ↦ he ▸ iInf_le _ ℓ⟩
      · rintro ⟨hH, hle⟩; exact ⟨le_antisymm (le_iInf hle) (iInf_le _ k), hH⟩
    · rw [exists_exclusiveFirst_iff]
      exact exists_congr fun k ↦ arrival_le_iff S a (c k) α z H
    · obtain ⟨ℓ0, hℓ0⟩ := h0
      have hlab := initially_aware_labels (τ z) (H : ℝ≥0∞) ⟨ℓ0, (hz z ℓ0).2 hℓ0⟩ k
      refine ⟨hlab.1.trans ⟨fun ⟨h1, h2⟩ ↦ ⟨(hz z k).1 h1, fun ℓ hℓ ↦ ?_⟩,
        fun ⟨h1, h2⟩ ↦ ⟨(hz z k).2 h1, fun ℓ hℓ h ↦ ?_⟩⟩, hlab.2.trans (hz z k)⟩
      · by_contra hc; push Not at hc; exact h2 ℓ hℓ ((hz z ℓ).2 hc)
      · exact absurd ((hz z ℓ).1 h) (not_le.2 (h2 ℓ hℓ))
    · exact (and_congr (holding_iff_inf h01 (hcont z i).continuousOn α)
        (holding_iff_inf h01 (hcont z ℓ).continuousOn α)).trans
        ⟨fun h t ht ↦ ⟨h.1 t ht, h.2 t ht⟩, fun h ↦ ⟨fun t ht ↦ (h t ht).1, fun t ht ↦ (h t ht).2⟩⟩
    · have : IsProbabilityMeasure E.measure := E.probability
      exact exclusive_partition E.measure (fun k z ↦ τ z k) (fun k ↦ measurable_arrival S a (c k) α) H
  · intro i ℓ H0 H1
    have h := (measurableSet_holding E.history.observed a i α H0 H1).inter
      (measurableSet_holding E.history.observed a ℓ α H0 H1)
    convert h using 1
    ext ω
    simp only [mem_ofPred_eq,mem_inter_iff]
    exact ⟨fun h ↦ ⟨fun t ht ↦ (h t ht).1,fun t ht ↦ (h t ht).2⟩,
      fun h t ht ↦ ⟨h.1 t ht,h.2 t ht⟩⟩


/-- 10.14.9, L576/L585. P: arbitrary complete probe histories on their
original (possibly different) joint grounds, with all writers and clocks.
H: the minimum-priority parent starts aware almost surely in each view.
C: its actual exclusive first-awareness record is (parent,0), every view's
law is that Dirac law, paired disagreement is zero at every nonnegative
latency tolerance, label disagreement/excess is zero, and physically
identified views have zero algebraic excess. The concept priority needs only
a linear order; no finite source or concept assumption. No step. -/
@[clause "10.14" 9]
theorem result_10_14_9_L576 {View : Type*}
    (Ev : View → Candidate (Ω := Ω) (A := A) (J := J) (N := N)
      (n := n) (V := V) (Λ := Λ)) (a : A) {ι L : Type*}
    [LinearOrder ι] [MeasurableSpace L] [MeasurableSingletonClass L] (c : ι → Fin (N a))
    (lab : ι → L) (o : L) (α : ℝ) (H : ℝ≥0) (P : ι) (hP : ∀ ℓ, P ≤ ℓ)
    (aware : ∀ v, ∀ᵐ z ∂(Ev v).measure,
      α ≤ mindActivity (GivenCompleteHistory.state (Ev v).history.observed a z 0) (c P)) :
    let record := fun v z ↦ firstRecord lab o
      (fun k ↦ arrival (Ev v).history.observed a (c k) α z) (H : ℝ≥0∞)
    (∀ v, ∀ᵐ z ∂(Ev v).measure,
      exclusiveFirst (fun k ↦ arrival (Ev v).history.observed a (c k) α z)
        (H : ℝ≥0∞) P ∧
      arrival (Ev v).history.observed a (c P) α z = 0 ∧
      record v z = (lab P, 0)) ∧
    (∀ v, (Ev v).measure.map (record v) = Measure.dirac (lab P, 0)) ∧
    (∀ v v' {Δ : ℝ}, 0 ≤ Δ →
      (((Ev v).measure.map (record v)).prod
        ((Ev v').measure.map (record v'))).real
          {p : (L × ℝ) × (L × ℝ) | recordsDiffer o Δ p.1 p.2} = 0) ∧
    (∀ {L' : Type} [Fintype L'] [DecidableEq L'] (Q : L'),
      labelDisagreement (Pi.single Q (1 : ℝ)) (Pi.single Q 1) = 0 ∧
      labelDisagreement (Pi.single Q (1 : ℝ)) (Pi.single Q 1) -
        (labelDisagreement (Pi.single Q (1 : ℝ)) (Pi.single Q 1) +
          labelDisagreement (Pi.single Q (1 : ℝ)) (Pi.single Q 1)) / 2 = 0) ∧
    (∀ {Z U L' : Type} [Fintype L'] (φ : Z → U) (p : U → L' → ℝ) (z z' : Z), φ z = φ z' →
      labelDisagreement (p (φ z)) (p (φ z')) -
        (labelDisagreement (p (φ z)) (p (φ z)) + labelDisagreement (p (φ z')) (p (φ z'))) / 2 =
          0) := by
  intro record
  have hparent : ∀ v, ∀ᵐ z ∂(Ev v).measure,
      exclusiveFirst (fun k ↦ arrival (Ev v).history.observed a (c k) α z)
        (H : ℝ≥0∞) P ∧
      arrival (Ev v).history.observed a (c P) α z = 0 ∧
      record v z = (lab P, 0) := by
    intro v
    filter_upwards [aware v] with z hz
    set S := (Ev v).history.observed
    set τ := fun k ↦ arrival S a (c k) α z
    have h0 : τ P = 0 := by
      have h := arrival_le_iff S a (c P) α z 0
      simp only [ENNReal.coe_zero, nonpos_iff_eq_zero, NNReal.coe_zero, Icc_self,
        mem_singleton_iff, exists_eq_left] at h
      exact h.2 hz
    have hex : exclusiveFirst τ (H : ℝ≥0∞) P := by
      refine ⟨by rw [h0]; exact zero_le, fun ℓ hℓ ↦ ?_⟩
      have hPℓ : P < ℓ := lt_of_le_of_ne (hP ℓ) (Ne.symm hℓ)
      rcases eq_or_lt_of_le (zero_le : 0 ≤ τ ℓ) with h | h
      · exact Or.inr ⟨by rw [h0, ← h], hPℓ⟩
      · exact Or.inl (by rw [h0]; exact h)
    refine ⟨hex, h0, ?_⟩
    change firstRecord lab o τ H = (lab P, 0)
    rw [firstRecord_of_exclusive lab o τ H hex, h0, ENNReal.toReal_zero]
  have hlaw : ∀ v, (Ev v).measure.map (record v) =
      Measure.dirac (lab P, 0) := by
    intro v
    have : IsProbabilityMeasure (Ev v).measure := (Ev v).probability
    rw [Measure.map_congr ((hparent v).mono fun z hz ↦ hz.2.2), Measure.map_const, measure_univ,
      one_smul]
  refine ⟨hparent, hlaw, fun v v' Δ hΔ ↦ ?_, fun Q ↦ ⟨?_, by ring⟩,
    fun φ p z z' h ↦ by rw [h]; ring⟩
  · rw [hlaw v, hlaw v']; exact dirac_records_agree o hΔ _
  · simp only [labelDisagreement]
    rw [Finset.sum_eq_single Q (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp
end
end MindFormal.GivenHistoryRecords
