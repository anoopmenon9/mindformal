/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Chapters.Ch07Concepts.A699Shared.FourPortComparisons
import MindFormal.Tools.A718AcquiredConcepts.LabelMeaning

/-! The source's native four-port probabilities, with their common preparation bill. -/

namespace MindFormal.A718AcquiredConcepts
noncomputable section
open Set MeasureTheory AstraCarried A699Shared FourPort
open scoped NNReal ENNReal BigOperators
attribute [local instance] labelSpace
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Each inequality is at one history, physical map, pool and aperture. -/
def ShortComparisons (d x : Fin 4 → Fin 3 → Fin 4 → Fin 4 → ℝ) (ε : ℝ) : Prop :=
  1 - 2 * ε ≤ d 1 0 0 1 ∧ (1 - 2 * ε) ^ 2 ≤ x 1 0 0 1 ∧
  d 3 0 0 1 ≤ 2 * ε ∧ x 3 0 0 1 ≤ 8 * ε ^ 2 ∧
  d 3 0 0 1 < d 1 0 0 1 ∧ x 3 0 0 1 < x 1 0 0 1 ∧
  1 - 2 * ε ≤ d 2 1 0 1 ∧ d 2 2 0 1 ≤ 2 * ε ∧
  d 2 2 0 1 < d 2 1 0 1 ∧
  (1 - 2 * ε) ^ 2 ≤ x 2 1 0 1 ∧ x 2 2 0 1 ≤ 8 * ε ^ 2 ∧
  x 2 2 0 1 < x 2 1 0 1 ∧
  d 3 1 1 2 ≤ 2 * ε ∧ 1 - 2 * ε ≤ d 3 2 1 2 ∧
  d 3 1 1 2 < d 3 2 1 2 ∧
  x 3 1 1 2 ≤ 8 * ε ^ 2 ∧ (1 - 2 * ε) ^ 2 ≤ x 3 2 1 2 ∧
  x 3 1 1 2 < x 3 2 1 2

/-- One full native battery names all four zero-bank learned histories,
their traces, past entrances, original-source prices, first records and
missing masses. Future labels are paired conditionally before averaging. -/
def FullNativeFourPort (P : Parameters) (t : ℝ) (ht : 0 ≤ t)
    (U : ℝ) (hU : 0 < U) (τ H : ℝ≥0) (α ε : ℝ) : Prop :=
  ∃ (m : ℚ) (hm : 0 < m), m ≤ 1 ∧ ∃ (e : ℝ) (he : 0 < e) (δ : ℝ), 0 < δ ∧
    ∀ (G : EquationGround Ω (Sources 10 1)) (hG : CompletedEquationGround G),
    let c : Fin 4 → ℝ≥0 := fun k ↦ ⟨(blockTime (programs t ht k).duration
      (programs t ht k).length + 1) / (m : ℝ), div_nonneg
      (by
        have htime := blockTime_nonneg (programs t ht k).duration
          (programs t ht k).durations_nonnegative (programs t ht k).length
        linarith)
      (by exact_mod_cast hm.le)⟩
    let D := fun j : Fin 4 ↦ probe U hU.le τ (j : ℝ)
    let E := fun (k : Fin 4) (K : ℝ≥0) (j : Fin 4) ↦
      ((D j).delayed (c k)).experiment (by omega) (P.withGain m hm) e he G hG (c k + K)
    let z := fun k ↦ blankState (blockBank (P.withGain 1 (by norm_num))
      (programs t ht k).level (programs t ht k).duration 0 (programs t ht k).length)
      ((programs t ht k).trace P m hm)
    let A := fun k ↦ entrance (E k (τ + H) 0) (c k) (z k) δ
    let B := fun k ↦ ⋂ j, (poolReadSpec (goodLabels k j) (badLabels k j) τ H).event
      (E k (τ + H) j) (c k) (τ + H) α
    let f := fun k K level j ↦ levelLabel (E k K j) (c k) K α level
    let d := fun k K level j l ↦ conditionalD G.μ (G.filtration (c k)) (A k)
      (f k K level j) (f k K level l)
    let x := fun k K level j l ↦ conditionalX G.μ (G.filtration (c k)) (A k)
      (f k K level j) (f k K level l)
    (∀ k,
      (∀ i, (programs t ht k).trace P m hm i ∈ Icc 0 1) ∧
      MeasurableSet[G.filtration (c k)] (A k) ∧
      PricedEntrance ((D 0).delayed (c k)) (by omega) (P.withGain m hm) he G hG
        (c k) (c k + (τ + H)) (z k) δ ∧ 0 < G.μ.real (A k) ∧
      (∀ F : Set Ω, MeasurableSet[G.filtration (c k)] F → F ≤ᵐ[G.μ] A k → 0 < G.μ.real F →
        1 - ε ≤ G.μ.real (F ∩ B k) / G.μ.real F) ∧
      (∀ᵐ ω ∂G.μ, ω ∈ A k → ∀ level j, ¬ (k = 2 ∧ level = 0) →
        IsLabelMass (conditionalLabels G.μ (G.filtration (c k)) (f k (τ + H) level j) ω) ∧
        1 - ε ≤ conditionalLabels G.μ (G.filtration (c k))
          (f k (τ + H) level j) ω (expectedLabel k level j)) ∧
      (∀ᵐ ω ∂G.μ, ∀ level j,
        conditionalLabels G.μ (G.filtration (c k)) (f k (τ + H) level j) ω none =
          1 - ∑ i : Fin 6, conditionalLabels G.μ (G.filtration (c k))
            (f k (τ + H) level j) ω (some i)) ∧
      ∃ (Q : Preparation (((D 0).delayed (c k)).setting
          (by omega) (P.withGain m hm) e he G hG (c k))) (radius : ℝ),
        0 < radius ∧ Q.clearance + ‖Q.path ⟨c k, (c k).coe_nonneg, le_rfl⟩ - z k‖ ≤ δ ∧
        0 < Q.price _ (fun _ ↦ e) radius ∧
        Q.price _ (fun _ ↦ e) radius ≤ G.μ.real (A k) ∧
        (1 - ε) * G.μ.real (A k) ≤ G.μ.real (A k ∩ B k) ∧
        Q.price _ (fun _ ↦ e) radius * (1 - ε) ≤ G.μ.real (A k ∩ B k) ∧
        0 < G.μ.real (A k ∩ B k)) ∧
    (∀ k, LevelScores G.μ ⟨G.filtration (c k), G.filtration.le (c k)⟩ (A k)
      (E k (τ + H)) (c k) (τ + H) α ε k) ∧
    (∀ k K level j l,
      d k K level j l = (∫ ω in A k, (1 - ∑ i : Option (Fin 6),
        conditionalLabels G.μ (G.filtration (c k)) (f k K level j) ω i *
        conditionalLabels G.μ (G.filtration (c k)) (f k K level l) ω i) ∂G.μ) /
          G.μ.real (A k) ∧
      x k K level j l = (∫ ω in A k, ((∑ i : Option (Fin 6),
        (conditionalLabels G.μ (G.filtration (c k)) (f k K level j) ω i -
        conditionalLabels G.μ (G.filtration (c k)) (f k K level l) ω i) ^ 2) / 2) ∂G.μ) /
          G.μ.real (A k)) ∧
    ShortComparisons (fun k level j l ↦ d k (τ + H) level j l)
      (fun k level j l ↦ x k (τ + H) level j l) ε ∧
    ∃ K : ℝ≥0, τ + H ≤ K ∧ ∃ r : ℝ, r ∈ Icc (1 / 2 : ℝ) 1 ∧
      (∀ j i, plainMass (P.withGain m hm) he G hG U hU.le τ K α j i =
        match i with | none => 1 - r | some _ => r / 2) ∧
      (∀ j l, let p := plainMass (P.withGain m hm) he G hG U hU.le τ K α j
        let q := plainMass (P.withGain m hm) he G hG U hU.le τ K α l
        labelD p q = 2 * r - 3 * r ^ 2 / 2 ∧
          labelD p q ∈ Icc (1 / 2 : ℝ) (2 / 3) ∧ labelX p q = 0) ∧
      (∀ᵐ ω ∂G.μ, ω ∈ A 0 → ∀ j,
        1 - ε ≤ conditionalLabels G.μ (G.filtration (c 0)) (f 0 K 2 j) ω
          (some (parentLabel j))) ∧
      1 - 2 * ε ≤ d 0 K 2 1 2 ∧ d 0 K 2 0 1 ≤ 2 * ε ∧
      2 * r - 3 * r ^ 2 / 2 < d 0 K 2 1 2 ∧
      d 0 K 2 0 1 < 2 * r - 3 * r ^ 2 / 2 ∧
      (1 - 2 * ε) ^ 2 ≤ x 0 K 2 1 2 ∧ 0 < x 0 K 2 1 2

theorem full_native_four_port (P : Parameters) (t : ℝ) (ht : 0 ≤ t)
    (U : ℝ) (hU : 0 < U) (τ H : ℝ≥0) {α ε : ℝ} (hα : 0 < α)
    (hε : 0 < ε) (hεsmall : ε < 1 / 10)
    (hb : JointPricedNativeBattery (Ω := Ω) P (programs t ht)
      (fun j : Fin 4 ↦ probe U hU.le τ (j : ℝ))
      (fun k j ↦ poolReadSpec (goodLabels k j) (badLabels k j) τ H) (τ + H) α ε) :
    FullNativeFourPort (Ω := Ω) P t ht U hU τ H α ε := by
  obtain ⟨m, hm, hm1, e, he, δ, hδ, hall⟩ := hb
  refine ⟨m, hm, hm1, e, he, δ, hδ, ?_⟩
  intro G hG c D E z A B f d x
  let := G.probability
  have hknown (k : Fin 4) : MeasurableSet[G.filtration (c k)] (A k) := entrance_known _ _ _ _
  have hpos (k : Fin 4) : 0 < G.μ.real (A k) := (hall G hG k).2.2.1
  have hconf (k : Fin 4) := conditional_level_confidence G.μ (E k (τ + H)) (c k)
    τ H α ε k ⟨G.filtration (c k), G.filtration.le (c k)⟩ (A k) (hknown k)
    (hall G hG k).2.2.2
  have hshort (k : Fin 4) : LevelScores G.μ
      ⟨G.filtration (c k), G.filtration.le (c k)⟩ (A k)
      (E k (τ + H)) (c k) (τ + H) α ε k :=
    conditional_level_scores G.μ ⟨G.filtration (c k), G.filtration.le (c k)⟩
      (G.filtration.le (c k) _ (hknown k)) (hpos k) _ _ _ _ hε.le k (hconf k)
  refine ⟨?_, hshort, ?_, ?_, ?_⟩
  · intro k
    obtain ⟨hr, hpaid, hp, hprob⟩ := hall G hG k
    have hmass := ae_all_iff.mpr fun level : Fin 3 ↦ ae_all_iff.mpr fun j : Fin 4 ↦
      conditionalLabels_isMass G.μ (G.filtration (c k)) (G.filtration.le (c k))
        (f k (τ + H) level j) (levelLabel_measurable _ _ _ _ _)
    refine ⟨hr, hknown k, hpaid, hp, hprob, hconf k, ?_, ?_⟩
    · filter_upwards [hmass] with ω hω level j
      exact missing_mass (hω level j)
    · obtain ⟨Q, hz, radius, hradius, hprice, hpriceA⟩ := hpaid
      have hjoint : (1 - ε) * G.μ.real (A k) ≤ G.μ.real (A k ∩ B k) :=
        (le_div_iff₀ (hpos k)).mp (hprob (A k) (hknown k)
          (Filter.Eventually.of_forall (fun _ ↦ id)) (hpos k))
      refine ⟨Q, radius, hradius, hz, hprice, hpriceA, hjoint, ?_, ?_⟩
      · have hpaidread := mul_le_mul_of_nonneg_right hpriceA (by linarith : 0 ≤ 1 - ε)
        exact hpaidread.trans ((le_of_eq (mul_comm _ _)).trans hjoint)
      · exact (mul_pos (by linarith : 0 < 1 - ε) (hpos k)).trans_le hjoint
  · intro k K level j l
    exact paired_native_formulas G.μ ⟨G.filtration (c k), G.filtration.le (c k)⟩
      (A k) (f k K level j) (f k K level l)
  · have hε2 : ε ≤ 1 / 2 := by linarith
    have hfine := (hshort 1 0 0 1 hε2 (by decide)).1 (by decide)
    have hcoarse := (hshort 3 0 0 1 hε2 (by decide)).2 (by decide)
    have hlevelFine := (hshort 2 1 0 1 hε2 (by decide)).1 (by decide)
    have hlevelParent := (hshort 2 2 0 1 hε2 (by decide)).2 (by decide)
    have hmissing := (hshort 3 1 1 2 hε2 (by decide)).2 (by decide)
    have hacross := (hshort 3 2 1 2 hε2 (by decide)).1 (by decide)
    have hgap : 2 * ε < 1 - 2 * ε := by linarith
    have hxgap : 8 * ε ^ 2 < (1 - 2 * ε) ^ 2 := by
      have hs : ε ^ 2 < (1 / 10 : ℝ) ^ 2 := by nlinarith
      nlinarith
    exact ⟨hfine.1, hfine.2, hcoarse.1, hcoarse.2,
      hcoarse.1.trans_lt (hgap.trans_le hfine.1),
      hcoarse.2.trans_lt (hxgap.trans_le hfine.2),
      hlevelFine.1, hlevelParent.1, hlevelParent.1.trans_lt (hgap.trans_le hlevelFine.1),
      hlevelFine.2, hlevelParent.2, hlevelParent.2.trans_lt (hxgap.trans_le hlevelFine.2),
      hmissing.1, hacross.1, hmissing.1.trans_lt (hgap.trans_le hacross.1),
      hmissing.2, hacross.2, hmissing.2.trans_lt (hxgap.trans_le hacross.2)⟩
  · obtain ⟨K, hK, harrival⟩ := plain_long_deadline (P.withGain m hm) he G hG U hU.le τ α (τ + H)
    obtain ⟨r, hr, hbase⟩ := plain_label_mass (P.withGain m hm) he hα G hG U hU.le τ K
    have hrlo : 1 / 2 ≤ r := by
      have hh := harrival 0
      have hr0 := (hbase 0).1
      simp only [ENNReal.coe_natCast] at hr0 hh
      rwa [hr0] at hh
    have hlong := native_long_parent_confidence D (P.withGain m hm) he G hG
      (c 0) τ H K hK α ε (A 0) (hknown 0) (hall G hG 0).2.2.2
    have hl (j l : Fin 4) :
        (some (parentLabel j) ≠ some (parentLabel l) →
          1 - 2 * ε ≤ d 0 K 2 j l ∧ (1 - 2 * ε) ^ 2 ≤ x 0 K 2 j l) ∧
        (some (parentLabel j) = some (parentLabel l) →
          d 0 K 2 j l ≤ 2 * ε ∧ x 0 K 2 j l ≤ 8 * ε ^ 2) := by
      apply conditional_scores_bounds G.μ ⟨G.filtration (c 0), G.filtration.le (c 0)⟩
        (G.filtration.le (c 0) _ (hknown 0)) (hpos 0) (f 0 K 2 j) (f 0 K 2 l)
        (levelLabel_measurable _ _ _ _ _) (levelLabel_measurable _ _ _ _ _)
        hε.le (by linarith) (some (parentLabel j)) (some (parentLabel l))
      filter_upwards [hlong] with ω hω hωA
      exact ⟨hω hωA j, hω hωA l⟩
    have ha := (hl 1 2).1 (by decide)
    have hw := (hl 0 1).2 (by decide)
    have hbnd := binary_missing_bounds hrlo hr.2
    refine ⟨K, hK, r, ⟨hrlo, hr.2⟩, fun j ↦ (hbase j).2, ?_, hlong,
      ha.1, hw.1, ?_, ?_, ha.2, ?_⟩
    · intro j l p q
      obtain ⟨hd, hx⟩ := binary_missing_scores (hbase j).2 (hbase l).2
      exact ⟨hd, hd.symm ▸ hbnd, hx⟩
    · linarith [ha.1, hbnd.2]
    · linarith [hw.1, hbnd.1]
    · exact (sq_pos_of_pos (by linarith : 0 < 1 - 2 * ε)).trans_le ha.2

end
end MindFormal.A718AcquiredConcepts
