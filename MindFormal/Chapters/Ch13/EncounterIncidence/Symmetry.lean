import MindFormal.Chapters.Ch13.EncounterIncidence.Statistics
set_option linter.style.header false

namespace MindFormal.EncounterIncidence
noncomputable section
open Set MeasureTheory Prospect DescriptionWeights DescriptionWeightsAlgebra

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} {p : ℝ}

/-- Two given native episode families at p and 1-p. The calibration clause
uses one controlled baseline and one positive read unit in the actual outputs.
The deficit clause uses the derived DW2.4 coefficients of a complete field. -/
structure SymmetryLaw
    (X : Episodes (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J) p)
    (Y : Episodes (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J) (1 - p)) : Prop where
  complement_denominator :
    0 < (1 - p) * Y.eventPresence + (1 - (1 - p)) * Y.noneventPresence
  complementary : Y.coefficient = 1 - X.coefficient
  sum_one : X.coefficient + Y.coefficient = 1
  not_both_below : ¬(X.coefficient < p ∧ Y.coefficient < 1 - p)
  common_read : ∀ (R : CalibratedEpisodes X) (Q : CalibratedEpisodes Y),
    R.unit = Q.unit → R.baseline = Q.baseline →
    (nativeOutput X.experiment R.sample R.readTime R.output - R.baseline) / R.unit +
      (nativeOutput Y.experiment Q.sample Q.readTime Q.output - R.baseline) / R.unit = 1
  description_deficit : ∀ {C : Type*} [Fintype C] {σ χ g P K d : ℝ}
    {S : Set ℝ} {i : C} (F : AffineFamily (σ := σ) χ g P K d S i),
    0 < χ → P + K ≠ 0 → p ∈ S → 1 - p ∈ S →
    0 ≤ intercept χ g P K d + slope P K * p →
    0 ≤ intercept χ g P K d + slope P K * (1 - p) →
    2 * intercept χ g P K d + slope P K < 1 →
    (F.field p).weight χ g i + (F.field (1 - p)).weight χ g i < 1 ∧
    ¬(X.coefficient = (F.field p).weight χ g i ∧
      Y.coefficient = (F.field (1 - p)).weight χ g i)

theorem episode_symmetry
    (X : Episodes (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J) p)
    (Y : Episodes (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J) (1 - p))
    (hp : 0 < p) (hp1 : p < 1)
    (hd : 0 < p * X.eventPresence + (1 - p) * X.noneventPresence)
    (hevent : Y.eventPresence = X.noneventPresence)
    (hnonevent : Y.noneventPresence = X.eventPresence) : SymmetryLaw X Y := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hq1 : 1 - p < 1 := by linarith
  have hdY : 0 < (1 - p) * Y.eventPresence + (1 - (1 - p)) * Y.noneventPresence := by
    rw [hevent, hnonevent]
    nlinarith
  have hx := X.coefficient_eq hp hp1 hd
  have hy := Y.coefficient_eq hq hq1 hdY
  have hc : Y.coefficient = 1 - X.coefficient := by
    rw [hx, hy, hevent, hnonevent]
    exact (complement_ratio hd).2.1
  have hs : X.coefficient + Y.coefficient = 1 := by linarith
  refine ⟨hdY, hc, hs, ?_, ?_, ?_⟩
  · intro h
    linarith [h.1, h.2]
  · intro R Q hunit hbaseline
    have hr := R.read_eq hp hp1 hd
    have hqr := Q.read_eq hq hq1 hdY
    unfold CalibratedEpisodes.read at hr hqr
    rw [← hunit, ← hbaseline] at hqr
    rw [hr, hqr]
    exact hs
  · intro C _ σ χ g P K d S i F hχ hPK hpS hqS ha hb hdef
    have hf := family_read F hχ hPK p hpS
    have hfc := family_read F hχ hPK (1 - p) hqS
    have hsum : (F.field p).weight χ g i + (F.field (1 - p)).weight χ g i =
        2 * intercept χ g P K d + slope P K := by
      rw [hf, hfc, max_eq_left ha, max_eq_left hb]
      ring
    refine ⟨by rwa [hsum], ?_⟩
    intro h
    rw [← h.1, ← h.2, hs] at hsum
    linarith

end
end MindFormal.EncounterIncidence
