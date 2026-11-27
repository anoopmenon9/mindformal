import MindFormal.Chapters.Ch20.OmissionTests.L84.QueryBands

set_option linter.style.header false

/-! The common prompt's finite ramp and strict response-target margins.
The losing target is excluded throughout the ramp; the winning target
has its strict margin after ten primitive activity time constants. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

theorem query_exp_ramp {z : ℝ} (hz : 10 ≤ z) : Real.exp (-z) ≤ 1 / 10000 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 10
  norm_num [Finset.sum_range_succ] at he
  have hez := Real.exp_le_exp.mpr hz
  rw [Real.exp_neg,←one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

theorem query_ramped_cue (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift) (arm : Bool)
    {H b : ℝ} (hb : b ≤ 1 / 10 ^ 60)
    (hstart : ∀ i, G.x 4 i ≤ 1 / 10 ^ 10)
    (hinput : ∀ u ∈ Icc (4 : ℝ) H, G.input u = omissionQuery)
    (hloads : ∀ u ∈ Icc (4 : ℝ) H,
      QueryLoadBounds (assembledInputs (exposureInstance hν hlam noise).drift
        omissionQuery (G.pulse u) (G.state u)) (queryRoute arm) (G.x u 2) (G.x u 3))
    (hnoise : ∀ u ∈ Icc (4 : ℝ) H, ∀ k : Fin 6,
      |G.driver u.toNNReal (.inr (.inl k))| ≤ b) :
    ∀ t ∈ Icc (4+10 / (ν : ℝ)) H,
      (if arm then 119 / 1000 else 37 / 500) ≤ G.x t (if arm then 3 else 2) := by
  have hνR : 0 < (ν : ℝ) := by exact_mod_cast hν
  have hνeq : G.data.activity.ν = (ν : ℝ) := by
    rw [hdata]
    simp [exposureInstance,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]
  intro t ht
  have ht4 : 4 ≤ t := by linarith [ht.1,div_pos (by norm_num : (0 : ℝ) < 10) hνR]
  have hlate : 10 ≤ (ν : ℝ)*(t-4) := by
    have hh := (div_le_iff₀ hνR).mp (show 10 / (ν : ℝ) ≤ t-4 by linarith [ht.1])
    nlinarith
  have he := query_exp_ramp hlate
  have hf := query_cue_floor hν hlam noise G hdata arm hb hstart hinput hloads hnoise
    t ⟨ht4,ht.2⟩
  rw [hνeq] at hf
  cases arm <;> norm_num [referenceActivity] at hf ⊢ <;>
    nlinarith [Real.exp_pos (-((ν : ℝ)*(t-4)))]

theorem query_target_corridor (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift) (arm : Bool)
    {H b : ℝ} (hb : b ≤ 1 / 10 ^ 60)
    (hstart : ∀ i, G.x 4 i ≤ 1 / 10 ^ 10)
    (hinput : ∀ u ∈ Icc (4 : ℝ) H, G.input u = omissionQuery)
    (hloads : ∀ u ∈ Icc (4 : ℝ) H,
      QueryLoadBounds (assembledInputs (exposureInstance hν hlam noise).drift
        omissionQuery (G.pulse u) (G.state u)) (queryRoute arm) (G.x u 2) (G.x u 3))
    (hnoise : ∀ u ∈ Icc (4 : ℝ) H, ∀ k : Fin 6,
      |G.driver u.toNNReal (.inr (.inl k))| ≤ b) :
    (∀ t ∈ Icc (4 : ℝ) H,
      G.target (if arm then 0 else 1) t ≤ (if arm then 1 / 50 else 9 / 100)) ∧
    (∀ t ∈ Icc (4+10 / (ν : ℝ)) H,
      (if arm then 11 / 100 else 7 / 50) ≤ G.target (if arm then 1 else 0) t) := by
  have hνR : 0 < (ν : ℝ) := by exact_mod_cast hν
  have hbands := query_cue_bands hν hlam noise G hdata arm hb hstart hinput hloads hnoise
  have hramp := query_ramped_cue hν hlam noise G hdata arm hb hstart hinput hloads hnoise
  have htarget (u : ℝ) (hu : u ∈ Icc (4 : ℝ) H) (i : Fin 6) :=
    query_actual_target hν hlam noise G hdata (hinput u hu) i
  cases arm
  · constructor
    · intro t ht
      simp only [Bool.false_eq_true,ite_false]
      rw [htarget t ht 1]
      apply query_stop_rival_cap (by simpa [queryRoute] using hloads t ht)
        (hbands t ht).2.2
      linarith [(abs_le.mp (hbands t ht).1).1]
    · intro t ht
      have ht4 : 4 ≤ t := by linarith [ht.1,div_pos (by norm_num : (0 : ℝ) < 10) hνR]
      simp only [Bool.false_eq_true,ite_false]
      rw [htarget t ⟨ht4,ht.2⟩ 0]
      apply query_stop_winner_floor (by simpa [queryRoute] using hloads t ⟨ht4,ht.2⟩)
        (by simpa using hramp t ht)
      linarith [(abs_le.mp (hbands t ⟨ht4,ht.2⟩).1).1]
  · constructor
    · intro t ht
      simp only [ite_true]
      rw [htarget t ht 0]
      exact query_continue_rival_cap (hloads t ht)
        (by simpa [queryRoute] using exam_link_three_sharp.le) (hbands t ht).2.2
    · intro t ht
      have ht4 : 4 ≤ t := by linarith [ht.1,div_pos (by norm_num : (0 : ℝ) < 10) hνR]
      simp only [ite_true]
      rw [htarget t ⟨ht4,ht.2⟩ 1]
      apply query_continue_winner_floor (hloads t ⟨ht4,ht.2⟩)
        (by simpa [queryRoute] using exam_link_three_sharp.le) (by simpa using hramp t ht)
      linarith [(abs_le.mp (hbands t ⟨ht4,ht.2⟩).1).2]

end
end MindFormal.OmissionTests.L84
