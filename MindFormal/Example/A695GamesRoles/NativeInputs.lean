import MindFormal.Example.A695GamesRoles.LearnerNative
import MindFormal.Example.A695GamesRoles.FocalInputs

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory CountableContinuationRepair
open scoped NNReal

/-- Small primary carriers retain their full declared delivery under K. -/
theorem word_near_offers {K : ℕ} (hK : 0 < K) (epsilon : ℝ) (t : ℝ≥0)
    (h : RawHist) (a : Fin 2) (i : Fin 7) :
    |word K epsilon t h a i-offers epsilon t a i| ≤ 28/(K:ℝ) := by
  have hkp : (0:ℝ) < K := by exact_mod_cast hK
  have hdel (b : Fin 2) : |delivered epsilon t h a b/(K:ℝ)| ≤ 28/(K:ℝ) := by
    rw [abs_of_nonneg (div_nonneg (delivered_bounds _ _ _ _ _).1 hkp.le)]
    exact div_le_div_of_nonneg_right (delivered_bounds _ _ _ _ _).2 hkp.le
  unfold word
  split_ifs <;> simp only [add_sub_cancel_left] <;> first
    | exact hdel _
    | simpa using div_nonneg (by norm_num : (0:ℝ) ≤ 28) hkp.le

theorem word_focal_query (K : ℕ) (epsilon : ℝ) (t : ℝ≥0) (h : RawHist)
    (i : Fin 7) (hi : i.val < 5) : word K epsilon t h 0 i=queryDrive i := by
  have hi5 : i ≠ 5 := by intro hh; rw [hh] at hi; norm_num at hi
  have hi6 : i ≠ 6 := by intro hh; rw [hh] at hi; norm_num at hi
  simp [word,hi5,hi6,offers,queryDrive]

theorem word_partner_cost {K : ℕ} (hK : 0 < K) (epsilon : ℝ) (t : ℝ≥0) (h : RawHist) :
    reward K (word K epsilon t h 1) 1=0 := by
  rw [word_reward K hK]
  norm_num [delivered]

/-- A bounded native primary stream is integrable at every finite cut.
No zero-mean assumption about innovations is involved. -/
theorem reward_integrable (G : SharpPath 7 2 Unit Unit) (K : ℕ)
    (hm : Measurable G.input) (hb : ∀ t b,reward K (G.input t) b ∈ Icc (0:ℝ) 28)
    (b : Fin 2) (s t : ℝ) : IntervalIntegrable (fun r ↦ reward K (G.input r) b) volume s t := by
  have hmeas : Measurable (fun r ↦ reward K (G.input r) b) := by
    unfold reward
    split_ifs <;> exact ((measurable_pi_apply _).comp hm).const_mul _
  have hi : IntegrableOn (fun r ↦ reward K (G.input r) b) (uIcc s t) :=
    IntegrableOn.of_bound (by exact measure_Icc_lt_top) hmeas.aestronglyMeasurable.restrict 28
      (.of_forall fun r ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg (hb r b).1]
        exact (hb r b).2)
  exact intervalIntegrable_iff.mpr (hi.mono_set uIoc_subset_uIcc)

end
end MindFormal.A695GamesRoles.Learner
