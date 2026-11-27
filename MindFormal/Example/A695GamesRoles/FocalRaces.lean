import MindFormal.Example.A695GamesRoles.FocalPolicy
import MindFormal.Example.A695GamesRoles.LearnerReads

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory CountableContinuationRepair

def focalLower (epsilon : ℝ) : ℝ := epsilon^3/1000000
def focalUpper (epsilon : ℝ) : ℝ := 3*epsilon^3

variable (G : SharpPath 7 2 Unit Unit) {K : ℕ} {epsilon H : ℝ} {arm : Bool}
    (he : epsilon ∈ Ioc (0 : ℝ) 1)
    (hd : G.data=nativeData 0 K epsilon he.1) (hs : G.state 0=start arm 0)
    (he6 : epsilon^6 ≤ tiny)
    (hn : ∀ t ∈ Icc 0 H,∀ c,|G.driver t.toNNReal c| ≤ tiny)
    (hW : ∀ t ∈ Icc 0 H,∀ i j,
      |mindRelation (G.state t) i j-mindRelation (focalStart arm) i j| ≤ tiny)
    (hv : ∀ t ∈ Icc 0 H,∀ i b,|mindValue (G.state t) i b ()| ≤ tiny)
    (hu : ∀ t ∈ Icc 0 H,∀ i,G.input t i ≤ 128)
    (hquery : ∀ t ∈ Icc 0 H,∀ i : Fin 7,i.val < 5 → G.input t i=queryDrive i)

include hd hs he6 hn hW hu hquery in
theorem focal_target_margins : ∀ t ∈ Icc 0 H,
    (3/2000 : ℝ) ≤ G.target (policyLabel arm) t ∧
      (1/1000000000000 : ℝ) ≤ G.target (policyLabel arm) t-G.target (policyRival arm) t := by
  have hh := focal_path_enclosure G he hd hs he6 hn hW hu hquery
  have hb := activity_trace_bound G he hd hs (by norm_num [tiny]) hn
  intro t ht
  have hp := hh t ht
  apply focal_policy_targets G he.1 hd hp.1 (hb t ht).1 hp.2.2.1.1 hp.2.2.1.2
    hp.2.2.2.1 hp.2.2.2.2
  exact focal_inputs_small G he.1 hd (hb t ht).1 (fun i ↦ (hb t ht).2 i ())
    (hW t ht) he6 (hquery t ht)

include hd hs hn hv in
theorem focal_before {t : ℝ} (ht : t ∈ Icc 0 H) (hbefore : t < focalLower epsilon) :
    ∀ i,(mind 0 K epsilon he.1).reads.guards false (physicalRetract (G.state t)) i < 0 := by
  have hnu : G.data.activity.ν=(epsilon^3)⁻¹ := by rw [hd,(native_parameters 0 K epsilon he.1).1]
  have hc : G.data.activity.ν*focalLower epsilon=(1/1000000 : ℝ) := by
    rw [hnu]
    dsimp [focalLower]
    field_simp [ne_of_gt he.1]
  have htime : G.data.activity.ν*t < 1/1000000 := by
    have hh := mul_lt_mul_of_pos_left hbefore G.data.activity.ν_pos
    rwa [hc] at hh
  intro i
  rw [action_guard _ _ _ _ _ (G.physical t)]
  norm_num only [ite_true]
  by_cases hi : i=0 ∨ i=1
  · rw [ite_eq_left hi]
    have hstart : mindActivity (G.state 0) i=0 := by
      rcases hi with rfl | rfl <;> norm_num [hs,start,mindActivity,focalStart,predictionStart]
    have hconv := expConv_mono G.data.activity.ν_pos ht.1 (le_refl (0 : ℝ))
      (G.target_integrable i ht.1) intervalIntegrable_const
      (fun s _ ↦ ((G.target_bounds i s).2).le.trans (by
        have hg := G.data.activity.g_pos
        linarith : 1-G.data.activity.g ≤ 1))
    rw [A617Judgment.Episodes.expConv_const G.data.activity.ν_pos] at hconv
    simp only [mul_zero,zero_add,one_mul,A617Judgment.Episodes.firstTail] at hconv
    have hn' := abs_le.mp (G.activity_near_targetConv i (fun s hs ↦ hn s hs _) t ht)
    change _ ≤ mindActivity (G.state t) i-G.targetConv i t ∧ _ ≤ _ at hn'
    have htarget : G.targetConv i t ≤ 1-Real.exp (-G.data.activity.ν*t) := by
      simpa only [SharpPath.targetConv,hstart] using hconv
    have he' := Real.add_one_le_exp (-G.data.activity.ν*t)
    have hb0 := abs_le.mp (hv t ht i 0)
    have hb1 := abs_le.mp (hv t ht i 1)
    norm_num [tiny] at hn' hb0 hb1
    norm_num
    linarith [hn'.2,hb0.2,hb1.1]
  · simp [hi]

include hd hs he6 hn hW hv hu hquery in
theorem focal_qualifies {t : ℝ} (ht : t ∈ Icc 0 H) (hafter : focalUpper epsilon ≤ t) :
    0 ≤ (mind 0 K epsilon he.1).reads.guards false (physicalRetract (G.state t)) (policyLabel arm) := by
  have hstart : mindActivity (G.state 0) (policyLabel arm)=0 := by
    cases arm <;> norm_num [policyLabel,hs,start,mindActivity,focalStart,predictionStart]
  have hh := expConv_mono G.data.activity.ν_pos ht.1 (le_refl (0 : ℝ))
    intervalIntegrable_const (G.target_integrable (policyLabel arm) ht.1)
    (fun s hst ↦ (focal_target_margins G he hd hs he6 hn hW hu hquery s
      ⟨hst.1,hst.2.trans ht.2⟩).1)
  rw [A617Judgment.Episodes.expConv_const G.data.activity.ν_pos] at hh
  simp only [mul_zero,zero_add,A617Judgment.Episodes.firstTail] at hh
  have hnu : G.data.activity.ν*focalUpper epsilon=3 := by
    rw [hd,(native_parameters 0 K epsilon he.1).1]
    dsimp [focalUpper]
    field_simp [ne_of_gt he.1]
  have htime : 3 ≤ G.data.activity.ν*t := by
    have ha := mul_le_mul_of_nonneg_left hafter G.data.activity.ν_pos.le
    rwa [hnu] at ha
  have he' : Real.exp (-G.data.activity.ν*t) ≤ (1/4 : ℝ) := by
    have h1 := Real.add_one_le_exp (G.data.activity.ν*t)
    have h2 : Real.exp (-G.data.activity.ν*t)*Real.exp (G.data.activity.ν*t)=1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_pos (-G.data.activity.ν*t)]
  have hn' := abs_le.mp (G.activity_near_targetConv (policyLabel arm)
    (fun s hs ↦ hn s hs _) t ht)
  have htarget : (3/2000)*(1-Real.exp (-G.data.activity.ν*t)) ≤ G.targetConv (policyLabel arm) t := by
    simpa only [SharpPath.targetConv,hstart] using hh
  have hb0 := abs_le.mp (hv t ht (policyLabel arm) 0)
  have hb1 := abs_le.mp (hv t ht (policyLabel arm) 1)
  rw [action_guard _ _ _ _ _ (G.physical t)]
  have hl : policyLabel arm=0 ∨ policyLabel arm=1 := by cases arm <;> simp [policyLabel]
  simp only [hl,ite_true] at *
  norm_num only [ite_true]
  norm_num [tiny] at hn' hb0 hb1 ⊢
  linarith [hn'.1,hb0.1,hb1.2]

include hd hs he6 hn hW hv hu hquery in
theorem focal_dominates {t : ℝ} (ht : t ∈ Icc 0 H) (hafter : focalLower epsilon ≤ t) :
    (mind 0 K epsilon he.1).reads.scores false (physicalRetract (G.state t)) (policyRival arm) <
      (mind 0 K epsilon he.1).reads.scores false (physicalRetract (G.state t)) (policyLabel arm) := by
  have hsame : mindActivity (G.state 0) (policyLabel arm)=mindActivity (G.state 0) (policyRival arm) := by
    cases arm <;> norm_num [policyLabel,policyRival,hs,start,mindActivity,focalStart,predictionStart]
  have hh := activity_pair_gap G (policyLabel arm) (policyRival arm)
    (fun s hs i ↦ hn s hs _) hsame
    (fun s hst ↦ (focal_target_margins G he hd hs he6 hn hW hu hquery s hst).2) t ht
  have hnu : G.data.activity.ν*focalLower epsilon=(1/1000000 : ℝ) := by
    rw [hd,(native_parameters 0 K epsilon he.1).1]
    dsimp [focalLower]
    field_simp [ne_of_gt he.1]
  have htime : (1/1000000 : ℝ) ≤ G.data.activity.ν*t := by
    have ha := mul_le_mul_of_nonneg_left hafter G.data.activity.ν_pos.le
    rwa [hnu] at ha
  have htail := firstTail_small_lower G.data.activity.ν_pos htime
  rw [action_score _ _ _ _ _ (G.physical t),action_score _ _ _ _ _ (G.physical t)]
  have hb0 := abs_le.mp (hv t ht (policyLabel arm) 0)
  have hb1 := abs_le.mp (hv t ht (policyLabel arm) 1)
  have hr0 := abs_le.mp (hv t ht (policyRival arm) 0)
  have hr1 := abs_le.mp (hv t ht (policyRival arm) 1)
  norm_num [tiny] at hh htail hb0 hb1 hr0 hr1
  linarith [hb0.1,hb1.2,hr0.2,hr1.1]

end
end MindFormal.A695GamesRoles.Learner
