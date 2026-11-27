import MindFormal.Example.A695GamesRoles.FocalPrediction

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory CountableContinuationRepair
open scoped BigOperators

variable (G : SharpPath 7 2 Unit Unit) {K : ℕ} {epsilon H : ℝ} {arm : Bool}
    (he : epsilon ∈ Ioc (0 : ℝ) 1)
    (hd : G.data=nativeData 0 K epsilon he.1) (hs : G.state 0=start arm 0)
    (he6 : epsilon^6 ≤ tiny)
    (hn : ∀ t ∈ Icc 0 H,∀ c,|G.driver t.toNNReal c| ≤ tiny)
    (hW : ∀ t ∈ Icc 0 H,∀ i j,
      |mindRelation (G.state t) i j-mindRelation (focalStart arm) i j| ≤ tiny)
    (hu : ∀ t ∈ Icc 0 H,∀ i,G.input t i ≤ 128)
    (hquery : ∀ t ∈ Icc 0 H,∀ i : Fin 7,i.val < 5 → G.input t i=queryDrive i)

include hd hs he6 hn hW hu hquery in
theorem focal_path_enclosure : ∀ t ∈ Icc 0 H,
    actualPool G t ∈ Icc (99 : ℝ) 10000 ∧
    (1/200 : ℝ) ≤ mindActivity (G.state t) 4 ∧
    ((1/100000000 : ℝ) ≤ mindActivity (G.state t) 2 ∧
      (1/100000000 : ℝ) ≤ mindActivity (G.state t) 3) ∧
    mindActivity (G.state t) 2+mindActivity (G.state t) 3 ≤ 9/20 ∧
    |(1-forecast arm)*mindActivity (G.state t) 2-
      forecast arm*mindActivity (G.state t) 3+(1-2*forecast arm)*(1/10000000000)| ≤
        102*tiny := by
  have hnoise : tiny ∈ Icc (0 : ℝ) (1/10) := by norm_num [tiny]
  have hbounds := activity_trace_bound G he hd hs hnoise hn
  have hpool : ∀ t ∈ Icc 0 H,actualPool G t ≤ 10000 := by
    intro t ht
    apply (native_pool_bound G he.1 hd he.2 (hu t ht) (hbounds t ht).1
      (fun i j ↦ (hW t ht i j).trans (by norm_num [tiny]))).2
  have hinputs : ∀ t ∈ Icc 0 H,∀ i : Fin 7,i.val < 5 →
      |actualInput G t i-max (queryRaw arm (mindActivity (G.state t)) i) 0| ≤ 19*tiny := by
    intro t ht
    exact focal_inputs_small G he.1 hd (hbounds t ht).1
      (fun i ↦ (hbounds t ht).2 i ()) (hW t ht) he6 (hquery t ht)
  have hcue := fun t ht ↦ focal_cue_target G he.1 hd (hpool t ht) (hinputs t ht)
  have hx4 : ∀ t ∈ Icc 0 H,(1/200 : ℝ) ≤ mindActivity (G.state t) 4 := by
    have hh := activity_lower_from_target G 4 (m := 9/1000)
      (fun t ht ↦ hn t ht _) (by norm_num [hs,start,mindActivity,focalStart,predictionStart])
      (fun t ht ↦ (hcue t ht).2)
    intro t ht
    have hb := hh t ht
    norm_num [tiny] at hb
    linarith
  have hp : ∀ t ∈ Icc 0 H,
      ((1/10000000 : ℝ) ≤ G.target 2 t ∧ (1/10000000 : ℝ) ≤ G.target 3 t) ∧
      G.target 2 t+G.target 3 t ≤ 42/100 ∧
      |(1-forecast arm)*G.target 2 t-forecast arm*G.target 3 t+
        (1-2*forecast arm)*(1/10000000000)| ≤ 100*tiny := by
    intro t ht
    exact prediction_target_bounds G he.1 hd ⟨(hcue t ht).1,hpool t ht⟩
      ⟨hx4 t ht,((hbounds t ht).1 4).2⟩ (hinputs t ht)
  have hxpred : ∀ i : Fin 7,(i=2 ∨ i=3) → ∀ t ∈ Icc 0 H,
      (1/100000000 : ℝ) ≤ mindActivity (G.state t) i := by
    intro i hi
    have hstart : (1/10000000 : ℝ) ≤ mindActivity (G.state 0) i := by
      rcases hi with rfl | rfl <;> cases arm <;>
        norm_num [hs,start,mindActivity,focalStart,predictionStart,forecast]
    have htarg : ∀ t ∈ Icc 0 H,(1/10000000 : ℝ) ≤ G.target i t := by
      rcases hi with rfl | rfl
      · exact fun t ht ↦ (hp t ht).1.1
      · exact fun t ht ↦ (hp t ht).1.2
    have hh := activity_lower_from_target G i (fun t ht ↦ hn t ht _) hstart htarg
    intro t ht
    have hb := hh t ht
    norm_num [tiny] at hb
    linarith
  have hxsum : ∀ t ∈ Icc 0 H,
      mindActivity (G.state t) 2+mindActivity (G.state t) 3 ≤ 9/20 := by
    have hh := activity_pair_upper G 2 3 (fun t ht k ↦ hn t ht _)
      (M := 42/100) (by cases arm <;>
        norm_num [hs,start,mindActivity,focalStart,predictionStart,forecast])
      (fun t ht ↦ (hp t ht).2.1)
    intro t ht
    have hb := hh t ht
    norm_num [tiny] at hb
    linarith
  intro t ht
  refine ⟨⟨(hcue t ht).1,hpool t ht⟩,hx4 t ht,
    ⟨hxpred 2 (.inl rfl) t ht,hxpred 3 (.inr rfl) t ht⟩,hxsum t ht,?_⟩
  let p := forecast arm
  let T : ℝ → ℝ := fun s ↦ (1-p)*G.target 2 s+(-p)*G.target 3 s+(1-2*p)*(1/10000000000)
  have hi : IntervalIntegrable T volume 0 t :=
    (((G.target_integrable 2 ht.1).const_mul (1-p)).add
      ((G.target_integrable 3 ht.1).const_mul (-p))).add intervalIntegrable_const
  have hzero : (1-p)*mindActivity (G.state 0) 2+(-p)*mindActivity (G.state 0) 3+
      (1-2*p)*(1/10000000000)=0 := by
    cases arm <;> norm_num [p,forecast,hs,start,mindActivity,focalStart,predictionStart]
  have hfilter := filter_uniform_error G.data.activity.ν_pos ht.1
    (by norm_num [tiny] : 0 ≤ 100*tiny) hi intervalIntegrable_const
    (Tb := fun _ ↦ 0) (show |(0 : ℝ)-0| ≤ 0 by norm_num)
    (fun s hs ↦ by simpa only [T,p,sub_zero,neg_mul,← sub_eq_add_neg] using
      (hp s ⟨hs.1,hs.2.trans ht.2⟩).2.2)
  have hz : expConv G.data.activity.ν 0 (fun _ ↦ (0:ℝ)) t=0 := by simp [expConv]
  rw [hz,sub_zero,zero_add] at hfilter
  have ha := activity_affine_error G 2 3 (fun s hs i ↦ hn s hs _)
    (1-p) (-p) ((1-2*p)*(1/10000000000)) ht
  rw [hzero] at ha
  have hpb := forecast_bounds arm
  have habs : |1-p|+|-p|=1 := by
    rw [abs_of_nonneg (by dsimp [p]; linarith [hpb.2]),abs_neg,
      abs_of_nonneg (by dsimp [p]; linarith [hpb.1])]
    ring
  rw [habs] at ha
  change |_ - expConv G.data.activity.ν 0 T t| ≤ _ at ha
  have hh := (abs_add_le
    ((1-p)*mindActivity (G.state t) 2+(-p)*mindActivity (G.state t) 3+
      (1-2*p)*(1/10000000000)-expConv G.data.activity.ν 0 T t)
    (expConv G.data.activity.ν 0 T t)).trans (add_le_add ha hfilter)
  simp only [sub_add_cancel,one_mul] at hh
  simpa only [p,neg_mul,← sub_eq_add_neg] using
    (hh.trans (by linarith : 2*tiny+100*tiny ≤ 102*tiny))

end
end MindFormal.A695GamesRoles.Learner
