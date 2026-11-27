import MindFormal.Example.RedundantPrice.Paths

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Six printed rational margins on the original all-moving paths. -/
namespace MindFormal.RedundantPrice
noncomputable section
open Set MeasureTheory
open scoped NNReal

def score (s : MindState (Fin 13) 2 Unit Unit) (i : Fin 13) : ℝ :=
  mindActivity s i+mindValue s i 0 ()-mindValue s i 1 ()

variable {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1/10000000) (expanded : Bool)
  (R : PhysicalGlobalData 13 2 Unit Unit)
  (hdata : R.data=(mind ε).drift) (hstart : R.state 0=start.val)
  (hb : ∀ t ∈ Icc (0:ℝ) horizon,InCorridorBox start.val 1 1 (30*ε) (4/5) (R.state t))
  (hn : ∀ t ∈ Icc (0:ℝ) horizon,∀ c,|R.driver t.toNNReal c| ≤ ε)
  (hu : ∀ t ∈ Icc (0:ℝ) horizon,R.input t=presentation expanded none)

include hε hdata hstart hb hn hu in
theorem single_value_error (i : Fin 13) :
    |score (R.state horizon) i-(mindActivity (R.state horizon) i+
      mindValue start.val i 0 ()-mindValue start.val i 1 ())| ≤ 318*ε := by
  have h0 := values_refined hε expanded R hdata hstart hb hn hu
    horizon ⟨horizon_pos.le,le_rfl⟩ i 0
  have h1 := values_refined hε expanded R hdata hstart hb hn hu
    horizon ⟨horizon_pos.le,le_rfl⟩ i 1
  dsimp [score]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h0).1,(abs_le.mp h1).2],
    by linarith [(abs_le.mp h0).2,(abs_le.mp h1).1]⟩

include hε hdata hstart hb hn hu in
/-- All four endpoint value coordinates are paid, not just the initially nonzero one. -/
theorem contrast_value_error :
    |(score (R.state horizon) 0-score (R.state horizon) 1)-
      (mindActivity (R.state horizon) 0-mindActivity (R.state horizon) 1+17/100)| ≤
      636*ε := by
  have ha := single_value_error hε expanded R hdata hstart hb hn hu 0
  have hr := single_value_error hε expanded R hdata hstart hb hn hu 1
  norm_num [start,mindValue] at ha hr
  exact abs_le.mpr ⟨by linarith [(abs_le.mp ha).1,(abs_le.mp hr).2],
    by linarith [(abs_le.mp ha).2,(abs_le.mp hr).1]⟩

include hε hsmall hdata hstart hb hn hu in
theorem cue_endpoint :
    if expanded then
      mindActivity (R.state horizon) 2 ≤ 259967/1307200+11036*ε
    else 269081/1009600-11036*ε ≤ mindActivity (R.state horizon) 2 := by
  have hc (t : ℝ) (ht : t ∈ Icc (0:ℝ) horizon) :=
    refined_targets (cue_interval hε expanded R hdata hstart hb hn hu hsmall t ht)
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) horizon) :=
    actual_target_error hε expanded R hdata hb hu t ht (2:Fin 13)
  cases expanded
  · simp only [Bool.false_eq_true,ite_false]
    have hh := activity_bounds R (2:Fin 13) horizon_pos.le
      (δ := ε) (a := 200/631-1/20-11032*ε) (b := 1)
      (fun t ht ↦ hn t ht _) (by
        intro t ht
        exact ⟨by linarith [(abs_le.mp (he t ht)).1,(hc t ht).1],
          by linarith [(R.target_bounds 2 t).2,R.data.activity.g_pos]⟩)
    rw [actual_rate R hdata,hstart] at hh
    norm_num [held,start,mindActivity,exp_neg_horizon] at hh
    dsimp only [mindActivity] at ⊢
    linarith [hh.1]
  · simp only [ite_true]
    have hh := activity_bounds R (2:Fin 13) horizon_pos.le
      (δ := ε) (a := 0) (b := 200/817-1/20+11032*ε)
      (fun t ht ↦ hn t ht _) (by
        intro t ht
        exact ⟨(R.target_bounds 2 t).1,
          by linarith [(abs_le.mp (he t ht)).2,(hc t ht).2.1]⟩)
    rw [actual_rate R hdata,hstart] at hh
    norm_num [held,start,mindActivity,exp_neg_horizon] at hh
    dsimp only [mindActivity] at ⊢
    linarith [hh.2]

include hε hsmall hdata hstart hb hn hu in
theorem contrast_endpoint :
    if expanded then 2461/110800-22708*ε ≤ score (R.state horizon) 0-score (R.state horizon) 1
    else score (R.state horizon) 0-score (R.state horizon) 1 ≤ -1919/246800+22708*ε := by
  have hc (t : ℝ) (ht : t ∈ Icc (0:ℝ) horizon) :=
    refined_targets (cue_interval hε expanded R hdata hstart hb hn hu hsmall t ht)
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) horizon) (i : Fin 13) :=
    actual_target_error hε expanded R hdata hb hu t ht i
  have hv := contrast_value_error hε expanded R hdata hstart hb hn hu
  have ht0 (t : ℝ) : -2 ≤ R.target 0 t-R.target 1 t ∧ R.target 0 t-R.target 1 t ≤ 2 := by
    constructor <;> linarith [(R.target_bounds 0 t).1,(R.target_bounds 0 t).2,
      (R.target_bounds 1 t).1,(R.target_bounds 1 t).2,R.data.activity.g_pos]
  cases expanded
  · simp only [Bool.false_eq_true,ite_false]
    have hh := activity_contrast_bounds R (0:Fin 13) 1 horizon_pos.le
      (δ := ε) (a := -2) (b := -(117/617)+22064*ε)
      (fun t ht i ↦ hn t ht _) (by
        intro t ht
        exact ⟨(ht0 t).1,by linarith [(abs_le.mp (he t ht 0)).2,
          (abs_le.mp (he t ht 1)).1,(hc t ht).2.2.1]⟩)
    rw [actual_rate R hdata,hstart] at hh
    norm_num [held,start,mindActivity,exp_neg_horizon] at hh
    dsimp only [mindActivity] at hv
    linarith [hh.2,(abs_le.mp hv).2]
  · simp only [ite_true]
    have hh := activity_contrast_bounds R (0:Fin 13) 1 horizon_pos.le
      (δ := ε) (a := -(131/831)-22064*ε) (b := 2)
      (fun t ht i ↦ hn t ht _) (by
        intro t ht
        exact ⟨by linarith [(abs_le.mp (he t ht 0)).1,
          (abs_le.mp (he t ht 1)).2,(hc t ht).2.2.2.1],(ht0 t).2⟩)
    rw [actual_rate R hdata,hstart] at hh
    norm_num [held,start,mindActivity,exp_neg_horizon] at hh
    dsimp only [mindActivity] at hv
    linarith [hh.1,(abs_le.mp hv).1]

include hε hsmall hdata hstart hb hn hu in
theorem winner_endpoint :
    if expanded then 23/100+8173/443200-11354*ε ≤ score (R.state horizon) 0
    else 23/100+64509/987200-11354*ε ≤ score (R.state horizon) 1 := by
  have hc (t : ℝ) (ht : t ∈ Icc (0:ℝ) horizon) :=
    refined_targets (cue_interval hε expanded R hdata hstart hb hn hu hsmall t ht)
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) horizon) (i : Fin 13) :=
    actual_target_error hε expanded R hdata hb hu t ht i
  cases expanded
  · simp only [Bool.false_eq_true,ite_false]
    have hv := single_value_error hε false R hdata hstart hb hn hu 1
    norm_num [start,mindValue] at hv
    have hh := activity_bounds R (1:Fin 13) horizon_pos.le
      (δ := ε) (a := 217/617-1/20-11032*ε) (b := 1)
      (fun t ht ↦ hn t ht _) (by
        intro t ht
        exact ⟨by linarith [(abs_le.mp (he t ht 1)).1,(hc t ht).2.2.2.2.1],
          by linarith [(R.target_bounds 1 t).2,R.data.activity.g_pos]⟩)
    rw [actual_rate R hdata,hstart] at hh
    norm_num [held,start,mindActivity,exp_neg_horizon] at hh
    dsimp only [mindActivity] at hv
    linarith [hh.1,(abs_le.mp hv).1]
  · simp only [ite_true]
    have hv := single_value_error hε true R hdata hstart hb hn hu 0
    norm_num [start,mindValue] at hv
    have hh := activity_bounds R (0:Fin 13) horizon_pos.le
      (δ := ε) (a := 100/831-1/20-11032*ε) (b := 1)
      (fun t ht ↦ hn t ht _) (by
        intro t ht
        exact ⟨by linarith [(abs_le.mp (he t ht 0)).1,(hc t ht).2.2.2.2.2],
          by linarith [(R.target_bounds 0 t).2,R.data.activity.g_pos]⟩)
    rw [actual_rate R hdata,hstart] at hh
    norm_num [held,start,mindActivity,exp_neg_horizon] at hh
    dsimp only [mindActivity] at hv
    linarith [hh.1,(abs_le.mp hv).1]

/-- Exact strict rational checks throughout the source's entire epsilon range. -/
theorem six_margins {ε : ℝ} (hsmall : ε ≤ 1/10000000) :
    (23/100:ℝ) < 269081/1009600-11036*ε ∧
    259967/1307200+11036*ε < 23/100 ∧
    -1919/246800+22708*ε < 0 ∧ 0 < 2461/110800-22708*ε ∧
    0 < 64509/987200-11354*ε ∧ 0 < 8173/443200-11354*ε := by
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

end
end MindFormal.RedundantPrice
