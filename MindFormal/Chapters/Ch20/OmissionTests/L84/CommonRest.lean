import MindFormal.Chapters.Ch20.OmissionTests.L84.CommonClosure

set_option linter.style.header false

/-! Closed cut at the common query. The instruction at time four is
replaced by the common query without changing the carried state. Quiet
activity follows on a whole late neutral interval, including its endpoint. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

theorem common_rest_endpoint (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift)
    (hstart : G.state 0 = omissionStart)
    (B : Fin 6 → Fin 6 → ℝ) (hB : ∀ i j, |B i j| ≤ 10000)
    (hcol : ∀ i, B i 4 = 0)
    (hB3 : ∀ i j, |mindRelation (G.state 3) i j - B i j| ≤ 1 / 100)
    (continued : Bool) {b : ℝ} (hb : b ≤ 1 / 10 ^ 60)
    (hνlarge : (10 ^ 60 : ℝ) ≤ (ν : ℝ)) (hLam : (lam : ℝ) = 10 ^ 15)
    (hinput : ∀ u ∈ Icc (0 : ℝ) 4, G.input u = pairedInput continued u)
    (hnoise : ∀ u ∈ Icc (0 : ℝ) 4, ∀ j, |G.driver u.toNNReal j| ≤ b) :
    ∀ t ∈ Icc (7 / 2 : ℝ) 4,
      (∀ i j, |mindRelation (G.state t) i j - B i j| ≤ 1 / 50) ∧
      (∀ i : Fin 6, G.x t i ≤ 1 / 10 ^ 10) := by
  have hb0 : b ≤ 1/1000000 := by norm_num at hb ⊢; linarith
  have hphys := omission_activity_trace_box hν hlam noise G hdata hstart
    (fun u hu i ↦ (hnoise u hu _).trans hb0)
  have hx3 (i : Fin 6) : G.x 3 i ≤ 2 := (hphys 3 ⟨by norm_num,by norm_num⟩).1 i |>.2
  have hνeq : G.data.activity.ν = (ν : ℝ) := by
    rw [hdata]
    simp [exposureInstance,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]
  have hpre (t : ℝ) (ht : t ∈ Ico (7 / 2 : ℝ) 4) :
      (∀ i j, |mindRelation (G.state t) i j - B i j| ≤ 1 / 50) ∧
      (∀ i : Fin 6, G.x t i ≤ 1 / 10 ^ 10) := by
    have hTt : 3+instructionWindow ≤ t := by
      norm_num [instructionWindow,maskRate] at ht ⊢
      linarith [ht.1]
    have hinput0 (u : ℝ) (hu : u ∈ Icc (3 : ℝ) t) :
        G.input u = instructionOnly (u-3) := by
      rw [hinput u ⟨by linarith [hu.1],hu.2.trans ht.2.le⟩]
      simp [pairedInput,not_lt.mpr hu.1,hu.2.trans_lt ht.2]
    have hnoise0 (u : ℝ) (hu : u ∈ Icc (0 : ℝ) t) (j) :
        |G.driver u.toNNReal j| ≤ b := hnoise u ⟨hu.1,hu.2.trans ht.2.le⟩ j
    have hc := common_rest_closed hν hlam noise G hdata hstart B hB hcol hB3 hTt ht.2.le
      hνlarge hLam hb hinput0 hnoise0
    have hquiet := common_tail_targets hν hlam noise G hdata hstart B hB hcol hB3 hTt hb
      hinput0 hnoise0 (fun u hu i j ↦ (hc u hu).1 i j |>.le.trans (by norm_num))
      (fun u hu i hi ↦ (hc u hu).2 i hi |>.le)
    refine ⟨fun i j ↦ (hc t ⟨hTt,le_rfl⟩).1 i j |>.le,?_⟩
    intro i
    by_cases hi : i = 4
    · subst i
      have hSt : 3+instructionTail ≤ t := by
        norm_num [instructionTail] at ht ⊢
        linarith [ht.1]
      have hr := (omission_activity_read_bounds G 4
        (by norm_num [instructionTail] : 0 ≤ 3+instructionTail) hSt
        (fun u hu ↦ hnoise0 u hu _)
        (fun u hu ↦ by rw [hquiet.2 u hu]; exact ⟨le_rfl,le_rfl⟩)).2
      have hs4 : 3+instructionTail ∈ Icc (0 : ℝ) 4 := by
        norm_num [instructionTail]
      have hm := referenceActivity_start_mono (ν := (ν : ℝ)) (c := 0)
        (t := t-(3+instructionTail)) ((hphys _ hs4).1 4 |>.2)
      rw [hνeq] at hr
      have he : Real.exp (-(ν : ℝ)*(t-(3+instructionTail))) ≤ 1/10^20 := by
        apply (Real.exp_le_exp.mpr (show
          -(ν : ℝ)*(t-(3+instructionTail)) ≤ -(ν : ℝ)*instructionWindow by
            have hn : 0 < (ν : ℝ) := by exact_mod_cast hν
            have htime : instructionWindow ≤ t-(3+instructionTail) := by
              norm_num [instructionWindow,instructionTail,maskRate] at ht ⊢
              linarith [ht.1]
            nlinarith)).trans
        exact instruction_window_exp_bound hνlarge
      simp only [referenceActivity,sub_zero,zero_add,neg_mul] at hm hr
      rw [neg_mul] at he
      norm_num at hb ⊢
      linarith
    · have hx := common_quiet_activity hν hlam noise G hdata hTt hνlarge hx3 hnoise0
        hquiet.1 i hi
      norm_num at hx hb ⊢
      linarith
  have hend : (4 : ℝ) ∈ closure (Ico (7 / 2 : ℝ) 4) := by
    rw [closure_Ico (by norm_num : (7 / 2 : ℝ) ≠ 4)]
    norm_num
  have hW4 (i j : Fin 6) : |mindRelation (G.state 4) i j - B i j| ≤ 1 / 50 := by
    let C : Set ℝ := {u | |mindRelation (G.state u) i j - B i j| ≤ 1 / 50}
    have hC : IsClosed C := by
      have hc := G.state.continuous
      apply isClosed_le _ continuous_const
      unfold mindRelation
      fun_prop
    exact closure_minimal (fun u hu ↦ (hpre u hu).1 i j) hC hend
  have hx4 (i : Fin 6) : G.x 4 i ≤ 1 / 10 ^ 10 := by
    let C : Set ℝ := {u | G.x u i ≤ 1 / 10 ^ 10}
    have hC : IsClosed C := by
      have hc := G.state.continuous
      apply isClosed_le _ continuous_const
      unfold PhysicalGlobalData.x mindActivity
      fun_prop
    exact closure_minimal (fun u hu ↦ (hpre u hu).2 i) hC hend
  intro t ht
  rcases eq_or_lt_of_le ht.2 with he | hl
  · subst t
    exact ⟨hW4,hx4⟩
  · exact hpre t ⟨ht.1,hl⟩

end
end MindFormal.OmissionTests.L84
