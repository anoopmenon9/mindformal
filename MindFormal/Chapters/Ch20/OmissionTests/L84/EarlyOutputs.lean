import MindFormal.Chapters.Ch20.OmissionTests.L84.PairedPreparation

set_option linter.style.header false

/-! Output exclusion before the common prompt. The two changes of
instruction are treated by continuity of the original state, including
their closed endpoints, rather than by assigning a quiet trajectory. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

theorem stopped_early_outputs (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift)
    (hstart : G.state 0 = omissionStart) {b : ℝ}
    (hνlarge : (10 ^ 60 : ℝ) ≤ (ν : ℝ)) (hLam : (lam : ℝ) = 10 ^ 15)
    (hb : b ≤ 1 / 10 ^ 60)
    (hinput : ∀ u ∈ Icc (0 : ℝ) 3, G.input u = pairedInput false u)
    (hnoise : ∀ u ∈ Icc (0 : ℝ) 3, ∀ j, |G.driver u.toNNReal j| ≤ b) :
    ∀ t ∈ Icc (0 : ℝ) 3, ∀ i : Fin 6, i.val < 2 → G.x t i ≤ 1 / 1000 := by
  have hT3 : instructionWindow < 3 :=
    instruction_tail_order.2.1.trans instruction_tail_order.2.2
  have hb0 : b ≤ 1 / 1000000 := by linarith
  have hq := native_instruction_quench hν hlam noise G hdata hstart hLam.le
    (fun u hu ↦ by
      rw [hinput u ⟨hu.1,hu.2.trans hT3.le⟩]
      simp [pairedInput,hu.2.trans_lt hT3])
    (fun u hu j ↦ (hnoise u ⟨hu.1,hu.2.trans hT3.le⟩ j).trans hb0)
  have hpre (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 3) (i : Fin 6) (hi : i.val < 2) :
      G.x t i ≤ 1 / 1000 := by
    have hi4 : i ≠ 4 := by intro he; subst i; norm_num at hi
    by_cases htT : t ≤ instructionWindow
    · have hx0 : G.x 0 i = 0 := by
        change mindActivity (G.state 0) i = 0
        rw [hstart]
        have hi2 : i ≠ 2 := by intro he; subst i; norm_num at hi
        simp [omissionStart,exposureState,mindActivity,hi2]
      have hx := (omission_activity_read_bounds G i le_rfl ht.1
        (fun u hu ↦ hnoise u ⟨hu.1,hu.2.trans ht.2.le⟩ _)
        (fun u hu ↦ by
          rw [hq u ⟨hu.1,hu.2.trans htT⟩ i hi4]
          exact ⟨le_rfl,le_rfl⟩)).2
      rw [hx0] at hx
      norm_num [referenceActivity] at hx
      linarith
    · have hc := stopped_tail_closed hν hlam noise G hdata hstart (le_of_not_ge htT)
        ht.2.le hνlarge hLam hb (fun u hu ↦ by
          rw [hinput u ⟨hu.1,hu.2.trans ht.2.le⟩]
          simp [pairedInput,hu.2.trans_lt ht.2])
        (fun u hu j ↦ hnoise u ⟨hu.1,hu.2.trans ht.2.le⟩ j) t ⟨le_of_not_ge htT,le_rfl⟩
      exact ((hc.2 i hi4).le).trans (by norm_num)
  have hend : (3 : ℝ) ∈ closure (Ico (0 : ℝ) 3) := by
    rw [closure_Ico (by norm_num : (0 : ℝ) ≠ 3)]
    norm_num
  intro t ht i hi
  rcases eq_or_lt_of_le ht.2 with he | hl
  · subst t
    let C : Set ℝ := {u | G.x u i ≤ 1 / 1000}
    have hC : IsClosed C := by
      apply isClosed_le _ continuous_const
      unfold PhysicalGlobalData.x mindActivity
      fun_prop
    exact closure_minimal (fun u hu ↦ hpre u hu i hi) hC hend
  · exact hpre t ⟨ht.1,hl⟩ i hi

theorem common_early_outputs (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift)
    (hstart : G.state 0 = omissionStart)
    (B : Fin 6 → Fin 6 → ℝ) (hB : ∀ i j, |B i j| ≤ 10000)
    (hcol : ∀ i, B i 4 = 0)
    (hB3 : ∀ i j, |mindRelation (G.state 3) i j - B i j| ≤ 1 / 100)
    (arm : Bool) {b : ℝ} (hb : b ≤ 1 / 10 ^ 60)
    (hνlarge : (10 ^ 60 : ℝ) ≤ (ν : ℝ)) (hLam : (lam : ℝ) = 10 ^ 15)
    (hinput : ∀ u ∈ Icc (0 : ℝ) 4, G.input u = pairedInput arm u)
    (hnoise : ∀ u ∈ Icc (0 : ℝ) 4, ∀ j, |G.driver u.toNNReal j| ≤ b)
    (hprefix : ∀ t ∈ Icc (0 : ℝ) 3, ∀ i : Fin 6, i.val < 2 → G.x t i ≤ 1 / 1000) :
    ∀ t ∈ Icc (0 : ℝ) 4, ∀ i : Fin 6, i.val < 2 → G.x t i ≤ 1 / 500 := by
  have hT4 : 3+instructionWindow < 4 := by
    norm_num [instructionWindow,maskRate]
  have hb0 : b ≤ 1 / 1000000 := by linarith
  have hphys := omission_activity_trace_box hν hlam noise G hdata hstart
    (fun u hu i ↦ (hnoise u hu _).trans hb0)
  have hq := common_window_targets hν hlam noise G hdata B hB hB3 hb
    (fun u hu ↦ hphys u ⟨by linarith [hu.1],hu.2.trans hT4.le⟩)
    (fun u hu ↦ by
      rw [hinput u ⟨by linarith [hu.1],hu.2.trans hT4.le⟩]
      simp [pairedInput,not_lt.mpr hu.1,hu.2.trans_lt hT4])
    (fun u hu j ↦ hnoise u ⟨hu.1,hu.2.trans hT4.le⟩ j)
  have hpre (t : ℝ) (ht : t ∈ Ico (3 : ℝ) 4) (i : Fin 6) (hi : i.val < 2) :
      G.x t i ≤ 1 / 500 := by
    have hi4 : i ≠ 4 := by intro he; subst i; norm_num at hi
    by_cases htT : t ≤ 3+instructionWindow
    · have hx := (omission_activity_read_bounds G i (by norm_num : (0 : ℝ) ≤ 3) ht.1
        (fun u hu ↦ hnoise u ⟨hu.1,hu.2.trans ht.2.le⟩ _)
        (fun u hu ↦ by
          rw [hq u ⟨hu.1,hu.2.trans htT⟩ i hi4]
          exact ⟨le_rfl,le_rfl⟩)).2
      have hm := referenceActivity_start_mono (ν := G.data.activity.ν) (c := 0)
        (t := t-3) (hprefix 3 ⟨by norm_num,le_rfl⟩ i hi)
      have he := referenceActivity_le_max (ν := G.data.activity.ν) (c := 0)
        (z := 1 / 1000) G.data.activity.ν_pos.le (by linarith [ht.1] : 0 ≤ t-3)
      norm_num at he
      linarith
    · have hc := common_rest_closed hν hlam noise G hdata hstart B hB hcol hB3
        (le_of_not_ge htT) ht.2.le hνlarge hLam hb (fun u hu ↦ by
          rw [hinput u ⟨by linarith [hu.1],hu.2.trans ht.2.le⟩]
          simp [pairedInput,not_lt.mpr hu.1,hu.2.trans_lt ht.2])
        (fun u hu j ↦ hnoise u ⟨hu.1,hu.2.trans ht.2.le⟩ j) t ⟨le_of_not_ge htT,le_rfl⟩
      exact ((hc.2 i hi4).le).trans (by norm_num)
  have hend : (4 : ℝ) ∈ closure (Ico (3 : ℝ) 4) := by
    rw [closure_Ico (by norm_num : (3 : ℝ) ≠ 4)]
    norm_num
  intro t ht i hi
  by_cases ht3 : t ≤ 3
  · exact (hprefix t ⟨ht.1,ht3⟩ i hi).trans (by norm_num)
  · rcases eq_or_lt_of_le ht.2 with he | hl
    · subst t
      let C : Set ℝ := {u | G.x u i ≤ 1 / 500}
      have hC : IsClosed C := by
        apply isClosed_le _ continuous_const
        unfold PhysicalGlobalData.x mindActivity
        fun_prop
      exact closure_minimal (fun u hu ↦ hpre u hu i hi) hC hend
    · exact hpre t ⟨le_of_not_ge ht3,hl⟩ i hi

end
end MindFormal.OmissionTests.L84
