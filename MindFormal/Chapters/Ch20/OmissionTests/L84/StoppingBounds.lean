import MindFormal.Chapters.Ch20.OmissionTests.L84.RestPool
import MindFormal.Chapters.Ch20.OmissionTests.L84.TailBillChoice

set_option linter.style.header false

/-! The unconditional physical activity/trace enclosure and the paid
entering state for the stopped tail. II and III remain live coordinates. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

theorem omission_activity_trace_box (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift)
    (hstart : G.state 0 = omissionStart) {H : ℝ}
    (hnoise : ∀ t ∈ Icc 0 H, ∀ i : Fin 6,
      |G.driver t.toNNReal (.inr (.inl i))| ≤ 1 / 1000000) :
    ∀ t ∈ Icc 0 H,
      (∀ i, 0 ≤ G.x t i ∧ G.x t i ≤ 2) ∧
      (∀ i, 0 ≤ mindTrace (G.state t) i () ∧ mindTrace (G.state t) i () ≤ 2) := by
  have hact (t : ℝ) (ht : t ∈ Icc 0 H) (i : Fin 6) : G.x t i ≤ 2 := by
    have hn := G.activity_near_targetConv i (fun s hs ↦ hnoise s hs i) t ht
    have hc := G.targetConv_le i ht.1
    have hinit : max (mindActivity (G.state 0) i) (1-G.data.activity.g) ≤ 1 := by
      rw [hstart,hdata]
      fin_cases i <;> norm_num [omissionStart,exposureState,mindActivity,exposureLevel,
        exposureInstance,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]
    change |G.x t i-G.targetConv i t| ≤ 2 * (1/1000000) at hn
    linarith [(abs_le.mp hn).2]
  have hr0 (i : Fin 6) (l : Unit) : mindTrace (G.state 0) i l ≤ 2 := by
    rw [hstart]
    fin_cases i <;> norm_num [omissionStart,exposureState,mindTrace,exposureLevel]
  intro t ht
  refine ⟨fun i ↦ ⟨(G.realPath t).property.1 i,hact t ht i⟩,fun i ↦ ⟨?_,?_⟩⟩
  · exact (G.realPath t).property.2 i ()
  · exact G.trace_le ht.1 le_rfl hr0
      (fun s hs i ↦ hact s ⟨hs.1,hs.2.trans ht.2⟩ i) i ()

theorem native_instruction_end_priced (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift)
    (hstart : G.state 0 = omissionStart) (hlamCap : (lam : ℝ) ≤ 10 ^ 15)
    (hνlarge : (10 ^ 60 : ℝ) ≤ (ν : ℝ)) {b : ℝ} (hb : b ≤ 1 / 1000000)
    (hinput : ∀ t ∈ Icc 0 instructionWindow, G.input t = instructionOnly t)
    (hnoise : ∀ t ∈ Icc 0 instructionWindow, ∀ j, |G.driver t.toNNReal j| ≤ b) :
    ∀ i : Fin 6, i ≠ 4 → G.x instructionWindow i ≤ 1 / 10 ^ 20 + 4*b := by
  have hq := native_instruction_quench hν hlam noise G hdata hstart hlamCap hinput
    (fun t ht j ↦ (hnoise t ht j).trans hb)
  intro i hi
  have hr := (omission_activity_read_bounds G i le_rfl instruction_window_positive.le
    (fun t ht ↦ hnoise t ht _)
    (fun t ht ↦ by rw [hq t ht i hi]; exact ⟨le_rfl,le_rfl⟩)).2
  have hx0 : G.x 0 i ≤ 1 := by
    change mindActivity (G.state 0) i ≤ 1
    rw [hstart]
    fin_cases i <;> norm_num [omissionStart,exposureState,mindActivity,exposureLevel]
  have hm := referenceActivity_start_mono (ν := (ν:ℝ)) (c := 0)
    (t := instructionWindow) hx0
  have hνeq : G.data.activity.ν = (ν:ℝ) := by
    rw [hdata]
    simp [exposureInstance,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]
  rw [hνeq] at hr
  have he := instruction_window_exp_bound hνlarge
  simp only [referenceActivity,sub_zero,zero_add,one_mul,neg_mul] at hm hr
  rw [neg_mul] at he
  linarith

theorem native_instruction_relation_end (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift)
    (hstart : G.state 0 = omissionStart) (hlamCap : (lam : ℝ) ≤ 10 ^ 15)
    {b : ℝ} (hb : b ≤ 1 / 1000000)
    (hinput : ∀ t ∈ Icc 0 instructionWindow, G.input t = instructionOnly t)
    (hnoise : ∀ t ∈ Icc 0 instructionWindow, ∀ j, |G.driver t.toNNReal j| ≤ b) :
    ∀ i j, |mindRelation (G.state instructionWindow) i j-mindRelation omissionStart i j| ≤
      (10 ^ 15 : ℝ) * instructionWindow + b := by
  have hbox := initial_instruction_box hν hlam noise G hdata hstart hlamCap hinput
    (fun t ht j ↦ (hnoise t ht j).trans hb)
  intro i j
  have hm := G.coord_bound (.inl (i,j)) rfl instruction_window_positive.le
    (K := 10 ^ 15) (fun t ht ↦ by
      rw [hdata,hinput t ⟨ht.1.le,ht.2.le⟩]
      exact initial_writer_bound hν hlam noise _ (hbox t ⟨ht.1.le,ht.2.le⟩)
        _ _ (instruction_only_bounds ht.1.le) (G.pulse_mem t) i j)
  have hn := hnoise instructionWindow ⟨instruction_window_positive.le,le_rfl⟩ (.inl (i,j))
  change |mindRelation (G.state instructionWindow) i j-mindRelation (G.state 0) i j| ≤ _ at hm
  rw [hstart] at hm
  linarith

end
end MindFormal.OmissionTests.L84
