import MindFormal.Chapters.Ch20.OmissionTests.L84.CommonWindow
import MindFormal.Chapters.Ch20.OmissionTests.L84.StoppingBounds

set_option linter.style.header false

/-! Actual targets during the remainder of the common instruction.
The proposed enclosure is improved below and closed in a separate proof;
no target or quiet state is supplied to the completed construction. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

theorem common_tail_targets (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift)
    (hstart : G.state 0 = omissionStart)
    (B : Fin 6 → Fin 6 → ℝ) (hB : ∀ i j, |B i j| ≤ 10000)
    (hcol : ∀ i, B i 4 = 0)
    (hB3 : ∀ i j, |mindRelation (G.state 3) i j - B i j| ≤ 1 / 100)
    {t b : ℝ} (hTt : 3 + instructionWindow ≤ t) (hb : b ≤ 1 / 10 ^ 60)
    (hinput : ∀ u ∈ Icc (3 : ℝ) t, G.input u = instructionOnly (u - 3))
    (hnoise : ∀ u ∈ Icc (0 : ℝ) t, ∀ j, |G.driver u.toNNReal j| ≤ b)
    (hW : ∀ u ∈ Icc (3 + instructionWindow) t, ∀ i j,
      |mindRelation (G.state u) i j - B i j| ≤ 1)
    (hsmall : ∀ u ∈ Icc (3 + instructionWindow) t, ∀ i : Fin 6,
      i ≠ 4 → G.x u i ≤ 1 / 100000) :
    (∀ u ∈ Icc (3 : ℝ) t, ∀ i : Fin 6, i ≠ 4 → G.target i u = 0) ∧
    (∀ u ∈ Icc (3 + instructionTail) t, G.target 4 u = 0) := by
  have hb0 : b ≤ 1 / 1000000 := by norm_num at hb ⊢; linarith
  have hphys := omission_activity_trace_box hν hlam noise G hdata hstart
    (fun u hu i ↦ (hnoise u hu _).trans hb0)
  have hinit := common_window_targets hν hlam noise G hdata B hB hB3 hb
    (fun u hu ↦ hphys u ⟨by linarith [hu.1],hu.2.trans hTt⟩)
    (fun u hu ↦ hinput u ⟨hu.1,hu.2.trans hTt⟩)
    (fun u hu j ↦ hnoise u ⟨hu.1,hu.2.trans hTt⟩ j)
  have hrows (u : ℝ) (hu : u ∈ Icc (3 + instructionWindow) t) :
      (∀ i j, |mindRelation (G.state u) i j| ≤ 10001) ∧
      (∀ i, mindRelation (G.state u) i 4 ≤ 1) := by
    constructor
    · intro i j
      have ha := abs_add_le (mindRelation (G.state u) i j - B i j) (B i j)
      rw [sub_add_cancel] at ha
      linarith [hW u hu i j,hB i j]
    · intro i
      have hd := (abs_le.mp (hW u hu i 4)).2
      simpa only [hcol,sub_zero] using hd
  constructor
  · intro u hu i hi
    by_cases hp : u ≤ 3 + instructionWindow
    · exact hinit u ⟨hu.1,hp⟩ i hi
    · have huT : u ∈ Icc (3 + instructionWindow) t := ⟨le_of_not_ge hp,hu.2⟩
      have hu0 : u ∈ Icc (0 : ℝ) t := ⟨by linarith [hu.1],hu.2⟩
      unfold PhysicalGlobalData.target
      rw [hdata,hinput u hu]
      apply quench_quiet_target hν hlam noise _ (hrows u huT).1 (hrows u huT).2
        (hphys u hu0).1 (hphys u hu0).2 (hsmall u huT) _ _ (G.pulse_mem u) i
      simp [instructionOnly,hi]
  · intro u hu
    have huT : u ∈ Icc (3 + instructionWindow) t :=
      ⟨by linarith [instruction_tail_order.2.1,hu.1],hu.2⟩
    have hu3 : u ∈ Icc (3 : ℝ) t :=
      ⟨by linarith [instruction_tail_order.1,instruction_tail_order.2.1,hu.1],hu.2⟩
    have hu0 : u ∈ Icc (0 : ℝ) t := ⟨by linarith [hu3.1],hu.2⟩
    unfold PhysicalGlobalData.target
    rw [hdata,hinput u hu3]
    apply quench_quiet_target hν hlam noise _ (hrows u huT).1 (hrows u huT).2
      (hphys u hu0).1 (hphys u hu0).2 (hsmall u huT) _ _ (G.pulse_mem u) 4
    simpa only [instructionOnly,ite_true] using
      instruction_tail_load (show instructionTail ≤ u-3 by linarith [hu.1])

theorem common_quiet_activity (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift)
    {t b : ℝ} (hTt : 3 + instructionWindow ≤ t)
    (hνlarge : (10 ^ 60 : ℝ) ≤ (ν : ℝ))
    (hx3 : ∀ i, G.x 3 i ≤ 2)
    (hnoise : ∀ u ∈ Icc (0 : ℝ) t, ∀ j, |G.driver u.toNNReal j| ≤ b)
    (hquiet : ∀ u ∈ Icc (3 : ℝ) t, ∀ i : Fin 6, i ≠ 4 → G.target i u = 0) :
    ∀ i : Fin 6, i ≠ 4 → G.x t i ≤ 2 / 10 ^ 20+4*b := by
  have ht3 : 3 ≤ t := by linarith [instruction_window_positive]
  have hνeq : G.data.activity.ν = (ν : ℝ) := by
    rw [hdata]
    simp [exposureInstance,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]
  intro i hi
  have hr := (omission_activity_read_bounds G i (by norm_num) ht3
    (fun u hu ↦ hnoise u hu _) (fun u hu ↦ by
      rw [hquiet u hu i hi]; exact ⟨le_rfl,le_rfl⟩)).2
  rw [hνeq] at hr
  have hm := referenceActivity_start_mono (ν := (ν : ℝ)) (c := 0) (t := t-3) (hx3 i)
  have he : Real.exp (-(ν : ℝ)*(t-3)) ≤ 1/10^20 := by
    apply (Real.exp_le_exp.mpr (show -(ν : ℝ)*(t-3) ≤ -(ν : ℝ)*instructionWindow by
      have hn : 0 < (ν : ℝ) := by exact_mod_cast hν
      nlinarith)).trans
    exact instruction_window_exp_bound hνlarge
  simp only [referenceActivity,sub_zero,zero_add,neg_mul] at hm hr
  rw [neg_mul] at he
  linarith

end
end MindFormal.OmissionTests.L84
