import MindFormal.Example.A595Carried.OmissionBox
import MindFormal.Run.A595Carried.ClosedComparison

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N : ℕ} (P : Parameters) (D : Display N)

def referenceL : ℝ := fullBoxLipschitz (reference P D).data (reference P D).regular 1 2

theorem referenceL_nonneg : 0 ≤ referenceL P D := NNReal.coe_nonneg _

theorem noisy_ceiling (G : PhysicalGlobalData N 1 Unit Unit) (H : ℝ≥0)
    (hd : G.data = (reference P D).data) (h0 : G.state 0 = 0) {b : ℝ}
    (hn : ∀ t ∈ Icc (0 : ℝ) H, ‖G.driver t.toNNReal‖ ≤ b)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (i : Fin N) :
    mindActivity (G.state t) i ≤ 1-P.m^2+2*b := by
  have h := (abs_le.mp (G.activity_near_targetConv i
    (fun s hs ↦ (norm_le_pi_norm (G.driver s.toNNReal) (.inr (.inl i))).trans
      (hn s hs)) t ht)).2
  have hc := G.targetConv_le i ht.1
  rw [h0,hd] at hc
  change G.targetConv i t ≤ max 0 (1-P.m^2) at hc
  rw [max_eq_right (by nlinarith [P.m_pos,P.m_lt_one] : 0 ≤ 1-P.m^2)] at hc
  linarith

theorem noisy_clocks (G : PhysicalGlobalData N 1 Unit Unit) (H : ℝ≥0)
    (hd : G.data = (reference P D).data) (hreads : G.reads = (mind N P 1).reads)
    (h0 : G.state 0 = 0) {b : ℝ} (hb : b ≤ 1 / 4)
    (hn : ∀ t ∈ Icc (0 : ℝ) H, ‖G.driver t.toNNReal‖ ≤ b) (c : Bool) (k : ℕ) :
    (((G.native H c).search k).event)=none := by
  apply native_schedule_quiet (G.native H c)
  intro t ht _ i
  have hx := noisy_ceiling P D G H hd h0 hn ht i
  change G.reads.guards c (G.realPath t) i < 0
  rw [hreads]
  cases c
  · rw [action_guard]
    change mindActivity (G.state t) i-3 < 0
    nlinarith [sq_nonneg P.m]
  · rw [focus_guard]
    apply lt_of_le_of_lt (min_le_right _ _)
    change mindActivity (G.state t) i-2 < 0
    nlinarith [sq_nonneg P.m]

/-- All coordinates and both writers are compared with the native
zero-start reference on one complete history. Activity reflection stays in
the comparison; signed relation/value coordinates have no invented floor. -/
theorem full_corridor (G : PhysicalGlobalData N 1 Unit Unit) (H : ℝ≥0)
    (hd : G.data = (reference P D).data) (hreads : G.reads = (mind N P 1).reads)
    (h0 : G.state 0 = 0) (hi : ∀ t ∈ Icc (0 : ℝ) H, G.input t = D.input t)
    (hbox : ∀ t ∈ Icc (0 : ℝ) H, ‖(reference P D).state t‖ ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) (hble : b ≤ 1 / 4)
    (hn : ∀ t ∈ Icc (0 : ℝ) H, ‖G.driver t.toNNReal‖ ≤ b)
    (hclose : 2 * b * Real.exp (2 * referenceL P D * H) < 1) :
    (∀ c k,(((G.native H c).search k).event)=none) ∧
      ∀ t ∈ Icc (0 : ℝ) H,‖G.state t-(reference P D).state t‖ ≤
        2*b*Real.exp (2*referenceL P D*H) := by
  have hclock := noisy_clocks P D G H hd hreads h0 hble hn
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) : G.pulse t=0 := by
    funext i
    rw [physicalGlobal_native_focus_field G H t ht i]
    exact congrFun (native_schedule_quiet_pulse (G.native H true) (hclock true) t) i
  refine ⟨hclock,?_⟩
  have hc := global_closed_comparison G (reference P D)
    (h0.trans (reference_initial P D).symm) rfl H (referenceL_nonneg P D) hb
    (by norm_num : (0 : ℝ) < 1) (clearance := 1) (L := referenceL P D) ?_ hn hclose
  · exact fun t ht ↦ (hc t ht).1
  · intro t ht he
    have hgbox : ‖G.state t‖ ≤ 2 := by
      have hh := norm_le_norm_sub_add (G.state t) ((reference P D).state t)
      linarith [hbox t ht]
    have hu : ‖D.input t‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      intro i
      rw [Real.norm_eq_abs,abs_of_nonneg (D.bounds t i).1]
      exact (D.bounds t i).2
    rw [hd,hi t ht,hp t ht,reference_input P D ht.1,reference_pulse P D t ht.1]
    have hh := physicalDrift_box_difference (reference P D).data (reference P D).regular
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2)
      (D.input t) 0 (D.input t) 0 (G.state t) ((reference P D).state t)
      hu (by simp) hgbox hu (by simp) ((hbox t ht).trans (by norm_num))
      (fun i ↦ (D.bounds t i).1) (fun i ↦ (D.bounds t i).1)
      (by intro i; simp) (by intro i; simp)
      (G.realPath t).property.2 ((reference P D).realPath t).property.2
    simpa only [sub_self,norm_zero,zero_add,referenceL] using hh

end
end MindFormal.A595Carried.Omission
