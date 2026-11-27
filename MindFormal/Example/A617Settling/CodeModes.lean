import MindFormal.Example.A617Settling.ResidualPath
import MindFormal.Run.A617Settling.DecodedRecords
import MindFormal.Tools.A617Settling.IntegratedModes
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! Converging native time codes give the original ST7 inputs and IV
pulses in time integral, retaining arbitrary entering bits and pulses. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def clockPause (c : Bool) : ℝ := if c then 1 else 2
theorem clockPause_pos (c : Bool) : 0 < clockPause c := by cases c <;> norm_num [clockPause]

def codeHistories {A : Type*} (H : ℝ) {L : ℕ} (e : (A × Bool) → Fin L → ℝ)
    (he : ∀ c, ValidTimes H (clockPause c.2) (e c)) :
    FiniteClocks.Histories (A × Bool) (fun _ ↦ 1) :=
  decodedRecords H (fun c ↦ clockPause c.2) (fun c ↦ clockPause_pos c.2) e he

variable {A : Type} [Fintype A]
variable {Ω : Type*} [MeasurableSpace Ω]

theorem segment_input_read (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℝ≥0) (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A)
    (h : FiniteClocks.Histories (A × Bool) (fun _ ↦ 1)) (a : A) {t : ℝ} (ht : 0 ≤ t) :
    (residualSegment ε hε G complete H s w).input h a t =
      fun _ : Fin 1 ↦ A595Continuing.received
        (A595Continuing.advanceBits s.2 (fun b ↦ actionPast t (h (b,false)).val)) a := by
  rw [ResidualGroupData.input,physical_group_input,max_eq_left ht]
  rfl

theorem segment_input_norm (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℝ≥0) (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A)
    (h : FiniteClocks.Histories (A × Bool) (fun _ ↦ 1)) (a : A) (t : ℝ) :
    ‖(residualSegment ε hε G complete H s w).input h a t‖ ≤ (5/2 : ℝ) := by
  change ‖fun _ : Fin 1 ↦ A595Continuing.received _ a‖ ≤ _
  rw [pi_norm_const,Real.norm_of_nonneg
    ((by norm_num : (0 : ℝ) ≤ 1).trans (A595Continuing.received_bounds _ a).1)]
  exact (A595Continuing.received_bounds _ a).2

theorem segment_input_nonneg (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℝ≥0) (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A)
    (h : FiniteClocks.Histories (A × Bool) (fun _ ↦ 1)) (a : A) (t : ℝ) :
    0 ≤ (residualSegment ε hε G complete H s w).input h a t := by
  intro i
  exact (by norm_num : (0 : ℝ) ≤ 1).trans (A595Continuing.received_bounds _ a).1

set_option maxHeartbeats 800000 in
-- Both clocks and all ST7 senders are compared on a single finite interval.
theorem code_modes_integral (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℝ≥0) (s : ℕ → A595Continuing.GroupState A) (s₀ : A595Continuing.GroupState A)
    (hs : Tendsto s atTop (𝓝 s₀)) (w : A595Continuing.GroupSource A) {L : ℕ}
    (e : ℕ → (A × Bool) → Fin L → ℝ) (z : (A × Bool) → Fin L → ℝ)
    (he : ∀ n c, ValidTimes H (clockPause c.2) (e n c))
    (hz : ∀ c, ValidTimes H (clockPause c.2) (z c))
    (hl : Tendsto e atTop (𝓝 z)) (a : A) :
    let u := fun n ↦ (residualSegment ε hε G complete H (s n) w).input
      (codeHistories H (e n) (he n)) a
    let q := fun n ↦ (residualSegment ε hε G complete H (s n) w).pulse
      (codeHistories H (e n) (he n)) a
    let v := (residualSegment ε hε G complete H s₀ w).input (codeHistories H z hz) a
    let r := (residualSegment ε hε G complete H s₀ w).pulse (codeHistories H z hz) a
    (∀ n, IntervalIntegrable (fun t ↦ ‖u n t-v t‖+‖q n t-r t‖) volume 0 H) ∧
    Tendsto (fun n ↦ ∫ t in (0 : ℝ)..(H : ℝ), (‖u n t-v t‖+‖q n t-r t‖))
      atTop (𝓝 0) := by
  intro u q v r
  have hbits : ∀ᶠ n in atTop, (s n).2 = s₀.2 :=
    (continuous_snd.tendsto s₀ |>.comp hs).eventually (isOpen_discrete {s₀.2} |>.mem_nhds
      (mem_singleton s₀.2))
  have hpulse : Tendsto (fun n ↦ ((s n).1 a).2.1) atTop (𝓝 (s₀.1 a).2.1) :=
    (show Continuous (fun z : A595Continuing.GroupState A ↦ (z.1 a).2.1) by
      fun_prop).tendsto s₀ |>.comp hs
  have hbefore (c : A × Bool) := (continuous_apply c).tendsto z |>.comp hl
  have havoid := time_codes_ae_avoid z (fun c ↦ clockPause c.2)
  have ha : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) H),
      ∀ᶠ n in atTop, u n t = v t ∧ q n t = r t := by
    filter_upwards [ae_restrict_of_ae havoid,
      ae_restrict_of_ae (volume.ae_ne ((s₀.1 a).2.1 0 : ℝ)),
      ae_restrict_mem measurableSet_Ioc] with t ht hrt htH
    have hcount (b : A) := timedHistory_past_eventually (fun n ↦ e n (b,false))
      (z (b,false)) (hbefore (b,false)) t htH.2 (fun k ↦ (ht (b,false) k).1)
    have hq := timedHistory_residualPulse_eventually (fun n ↦ e n (a,true))
      (z (a,true)) (hbefore (a,true)) (fun n ↦ ((s n).1 a).2.1)
      (s₀.1 a).2.1 hpulse 1 t htH.2 (by simpa [clockPause] using ht (a,true)) hrt.symm
    filter_upwards [hbits,Filter.eventually_all.mpr hcount,hq] with n hn hc hq
    constructor
    · change (residualSegment ε hε G complete H (s n) w).input
          (codeHistories H (e n) (he n)) a t =
        (residualSegment ε hε G complete H s₀ w).input (codeHistories H z hz) a t
      rw [segment_input_read ε hε G complete H (s n) w _ a htH.1.le,
        segment_input_read ε hε G complete H s₀ w _ a htH.1.le]
      rw [hn]
      have hb : A595Continuing.advanceBits s₀.2
          (fun b ↦ actionPast t (codeHistories H (e n) (he n) (b,false)).val) =
          A595Continuing.advanceBits s₀.2
          (fun b ↦ actionPast t (codeHistories H z hz (b,false)).val) := by
        funext b
        simp only [A595Continuing.advanceBits,codeHistories,decodedRecords,hc b]
      rw [hb]
    · exact hq
  have hqn (f : Fin 1 → ℝ) (hb : ∀ i, f i ∈ ({0,1} : Set ℝ)) : ‖f‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rcases hb i with hi | hi
    · rw [hi]; norm_num
    · simp only [mem_singleton_iff] at hi
      rw [hi]; norm_num
  apply integrated_modes_tendsto_zero H.coe_nonneg u q v r
    (fun n ↦ ((residualSegment ε hε G complete H (s n) w).equations.single
      (codeHistories H (e n) (he n)) a).world.measurable _
        (codeHistories H (e n) (he n) (a,false)).property)
    (fun n ↦ residual_group_pulse_measurable _ _ a)
    (((residualSegment ε hε G complete H s₀ w).equations.single
      (codeHistories H z hz) a).world.measurable _ (codeHistories H z hz (a,false)).property)
    (residual_group_pulse_measurable _ _ a)
    (fun n t _ ↦ segment_input_norm ε hε G complete H (s n) w _ a t)
    (fun t _ ↦ segment_input_norm ε hε G complete H s₀ w _ a t)
    (fun n t _ ↦ hqn _ (fun i ↦ residualPulse_binary _ _ _ t i))
    (fun t _ ↦ hqn _ (fun i ↦ residualPulse_binary _ _ _ t i)) ha

end
end MindFormal.A617Settling
