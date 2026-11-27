import MindFormal.Run.OwnBox
import MindFormal.Run.OwnConditionalExcursion
import MindFormal.Chapters.Ch06.ResponsiveConsequences.Probability
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- SR10: the complete coefficient box closes on the original responsive
history. The additional coordinate allowance is local to that same box. -/
theorem box_coordinate_tail (E : StateExperiment Ω N n T Λ J)
    {H : ℝ≥0} (hH : H ≤ E.horizon) (hpos : 0 < H) (B : OwnBox E H)
    (c : CoordinateIndex (Fin N) n T Λ) {d : ℝ} (hd : 0 < d)
    (hload : B.loading c ≠ 0) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1-B.errorProbability ≤ E.ground.μ.real good ∧
      (∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0 : ℝ) H,
          InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv
            ((E.supportHistory ω).state t) ∧
          ∀ k, |(E.supportHistory ω).driver t.toNNReal k| < B.allowance k) ∧
      E.ground.μ.real {ω | ω ∈ good ∧ ∃ t ∈ Icc (0 : ℝ) H,
        d ≤ |(E.supportHistory ω).driver t.toNNReal c|} ≤
        2*Real.exp (-d^2/(2*(B.loading c^2*H))) := by
  let : IsProbabilityMeasure E.ground.μ := E.ground.probability
  obtain ⟨good,hm,hs,hp,hg⟩ := B.event hH
  refine ⟨good,hm,hs,hp,hg,?_⟩
  have hτ : IsStoppingTime E.ground.filtration (fun _ : Ω ↦ (0 : WithTop ℝ≥0)) :=
    isStoppingTime_const _ 0
  have hσ : IsStoppingTime E.ground.filtration (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) := by
    intro t; simp
  have hb := E.ownDuration_exp_bound c hτ hσ H
    (A := univ) MeasurableSet.univ hd (G := B.loading c) (by positivity)
  simp only [probReal_univ,mul_one] at hb
  apply (measureReal_mono (μ := E.ground.μ) ?_).trans hb
  rintro ω ⟨hω,t,ht,he⟩
  refine ⟨mem_univ _,?_,?_⟩
  · refine ⟨t.toNNReal,(Real.toNNReal_le_iff_le_coe.mpr ht.2).trans hH,?_⟩
    have hz : E.ownPath 0 ω c = 0 := by
      rw [← E.own_driver_eq (hg ω hω).1]
      exact congrFun (E.supportHistory ω).driver_zero c
    have hst : stoppedProcess (fun t ω ↦ E.ownPath t ω c)
        (fun _ : Ω ↦ (0 : WithTop ℝ≥0)+H) t.toNNReal ω = E.ownPath t.toNNReal ω c := by
      simp only [zero_add,stoppedProcess]
      rw [min_eq_left (by exact_mod_cast Real.toNNReal_le_iff_le_coe.mpr ht.2)]
      rw [WithTop.untopA_eq_untop WithTop.coe_ne_top]
      rfl
    have hs0 : stoppedProcess (fun t ω ↦ E.ownPath t ω c)
        (fun _ : Ω ↦ (0 : WithTop ℝ≥0)) t.toNNReal ω = 0 := by
      change stoppedProcess _ (fun _ : Ω ↦ (⊥ : WithTop ℝ≥0)) _ _ = _
      rw [stoppedProcess_const_bot]
      exact hz
    simp only [stoppedProcess_const_top]
    rw [hst,hs0,sub_zero,← E.own_driver_eq (hg ω hω).1]
    exact he
  · exact Eventually.of_forall fun s htime ↦ by
      have hsH : s ≤ H := WithTop.coe_le_coe.mp (by simpa only [zero_add] using htime.2.1)
      exact B.loading_cap _ (B.start_mem ω (hs hω)) _
        ((E.supportHistory ω).realPath s).property
        ((hg ω hω).2 s ⟨s.coe_nonneg,by exact_mod_cast hsH⟩).1
        _ _ ((E.supportHistory ω).input_nonneg s)
        (B.input_mem (hg ω hω).1 (hs hω) ⟨s.coe_nonneg,by exact_mod_cast hsH⟩)
        ((E.supportHistory ω).pulse_mem s) c

/-- Deterministic target envelopes are tested on complete coefficients and
every available input/native mode, not on a branch selected in advance. -/
theorem box_target_comparison (E : StateExperiment Ω N n T Λ J)
    {H : ℝ≥0} (B : OwnBox E H) {good : Set Ω}
    (hs : good ⊆ B.stream)
    (hg : ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
      ∀ t ∈ Icc (0 : ℝ) H, InCorridorBox (E.start.state ω).val
        B.X B.Xr B.ρW B.ρv ((E.supportHistory ω).state t))
    (i : Fin N) (lo hi : ℝ → ℝ) (x0 : ℝ)
    (start : ∀ s0 ∈ B.starts, mindActivity s0.val i = x0)
    (hint : ∀ t ∈ Icc (0 : ℝ) H,
      IntervalIntegrable lo volume 0 t ∧ IntervalIntegrable hi volume 0 t)
    (bounds : ∀ t ∈ Icc (0 : ℝ) H, ∀ s0 ∈ B.starts, ∀ s,
      PhysicalMindState s → InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s →
      ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ B.inputs →
      (∀ j, q j ∈ ({0,1} : Set ℝ)) →
      lo t ≤ normalizedTarget E.mind.drift.activity.σ E.mind.drift.activity.g
        (assembledInputs E.mind.drift u q s) i ∧
      normalizedTarget E.mind.drift.activity.σ E.mind.drift.activity.g
        (assembledInputs E.mind.drift u q s) i ≤ hi t) :
    ∀ ω ∈ good, ∀ t ∈ Icc (0 : ℝ) H,
      expConv E.mind.drift.activity.ν x0 lo t ≤ (E.supportHistory ω).targetConv i t ∧
      (E.supportHistory ω).targetConv i t ≤ expConv E.mind.drift.activity.ν x0 hi t := by
  intro ω hω t ht
  let G := E.supportHistory ω
  have hx : mindActivity (G.state 0) i = x0 := by
    rw [physicalGlobal_state_zero]
    exact start _ (B.start_mem ω (hs hω))
  have bt (s) (hst : s ∈ Icc (0 : ℝ) t) : lo s ≤ G.target i s ∧ G.target i s ≤ hi s :=
    bounds s ⟨hst.1,hst.2.trans ht.2⟩ _ (B.start_mem ω (hs hω)) _
      (G.realPath s).property ((hg ω hω).2 s ⟨hst.1,hst.2.trans ht.2⟩)
      _ _ (G.input_nonneg s) (B.input_mem (hg ω hω).1 (hs hω) ⟨hst.1,hst.2.trans ht.2⟩)
      (G.pulse_mem s)
  change expConv _ x0 lo t ≤ expConv _ (mindActivity (G.state 0) i) (G.target i) t ∧
    expConv _ (mindActivity (G.state 0) i) (G.target i) t ≤ expConv _ x0 hi t
  rw [hx]
  exact ⟨expConv_mono E.mind.drift.activity.ν_pos ht.1 le_rfl
      (hint t ht).1 (G.target_integrable i ht.1) (fun s hs ↦ (bt s hs).1),
    expConv_mono E.mind.drift.activity.ν_pos ht.1 le_rfl
      (G.target_integrable i ht.1) (hint t ht).2 (fun s hs ↦ (bt s hs).2)⟩

end
end MindFormal.ResponsiveConsequences
