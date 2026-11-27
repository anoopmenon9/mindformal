import MindFormal.Run.A876HistoryRepair.ClockWorld
import MindFormal.Equations.A876HistoryRepair.NativeClocks

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A876HistoryRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory RetellingSeparation
open scoped NNReal

/-- The moving native trace remains above its exponential decay from
the chosen start. Only its actual D4 equation and the reflected activity's
nonnegativity are used; the trace is never held fixed. -/
theorem clock_trace_lower (R : PhysicalGlobalData 2 2 Unit Unit)
    (hd : R.data = clockMind.drift) (hs : R.start.val = clockStartValue)
    (t : ℝ) (ht : 0 ≤ t) (i : Fin 2) :
    Real.exp (6-t) ≤ mindTrace (R.state t) i () := by
  let f := fun s : ℝ ↦ Real.exp s * mindTrace (R.state s) i ()
  have hc : Continuous f := by dsimp [f,mindTrace]; fun_prop
  have hder (s : ℝ) (hs0 : 0 ≤ s) :
      HasDerivWithinAt f (Real.exp s * mindActivity (R.state s) i) (Ici 0) s := by
    have hr := physicalGlobal_trace_derivative R s hs0 i ()
    rw [hd] at hr
    have hrate : clockMind.drift.rate () = 1 := by
      norm_num [clockMind,EquationInstance.drift,RationalMind.toInstance,clockData]
    rw [hrate,one_mul] at hr
    convert (Real.hasDerivAt_exp s).hasDerivWithinAt.mul hr using 1
    ring
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hc.continuousOn
    · intro s hs'
      have hs0 : 0 ≤ s := interior_subset hs'
      exact (hder s hs0).mono interior_subset
    · intro s _
      exact mul_nonneg (Real.exp_pos _).le ((R.realPath s).property.1 i)
  have hle : f 0 ≤ f t := hmono (by simp) ht ht
  have hr0 : mindTrace (R.state 0) i () = Real.exp 6 := by
    rw [physicalGlobal_state_zero,hs]
    rfl
  have he : Real.exp t * Real.exp (6-t) = Real.exp 6 := by
    rw [← Real.exp_add]
    congr 1
    ring
  dsimp only [f] at hle
  rw [Real.exp_zero,one_mul,hr0,← he] at hle
  exact (mul_le_mul_iff_right₀ (Real.exp_pos t)).mp hle

theorem clock_trace_plateau (R : PhysicalGlobalData 2 2 Unit Unit)
    (hd : R.data = clockMind.drift) (hs : R.start.val = clockStartValue)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 5) (i : Fin 2) :
    plateauPresence (mindTrace (R.state t) i) = 1 ∧
      canonicalPresenceGradient plateauPresence (mindTrace (R.state t) i) = 0 := by
  apply plateauPresence_on_plateau
  have hl := clock_trace_lower R hd hs t ht.1 i
  have he : 1 ≤ Real.exp (6-t) := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show 0 ≤ 6-t by linarith [ht.2])
  exact he.trans hl

/-- The two IV/V qualification sets coincide on every physical path of
this admitted member. Awareness is retained and discharged by x≥0. -/
theorem clock_qualification (R : PhysicalGlobalData 2 2 Unit Unit)
    (hr : R.reads = clockMind.reads) (t : ℝ) (i : Fin 2) :
    (0 ≤ R.reads.guards true (R.realPath t) i ↔
      0 ≤ R.reads.guards false (R.realPath t) i) := by
  rw [hr]
  have hc := clock_reads (physicalReadState i (R.realPath t))
  have hx := (R.realPath t).property.1 i
  have ha : clockMind.reads.awarenessBar = 0 := by
    norm_num [clockMind,RationalMind.toInstance,clockData]
  have hb : clockMind.reads.attentionBar = clockMind.reads.actionBar := rfl
  have ho : clockMind.reads.outputs i = true := rfl
  simp [PhysicalNativeReads.guards,ha,hb,ho,hc.1,hc.2,hx]

theorem clock_scores (R : PhysicalGlobalData 2 2 Unit Unit)
    (hr : R.reads = clockMind.reads) :
    (fun t ↦ R.reads.scores true (R.realPath t)) =
      (fun t ↦ R.reads.scores false (R.realPath t)) := by
  funext t i
  rw [hr]
  exact (clock_reads (physicalReadState i (R.realPath t))).1.trans
    (clock_reads (physicalReadState i (R.realPath t))).2.symm

theorem clock_native_events_equal (R : PhysicalGlobalData 2 2 Unit Unit)
    (hr : R.reads = clockMind.reads) (hp : R.pause = clockMind.pause) (H : ℝ) :
    ∀ k, ((R.native H true).search k).event = ((R.native H false).search k).event := by
  have hs := clock_scores R hr
  have hp' : R.pause true = R.pause false := by rw [hp]; rfl
  exact native_schedule_qualification_compare (R.native H true) (R.native H false)
    hs hp' (clock_qualification R hr)

variable {Ω : Type*} [MeasurableSpace Ω]

theorem clock_run_fields (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (bit : Ω → Bool) (hm : Measurable[G.filtration 0] bit) :
    ∀ᵐ ω ∂G.μ,
      (∀ t, (clockRun G hG bit hm ω).driver t = (clockConstant.noise G).driver.path t ω) ∧
      ∀ t h, (clockRun G hG bit hm ω).read t h = clockWorldRead (bit ω) t h := by
  filter_upwards [physicalBrownian_global_identification
    (clockRunData G hG bit hm).toPhysicalNoiseData] with ω hω
  exact ⟨hω.1,hω.2.1⟩

end
end MindFormal.A876HistoryRepair
