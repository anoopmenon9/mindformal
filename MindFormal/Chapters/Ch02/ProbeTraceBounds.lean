import MindFormal.Chapters.Ch02.ProbeFocusWindow
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter Topology

theorem expConv_add_zero {ν t : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 t) (hg : IntervalIntegrable g volume 0 t) :
    expConv ν 0 (fun s ↦ f s+g s) t=expConv ν 0 f t+expConv ν 0 g t := by
  have hk : Continuous (fun s ↦ Real.exp (-ν*(t-s))) := by fun_prop
  have he : (∫ s in (0 : ℝ)..t, Real.exp (-ν*(t-s))*(f s+g s))=
      (∫ s in (0 : ℝ)..t, Real.exp (-ν*(t-s))*f s)+
      ∫ s in (0 : ℝ)..t, Real.exp (-ν*(t-s))*g s := by
    simp_rw [mul_add]
    exact intervalIntegral.integral_add (hf.continuousOn_mul hk.continuousOn)
      (hg.continuousOn_mul hk.continuousOn)
  rw [expConv_eq,expConv_eq,expConv_eq,he]
  ring

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- An unselected probe's actual D4 trace is bounded by its exact unboosted
kernel, with the initial trace, target and own-driver errors charged. -/
theorem probe_unfocused_trace_upper (G : PhysicalGlobalData N n T Λ)
    (probe : Fin N) (l : Λ) {H R A lag d e0 er0 dT bx : ℝ}
    (hR : R ∈ Icc 0 H) (hl : 0 < G.data.rate l)
    (hlag : 0 ≤ lag) (hd : 0 ≤ d) (he0 : 0 ≤ e0) (her0 : 0 ≤ er0) (hdT : 0 ≤ dT)
    (hstart : mindActivity (G.state 0) probe ≤ e0)
    (htrace : mindTrace (G.state 0) probe l ≤ er0)
    (hnoise : ∀ s ∈ Icc 0 H, |G.driver s.toNNReal (.inr (.inl probe))| ≤ bx)
    (htarget : ∀ s ∈ Icc 0 H, G.pulse s probe=0 →
      G.target probe s-studyPulse A lag d s ≤ dT)
    (hn : ∀ j u, ((G.native H true).search j).event ≠ some (u,probe)) :
    mindTrace (G.state R) probe l ≤
      A*probeKernel G.data.activity.ν (G.data.rate l) (R-lag) d+er0+e0+dT+2*bx := by
  have hbx : 0 ≤ bx := (abs_nonneg _).trans (hnoise 0 ⟨le_rfl,hR.1.trans hR.2⟩)
  have hx (t : ℝ) (ht : t ∈ Icc 0 R) := physical_activity_upper G probe
    (studyPulse A lag d) ht.1 (ht.2.trans hR.2) he0 hdT hstart hnoise
    (studyPulse_integrable A lag d 0 t) (by
      filter_upwards [] with s hs
      apply htarget s ⟨hs.1.le,hs.2.trans (ht.2.trans hR.2)⟩
      rw [physicalGlobal_native_focus_field G H s ⟨hs.1.le,hs.2.trans (ht.2.trans hR.2)⟩ probe]
      exact native_pulse_of_no_selection _ probe hn s)
  have hc := (expConv_integral (ν := G.data.activity.ν) (x₀ := 0) hR.1
    (studyPulse_integrable A lag d 0 R)).1.continuousOn
  have hxc : Continuous (fun t ↦ mindActivity (G.state t) probe) :=
    (continuous_apply _).comp G.state.continuous
  have hi := expConv_upper_error (x := mindTrace (G.state 0) probe l) (y := 0)
    hl hR.1 her0 (by positivity : 0 ≤ e0+dT+2*bx)
    (hxc.intervalIntegrable 0 R)
    hc.intervalIntegrable (by simpa using htrace) (by
      intro s hs
      have hh := hx s ⟨hs.1.le,hs.2.le⟩
      linarith)
  rw [actual_trace_expConv G probe l hR.1,probe_rectangle_trace G.data.activity.ν_pos hlag hd hR.1] at *
  linarith

/-- A native focus supplies a full additional rectangular normalized target.
The lower D4 bound uses that actual pulse, including its random first time;
it does not posit a boosted trace as a premise. -/
theorem probe_focused_trace_lower (G : PhysicalGlobalData N n T Λ)
    (probe : Fin N) (l : Λ) {H R A B lag d f dT bx : ℝ} {k : ℕ}
    (hR : R ∈ Icc 0 H) (hl : 0 < G.data.rate l) (hlag : 0 ≤ lag) (hd : 0 ≤ d)
    (hB : 0 ≤ B) (hdT : 0 ≤ dT)
    (he : ((G.native H true).search k).event=some (f,probe))
    (hnoise : ∀ s ∈ Icc 0 H, |G.driver s.toNNReal (.inr (.inl probe))| ≤ bx)
    (htarget : ∀ s ∈ Icc 0 H,
      studyPulse A lag d s+B*G.pulse s probe-G.target probe s ≤ dT) :
    A*probeKernel G.data.activity.ν (G.data.rate l) (R-lag) d+
      B*probeKernel G.data.activity.ν (G.data.rate l) (R-f) (G.pause true)-dT-2*bx ≤
      mindTrace (G.state R) probe l := by
  have hf0 := native_event_time_lower (G.native H true) k f probe he
  have hf : 0 ≤ f := (mul_nonneg (Nat.cast_nonneg k) (G.pause_pos true).le).trans hf0
  have hbx : 0 ≤ bx := (abs_nonneg _).trans (hnoise 0 ⟨le_rfl,hR.1.trans hR.2⟩)
  let ref : ℝ → ℝ := fun s ↦ studyPulse A lag d s+studyPulse B f (G.pause true) s
  have hri (a b : ℝ) : IntervalIntegrable ref volume a b :=
    (studyPulse_integrable A lag d a b).add (studyPulse_integrable B f (G.pause true) a b)
  have hx (t : ℝ) (ht : t ∈ Icc 0 R) := probe_activity_lower G probe ref ht.1
    (ht.2.trans hR.2) hdT (hri 0 t) hnoise (by
      filter_upwards [volume.ae_ne (f+G.pause true)] with s hsne hs
      have hsH : s ∈ Icc 0 H := ⟨hs.1.le,hs.2.trans (ht.2.trans hR.2)⟩
      have hp : studyPulse B f (G.pause true) s ≤ B*G.pulse s probe := by
        by_cases hmem : s ∈ Ioc f (f+G.pause true)
        · have hpulse := native_pulse_on_selected (G.native H true) he
            (t := s) ⟨hmem.1.le,lt_of_le_of_ne hmem.2 hsne⟩
          rw [physicalGlobal_native_focus_field G H s hsH probe,hpulse]
          simp only [studyPulse,indicator_of_mem hmem,mul_one]
          exact le_rfl
        · rw [studyPulse,indicator_of_notMem hmem]
          have hq := G.pulse_mem s probe
          simp only [mem_insert_iff,mem_singleton_iff] at hq
          rcases hq with hq | hq <;> rw [hq] <;> positivity
      have hb := htarget s hsH
      change studyPulse A lag d s+studyPulse B f (G.pause true) s-G.target probe s ≤ dT
      linarith)
  have hc := (expConv_integral (ν := G.data.activity.ν) (x₀ := 0) hR.1
    (hri 0 R)).1.continuousOn
  have hxc : Continuous (fun t ↦ mindActivity (G.state t) probe) :=
    (continuous_apply _).comp G.state.continuous
  have hr0 : 0 ≤ mindTrace (G.state 0) probe l := (G.realPath 0).property.2 probe l
  have hi := expConv_upper_error (x := 0) (y := mindTrace (G.state 0) probe l)
    hl hR.1 (le_refl (0 : ℝ)) (by positivity : 0 ≤ dT+2*bx)
    hc.intervalIntegrable (hxc.intervalIntegrable 0 R)
    (by linarith) (by intro s hs; have hh := hx s ⟨hs.1.le,hs.2.le⟩; linarith)
  have heq : expConv (G.data.rate l) 0 (expConv G.data.activity.ν 0 ref) R=
      A*probeKernel G.data.activity.ν (G.data.rate l) (R-lag) d+
      B*probeKernel G.data.activity.ν (G.data.rate l) (R-f) (G.pause true) := by
    have heq' : ∀ s, s ∈ Icc 0 R → expConv G.data.activity.ν 0 ref s=
        expConv G.data.activity.ν 0 (studyPulse A lag d) s+
          expConv G.data.activity.ν 0 (studyPulse B f (G.pause true)) s := by
      intro s _
      exact expConv_add_zero (studyPulse_integrable A lag d 0 s)
        (studyPulse_integrable B f (G.pause true) 0 s)
    rw [expConv_eq]
    have heqI := intervalIntegral.integral_congr (a := 0) (b := R) (μ := volume)
      (fun s hs ↦ congrArg (fun z ↦ Real.exp (-G.data.rate l*(R-s))*z)
        (heq' s (by rwa [uIcc_of_le hR.1] at hs)))
    rw [heqI,← expConv_eq]
    rw [expConv_add_zero
      (by exact ((expConv_integral (ν := G.data.activity.ν) (x₀ := 0) hR.1
        (studyPulse_integrable A lag d 0 R)).1.continuousOn).intervalIntegrable)
      (by exact ((expConv_integral (ν := G.data.activity.ν) (x₀ := 0) hR.1
        (studyPulse_integrable B f (G.pause true) 0 R)).1.continuousOn).intervalIntegrable)]
    rw [probe_rectangle_trace G.data.activity.ν_pos hlag hd hR.1,
      probe_rectangle_trace G.data.activity.ν_pos hf (G.pause_pos true).le hR.1]
  rw [heq,← actual_trace_expConv G probe l hR.1] at hi
  linarith

end
end MindFormal
