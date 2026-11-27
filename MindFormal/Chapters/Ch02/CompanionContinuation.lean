import MindFormal.Chapters.Ch02.CompanionLearning
import MindFormal.Run.ComparisonCertificate
import MindFormal.Run.PhaseInputs
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.StateExperiment
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators Topology

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Training and test use the very same own-noise run. The trained light
value is identified with (16.2) within (16.4), and its subsequent complete
III movement and innovation increments are added, without resetting state. -/
theorem companion_continuation_event (E : StateExperiment Ω N n T Λ J)
    {Ht : ℝ≥0} (B : OwnBox E Ht) (hHt : Ht ≤ E.horizon)
    (light : Fin N) (b : Fin n) (a : T) (γ : Fin N → ℝ)
    {H e0 dv Lv : ℝ} {h h' R z : ℝ → ℝ}
    (hH : 0 ≤ H) (htrain : H ≤ Ht) (he0 : 0 ≤ e0) (hdv : 0 ≤ dv) (hLv : 0 ≤ Lv)
    (hh : ∀ t, HasDerivAt h (h' t) t) (hh' : Continuous h')
    (hR : IntervalIntegrable R volume 0 H) (hz : Continuous z)
    (hzEq : ∀ t ∈ Icc 0 H, z t = ∫ s in (0 : ℝ)..t,
      E.mind.drift.η b*h s*(R s+(∑ j, γ j^2)*(h' s-h s/E.mind.drift.τ a)*z s))
    (hstart : ∀ ω ∈ B.stream, ∀ i, |mindValue (E.start.state ω).val i b a| ≤ e0)
    (hrow : ∀ t ∈ Icc 0 H, ∀ i,
      ∑ j, |E.mind.drift.η b*h t*(h' t-h t/E.mind.drift.τ a)*γ i*γ j| ≤ Lv)
    (trainingInputs : ℝ → Set (Fin N → ℝ))
    (hTrainingInputs : ∀ ω ∈ B.stream, ∀ hist, ChronologicalHistory hist →
      ∀ t ∈ Icc 0 H, strictPastInput E.world.world t hist ω ∈ trainingInputs t)
    (hdefect : ∀ s0 ∈ B.starts, ∀ s,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s → ∀ t ∈ Icc 0 H,
      ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ B.inputs → u ∈ trainingInputs t →
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i,
      |assembledDrift E.mind.drift u q s (.inr (.inr (.inl (i,b,a))))-
        E.mind.drift.η b*h t*γ i*(R t+(h' t-h t/E.mind.drift.τ a)*
          ∑ j, γ j*mindValue s j b a)| ≤ dv) :
    let Ev := (e0+B.ϖv+H*dv)*Real.exp (Lv*H)
    z H = learnedFactor (E.mind.drift.η b) (E.mind.drift.τ a) h R H (∑ j, γ j^2) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1-B.errorProbability ≤ E.ground.μ.real good ∧ ∀ ω ∈ good,
      E.own.data.toPhysicalNoiseData.Good ω ∧
      (∀ t ∈ Icc (0 : ℝ) Ht,
        InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv
          ((E.supportHistory ω).state t) ∧
        ∀ c, |(E.supportHistory ω).driver t.toNNReal c| < B.allowance c) ∧
      (∀ t ∈ Icc 0 H, ∀ i,
        |mindValue ((E.supportHistory ω).state t) i b a-γ i*z t| ≤ Ev) ∧
      (∀ t ∈ Icc H (Ht : ℝ), ∀ i,
        |mindValue ((E.supportHistory ω).state t) i b a-γ i*z H| ≤
          Ev+B.Kv*(t-H)+2*B.ϖv) := by
  let Ev := (e0+B.ϖv+H*dv)*Real.exp (Lv*H)
  refine ⟨companion_linear_identification hH hh hh' hR hz hzEq, ?_⟩
  obtain ⟨good,hgm,hsub,hmass,hg⟩ := B.event hHt
  refine ⟨good,hgm,hsub,hmass,?_⟩
  intro ω hω
  let G := E.supportHistory ω
  have hs0 := B.start_mem ω (hsub hω)
  have hbox (t) (ht : t ∈ Icc (0 : ℝ) Ht) := ((hg ω hω).2 t ht).1
  have hnoise (t) (ht : t ∈ Icc (0 : ℝ) Ht) (c) := (((hg ω hω).2 t ht).2 c).le
  have httrain {t : ℝ} (ht : t ∈ Icc 0 H) : t ∈ Icc (0 : ℝ) Ht :=
    ⟨ht.1,ht.2.trans htrain⟩
  have hb : 0 ≤ B.ϖv := (B.allowance_pos (.inr (.inr (.inl (light,b,a))))).le.trans
    (B.allowance_v light b a)
  have hzero : G.state 0 = (E.start.state ω).val := physicalGlobal_state_zero G
  have hval := (companion_value_run G b a γ hH he0 hb hdv hLv hh hh' hR hz hzEq
    (by rw [hzero]; exact hstart ω (hsub hω))
    (fun t ht i ↦ (hnoise t (httrain ht) _).trans (B.allowance_v i b a)) hrow
    (fun t ht i ↦ hdefect _ hs0 _ (hbox t (httrain ht)) t ht _ _
      (G.input_nonneg _) (B.input_mem (hg ω hω).1 (hsub hω) (httrain ht))
      (E.input_mem_of_history_bound (hg ω hω).1 ht.1
        (fun hist hh ↦ hTrainingInputs ω (hsub hω) hist hh t ht))
      (G.pulse_mem _) i)).2
  refine ⟨(hg ω hω).1,(hg ω hω).2,hval,?_⟩
  intro t ht i
  let c : CoordinateIndex (Fin N) n T Λ := .inr (.inr (.inl (i,b,a)))
  have hI := physicalGlobal_drift_coordinate_integrable G c hH ht.1
  have hcap : ∀ s ∈ Icc H t,
      |assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c| ≤ B.Kv := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) Ht := ⟨hH.trans hs.1,hs.2.trans ht.2⟩
    exact B.value_cap _ hs0 _ (hbox s hs') _ _ (G.input_nonneg s)
      (B.input_mem (hg ω hω).1 (hsub hω) hs') (G.pulse_mem s) i b a
  have hInt : |∫ s in H..t, assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c| ≤
      B.Kv*(t-H) := by
    calc
      _ ≤ ∫ s in H..t, |assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c| :=
        intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ s in H..t, B.Kv := intervalIntegral.integral_mono_on ht.1 hI.abs
        intervalIntegrable_const hcap
      _ = _ := by rw [intervalIntegral.integral_const]; simp [smul_eq_mul,mul_comm]
  have hM0 : |G.driver H.toNNReal c| ≤ B.ϖv :=
    (hnoise H ⟨hH,htrain⟩ c).trans (B.allowance_v i b a)
  have hMt : |G.driver t.toNNReal c| ≤ B.ϖv :=
    (hnoise t ⟨hH.trans ht.1,ht.2⟩ c).trans (B.allowance_v i b a)
  have hEq := physicalGlobal_increment G c rfl hH ht.1
  have hmove : |mindValue (G.state t) i b a-mindValue (G.state H) i b a| ≤
      B.Kv*(t-H)+2*B.ϖv := by
    
    change G.state t c-G.state H c=_ at hEq
    change |G.state t c-G.state H c| ≤ _
    rw [hEq]
    exact (abs_add_le _ _).trans (add_le_add hInt
      ((abs_sub _ _).trans (by linarith)))
  have hEnd := hval H ⟨hH,le_rfl⟩ i
  have htri := abs_sub_le (mindValue (G.state t) i b a) (mindValue (G.state H) i b a) (γ i*z H)
  change |mindValue (G.state t) i b a-γ i*z H| ≤ _
  change |mindValue (G.state H) i b a-γ i*z H| ≤ Ev at hEnd
  linarith

end
end MindFormal.StateExperiment
