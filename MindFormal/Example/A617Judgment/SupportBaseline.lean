import MindFormal.Example.A617Judgment.SupportTarget
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment.SupportLearning.Parameters
noncomputable section
open Set MeasureTheory Episodes
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    (P : Parameters d) (B : EquationGround Ω (Coord d)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld P.mind B) (ω : Ω) (D : Curriculum P)
local notation "G" => StateExperiment.supportHistory (P.experimentWorld B hB H W) ω

omit [NeZero d]

theorem baseline_errors {t Kw X b : ℝ} (hK : 0 ≤ Kw) (hX0 : 0 ≤ X) (hb : 0 ≤ b)
    (hX : 1 - P.activity.g + 2 * b ≤ X) (hbar : X < P.attention)
    (hv : (d + 3) * Kw * X < D.U * P.ε)
    (world : ℝ → Fin d)
    (hm : ∀ i, MeasurableSet {s | optionPort (world s)=i})
    (hin : ∀ s ∈ Icc 0 t, (G).input s = D.level (world s))
    (hW : ∀ s ∈ Icc 0 t, ∀ i j, |mindRelation ((G).state s) i j| ≤ Kw)
    (hnoise : ∀ s ∈ Icc 0 t, ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ s ∈ Icc 0 t, ∀ i,
      |mindActivity ((G).state s) i-
        baselineX P.activity.ν (1-P.activity.g) (fun a ↦ optionPort (world a)) i s| ≤
          (P.activity.σ+(d+3)*((d+3)*Kw*X)+2*P.dp*D.Y0*(P.ε+P.Ls))/
            (D.U*P.ε-(d+3)*Kw*X)+2*b ∧
      |mindTrace ((G).state s) i ()-
        baselineR P.activity.ν P.rate (1-P.activity.g) (fun a ↦ optionPort (world a)) i s| ≤
          (P.activity.σ+(d+3)*((d+3)*Kw*X)+2*P.dp*D.Y0*(P.ε+P.Ls))/
            (D.U*P.ε-(d+3)*Kw*X)+2*b := by
  let A := 1-P.activity.g
  let δ := (P.activity.σ+(d+3)*((d+3)*Kw*X)+2*P.dp*D.Y0*(P.ε+P.Ls))/
    (D.U*P.ε-(d+3)*Kw*X)
  let wp := fun a ↦ optionPort (world a)
  have hden : 0 < D.U*P.ε-(d+3)*Kw*X := by linarith
  have hδ : 0 ≤ δ := by
    have hσ := P.activity.σ_pos
    have hdp := P.dp_pos
    have hY := D.Y0_pos
    have hε := P.ε_pos
    have hL := P.Ls_pos
    dsimp only [δ]
    positivity
  have hstart : (G).state 0=0 := by rw [physicalGlobal_state_zero]; rfl
  have hc := P.activity_trace_caps B hB H W ω hb hX hnoise
  have hp := P.quiet_pulse B hB H W ω hb hX hbar hnoise
  have htarget (s : ℝ) (hs : s ∈ Icc 0 t) (i : Port d) :
      |(G).target i s-portSignal A wp i s| ≤ δ := by
    rw [PhysicalGlobalData.target,hp s hs,hin s hs]
    have hdata : (G).data=canonicalPresenceData P.mind.drift := rfl
    rw [hdata]
    change |normalizedTarget P.activity.σ P.activity.g
      (assembledInputs (canonicalPresenceData P.mind.drift) (D.level (world s)) 0 ((G).state s)) i-
      portSignal A wp i s| ≤ δ
    have hport : portSignal A wp i s=(if i=optionPort (world s) then A else 0) := by
      by_cases hi : i=optionPort (world s)
      · simp [portSignal,wp,← hi]
      · simp [portSignal,wp,hi,Ne.symm hi]
    rw [hport]
    exact P.training_target_error D hK hX0 hv ((G).state s) ((G).realPath s).property
      (fun j ↦ (hc s hs j).1.2) (hW s hs) (world s) i
  have hx (s : ℝ) (hs : s ∈ Icc 0 t) (i : Port d) :
      |mindActivity ((G).state s) i-baselineX P.activity.ν A wp i s| ≤ δ+2*b := by
    have hn := (G).activity_near_targetConv i (fun a ha ↦ hnoise a ha i) s hs
    have hbnd := PageReductions.convolution_uniform_le P.activity.ν_pos hs.1 hδ
      ((G).target_integrable i hs.1) (portSignal_integrable A wp hm i 0 s)
      (Filter.Eventually.of_forall fun a ha ↦ htarget a ⟨ha.1,ha.2.trans hs.2⟩ i)
    change |expConv P.activity.ν 0 ((G).target i) s-baselineX P.activity.ν A wp i s| ≤ δ at hbnd
    have hconv : (G).targetConv i s=expConv P.activity.ν 0 ((G).target i) s := by
      simp only [PhysicalGlobalData.targetConv,hstart,mindActivity,Pi.zero_apply]
      rfl
    rw [← hconv] at hbnd
    exact (abs_sub_le _ _ _).trans (by linarith)
  intro s hs i
  refine ⟨hx s hs i,?_⟩
  have hbnd := PageReductions.convolution_uniform_le P.rate_pos hs.1 (by positivity : 0 ≤ δ+2*b)
    (((continuous_apply _).comp (G).state.continuous).intervalIntegrable 0 s)
    (baselineX_integral hs.1 wp hm i).1.continuousOn.intervalIntegrable
    (Filter.Eventually.of_forall fun a ha ↦ hx a ⟨ha.1,ha.2.trans hs.2⟩ i)
  have hrate : (G).data.rate ()=P.rate := rfl
  rw [native_trace_convolution (G) i () hs.1,hrate]
  simpa only [hstart,mindTrace,mindActivity,Pi.zero_apply,baselineR,
    Function.comp_def,A,δ,wp] using hbnd

end
end MindFormal.A617Judgment.SupportLearning.Parameters
