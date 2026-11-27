import MindFormal.Chapters.Ch04.TraceInnovationEvent
import MindFormal.Chapters.Ch04.NativeTermination
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.StateExperiment
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] [Subsingleton (Fin N)]

/-- R2--R6 on every own-noise experiment in the entry's ending class.
The complete box and trace-weighted value innovation are constructed on
one measurable event. III gives the either-sign bound; D4 gives exposure;
the explicit logarithmic clock excludes every later native focus return
and its half-open last pulse expires by the clock plus its own pause. -/
theorem own_thought_termination (E : StateExperiment Ω N n T Λ J)
    {H : ℝ≥0} (B : OwnBox E H) (hH : H ≤ E.horizon)
    (i : Fin N) (l : Λ) (b : Fin n) (a : T)
    (hpres : ∀ r, 0 ≤ r → E.mind.drift.presence r=r l)
    (hderiv : ∀ r, 0 ≤ r → ∀ k, E.mind.drift.presenceDerivative r k=if k=l then 1 else 0)
    (hresponse : ∀ δ, E.mind.drift.response δ=δ)
    (hη : 0 < E.mind.drift.η b) (hτ : 0 < E.mind.drift.τ a)
    (hlam : 0 < E.mind.drift.rate l)
    (hzero : ∀ u ∈ B.inputs, u=0) (hreward : E.mind.drift.reward 0 b=0)
    (ζ γ bN : ℝ) (hγ : 0 < γ) (hbN : 0 < bN)
    (p0 v0 : Ω → ℝ)
    (hstart : ∀ ω ∈ B.stream,
      mindTrace (E.start.state ω).val i l=p0 ω ∧
      mindValue (E.start.state ω).val i b a=v0 ω ∧
      0 < p0 ω ∧ 0 < ζ*v0 ω ∧
      E.mind.reads.awarenessBar ≤ mindActivity (E.start.state ω).val i ∧
      E.mind.reads.attentionBar < mindActivity (E.start.state ω).val i+ζ*v0 ω)
    (hread : ∀ s0 ∈ B.starts, ∀ s : PhysicalState N n T Λ,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s.val →
      E.mind.reads.attention (physicalReadState i s)=mindActivity s.val i+ζ*mindValue s.val i b a)
    (hmargin : B.X < E.mind.reads.attentionBar-γ-
      |ζ| *(2*Real.exp (E.mind.drift.η b*B.Xr^2/2)*bN))
    (hQ : ∀ ω ∈ B.stream,
      0 < valueDiscountExposure (E.mind.drift.η b) (E.mind.drift.τ a) ζ B.Xr (p0 ω) (v0 ω)
        B.X E.mind.reads.attentionBar γ bN ∧
      valueDiscountExposure (E.mind.drift.η b) (E.mind.drift.τ a) ζ B.Xr (p0 ω) (v0 ω)
        B.X E.mind.reads.attentionBar γ bN < (p0 ω)^2/(2*E.mind.drift.rate l))
    (hfinish : ∀ ω ∈ B.stream,
      exposureClock (E.mind.drift.rate l) (p0 ω)
        (valueDiscountExposure (E.mind.drift.η b) (E.mind.drift.τ a) ζ B.Xr (p0 ω) (v0 ω)
          B.X E.mind.reads.attentionBar γ bN)+E.mind.pause true < H)
    (hfailure : min 1 (B.errorProbability+ItoFiltration.projectedNoisePrice bN
      (B.loading (.inr (.inr (.inl (i,b,a))))) H) < 1) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1-min 1 (B.errorProbability+ItoFiltration.projectedNoisePrice bN
        (B.loading (.inr (.inr (.inl (i,b,a))))) H) ≤ E.ground.μ.real good ∧
      0 < E.ground.μ.real good ∧ ∀ ω ∈ good,
        let G := E.supportHistory ω
        let Q := valueDiscountExposure (E.mind.drift.η b) (E.mind.drift.τ a) ζ B.Xr
          (p0 ω) (v0 ω) B.X E.mind.reads.attentionBar γ bN
        let finish := exposureClock (E.mind.drift.rate l) (p0 ω) Q
        finish+E.mind.pause true < H ∧ (∀ t ∈ Icc (0 : ℝ) H,
          |mindValue (G.state t) i b a| ≤
            Real.exp (E.mind.drift.η b*(B.Xr^2-(p0 ω)^2)/2)*|v0 ω| *
              Real.exp (-(E.mind.drift.η b/E.mind.drift.τ a)*
                ∫ s in (0 : ℝ)..t, mindTrace (G.state s) i l^2)+
            2*Real.exp (E.mind.drift.η b*B.Xr^2/2)*bN) ∧
        (∀ t ∈ Icc finish H,
          G.reads.attention (physicalReadState i (G.realPath t)) ≤ E.mind.reads.attentionBar-γ) ∧
        (∀ k t, finish ≤ t → ((G.native H true).search k).event ≠ some (t,i)) ∧
        (∀ t ∈ Icc (0 : ℝ) H, finish+E.mind.pause true ≤ t → ∀ j, G.pulse t j=0) := by
  let c : CoordinateIndex (Fin N) n T Λ := .inr (.inr (.inl (i,b,a)))
  obtain ⟨good,hgm,hsub,hmass,hpath⟩ := E.trace_innovation_event B hH c hη.le hbN i l
  refine ⟨good,hgm,hsub,hmass,lt_of_lt_of_le (sub_pos.mpr hfailure) hmass,?_⟩
  intro ω hω
  let G := E.supportHistory ω
  let Q := valueDiscountExposure (E.mind.drift.η b) (E.mind.drift.τ a) ζ B.Xr
    (p0 ω) (v0 ω) B.X E.mind.reads.attentionBar γ bN
  let finish := exposureClock (E.mind.drift.rate l) (p0 ω) Q
  have hp := hpath ω hω
  have hs := hstart ω (hsub hω)
  have hstate0 : G.state 0=(E.start.state ω).val := physicalGlobal_state_zero G
  have hpzero : mindTrace (G.state 0) i l=p0 ω := by rw [hstate0]; exact hs.1
  have hvzero : mindValue (G.state 0) i b a=v0 ω := by rw [hstate0]; exact hs.2.1
  have hval (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
      |mindValue (G.state t) i b a| ≤
        Real.exp (E.mind.drift.η b*(B.Xr^2-(p0 ω)^2)/2)*|v0 ω| *
          Real.exp (-(E.mind.drift.η b/E.mind.drift.τ a)*
            ∫ s in (0 : ℝ)..t, mindTrace (G.state s) i l^2)+
        2*Real.exp (E.mind.drift.η b*B.Xr^2/2)*bN := by
    have hv := G.single_trace_discount i l b a hpres hderiv hresponse hη hτ ht.1
      (by
        intro s hs
        rw [hzero _ (B.input_mem hp.1 (hsub hω) ⟨hs.1,hs.2.trans ht.2⟩)]
        exact hreward)
      (fun s hs ↦ ((hp.2.1 s ⟨hs.1,hs.2.trans ht.2⟩).2.1 i l).2)
      (fun s hs ↦ (hp.2.2 s ⟨hs.1,hs.2.trans ht.2⟩).le)
    rw [hpzero,hvzero] at hv
    exact hv
  have hclock := exposureClock_properties hlam hs.2.2.1 (hQ ω (hsub hω)).1 (hQ ω (hsub hω)).2
  have hscore (t : ℝ) (ht : t ∈ Icc finish H) :
      G.reads.attention (physicalReadState i (G.realPath t)) ≤ E.mind.reads.attentionBar-γ := by
    have ht0 : 0 ≤ t := hclock.1.trans ht.1
    have hexp : Q ≤ ∫ s in (0 : ℝ)..t, mindTrace (G.state s) i l^2 :=
      (exposureClock_lower hlam hs.2.2.1 (hQ ω (hsub hω)).1 (hQ ω (hsub hω)).2 ht.1).trans
        (G.trace_exposure_lower i l hlam hs.2.2.1.le hpzero.ge ht0)
    change E.mind.reads.attention (physicalReadState i (G.realPath t)) ≤ E.mind.reads.attentionBar-γ
    rw [hread _ (B.start_mem ω (hsub hω)) (G.realPath t) (hp.2.1 t ⟨ht0,ht.2⟩)]
    exact value_discount_score hη hτ hs.2.2.2.1 hmargin ((hp.2.1 t ⟨ht0,ht.2⟩).1 i).2
      (hval t ⟨ht0,ht.2⟩) hexp
  have hscoreLt (t : ℝ) (ht : t ∈ Icc finish H) :
      G.reads.attention (physicalReadState i (G.realPath t)) < G.reads.attentionBar := by
    have hh := hscore t ht
    change _ < E.mind.reads.attentionBar
    linarith
  refine ⟨hfinish ω (hsub hω),hval,hscore,G.focus_excluded_from_score H finish i hscoreLt,?_⟩
  intro t ht hend j
  have hj : j=i := Subsingleton.elim _ _
  rw [hj]
  exact G.pulse_expires_from_score H finish i hscoreLt t ht hend

end
end MindFormal.StateExperiment
