import MindFormal.Run.FullReferenceEvent
import MindFormal.Chapters.Ch04.PresenceInnovation
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
open ItoFiltration
attribute [local instance] Classical.propDecidable

/-- EW19's common certificate, including every raw coordinate and every
requested general-presence transformed value innovation. The coefficient
conditions cover the whole physical enclosure. All native mode and returned
input changes remain in those conditions and in the charged mismatch. -/
theorem movingExamination_joint_certificate
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (hH : H ≤ E.horizon)
    {refData : MindDriftData (Fin N) n T Λ}
    (R : Ω → LearningReference refData H)
    (stream : Set Ω) (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (nAllowance nLoading : Fin N × Fin n × T → ℝ)
    (mismatch : Ω → ℝ → ℝ) {d0 L delta clearance failure : ℝ}
    (h_allowance : ∀ c, 0 < allowance c) (h_nAllowance : ∀ c, 0 < nAllowance c)
    (h_stream : MeasurableSet stream) (h_mass : 1-failure ≤ E.ground.μ.real stream)
    (h_start : ∀ ω ∈ stream, ‖(E.start.state ω).val-(R ω).start.val‖ ≤ d0)
    (h_d0 : 0 ≤ d0) (h_L : 0 ≤ L) (h_delta : 0 ≤ delta)
    (h_mismatch : ∀ ω ∈ stream, IntervalIntegrable (mismatch ω) volume 0 H)
    (h_budget : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      (∫ z in (0 : ℝ)..(t : ℝ), mismatch ω z) ≤ delta)
    (h_drift : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance →
      ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
          ((E.supportHistory ω).pulse t) s -
        learningForcing refData H.coe_nonneg (R ω).input (R ω).mode (R ω).path t‖ ≤
        L*‖s-(R ω).path t‖+mismatch ω t)
    (h_loading : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance → ∀ c,
      ∑ j, (E.mind.amplitude (s,(E.supportHistory ω).input t,
        (E.supportHistory ω).pulse t) c j)^2 ≤ loading c^2)
    (h_nLoading : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance → ∀ c : Fin N × Fin n × T,
      ∑ j, (Real.exp (-E.mind.η c.2.1*(E.mind.presence (mindTrace s c.1))^2/2)*
        E.mind.amplitude (s,(E.supportHistory ω).input t,(E.supportHistory ω).pulse t)
          (.inr (.inr (.inl c))) j)^2 ≤ nLoading c^2)
    (h_clearance : 2*(d0+max ‖allowance‖ ‖nAllowance‖+delta)*Real.exp (2*L*H) < clearance) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-(failure+
        (∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
          2*Real.exp (-(allowance c^2/(2*loading c^2*H))))) -
        (∑ c, projectedNoisePrice (nAllowance c) (nLoading c) H) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        (∀ t : HorizonTime (H : ℝ),
          ‖(E.supportHistory ω).state t-(R ω).path t‖ ≤
            2*(d0+max ‖allowance‖ ‖nAllowance‖+delta)*Real.exp (2*L*H) ∧
          ‖(E.supportHistory ω).state t-(R ω).path t‖ < clearance) ∧
        (∀ t : ℝ≥0, t ≤ H → ∀ c, |(E.supportHistory ω).driver t c| < allowance c) ∧
        ∀ t : ℝ≥0, t ≤ H → ∀ c : Fin N × Fin n × T,
          |valueInnovation (E.mind.η c.2.1) (fun s ↦ (E.supportHistory ω).p s c.1)
            (fun s ↦ assembledPresenceRate (E.supportHistory ω).data ((E.supportHistory ω).state s) c.1)
            (fun s ↦ (E.supportHistory ω).driver s.toNNReal (.inr (.inr (.inl c)))) t| < nAllowance c := by
  have := E.ground.probability
  have herr : 2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) ≤
      2*(d0+max ‖allowance‖ ‖nAllowance‖+delta)*Real.exp (2*L*H) :=
    mul_le_mul_of_nonneg_right (by linarith [le_max_left ‖allowance‖ ‖nAllowance‖])
      (Real.exp_pos _).le
  obtain ⟨enclosure,hm,hs,hp,hpath⟩ := E.full_reference_event H hH R stream allowance loading
    mismatch h_allowance h_stream h_mass h_start h_d0 h_L h_delta h_mismatch h_budget
    h_drift h_loading (herr.trans_lt h_clearance)
  let bad := fun c : Fin N × Fin n × T ↦ {ω |
    (∃ t ≤ H, nAllowance c ≤ |E.ownParts (.inr (.inr (.inl c)))
      (E.ownPresenceWeight (E.mind.η c.2.1) c.1)
      (E.ownPresenceWeightRate (E.mind.η c.2.1) c.1) t ω|) ∧
    ∀ᵐ s : ℝ≥0 ∂MathFin.ItoIntegralCLM.timeMeasure_T H,
      ∑ j, (E.ownPresenceWeight (E.mind.η c.2.1) c.1 s ω*
        E.ownLoading ω s (.inr (.inr (.inl c))) j)^2 ≤ nLoading c^2}
  have hb (c : Fin N × Fin n × T) : E.ground.μ.real (bad c) ≤
      projectedNoisePrice (nAllowance c) (nLoading c) H :=
    E.ownPresenceParts_tail _ (E.admission.learning_positive c.2.1).le c.1 hH (h_nAllowance c)
  obtain ⟨good,hgm,hgs,hgn,hgp⟩ := finite_certificate_event E.ground.μ enclosure hm hp bad
    (fun c ↦ projectedNoisePrice (nAllowance c) (nLoading c) H) hb
    (Filter.Eventually.of_forall fun _ ↦ True.intro)
  refine ⟨good,hgm,hgs.trans hs,?_,fun ω hω ↦ ?_⟩
  · have hmin1 := min_le_right (1 : ℝ) (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
        2*Real.exp (-(allowance c^2/(2*loading c^2*H))))
    have hmin2 := min_le_right (1 : ℝ) (min 1 (failure+∑ c ∈ Finset.univ.filter
      (fun c ↦ loading c ≠ 0),2*Real.exp (-(allowance c^2/(2*loading c^2*H))))+
        ∑ c,projectedNoisePrice (nAllowance c) (nLoading c) H)
    linarith
  · have hωe := hgs hω
    have ho := hpath ω hωe
    refine ⟨ho.1,fun t ↦ ⟨(ho.2.1 t).1.trans herr,(ho.2.1 t).2⟩,ho.2.2,?_⟩
    intro t ht c
    have hl : ∀ᵐ s : ℝ≥0 ∂MathFin.ItoIntegralCLM.timeMeasure_T H,
        ∑ j, (E.ownPresenceWeight (E.mind.η c.2.1) c.1 s ω*
          E.ownLoading ω s (.inr (.inr (.inl c))) j)^2 ≤ nLoading c^2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs0
      let sH : HorizonTime (H : ℝ) := ⟨s,s.coe_nonneg,by exact_mod_cast hs0.2⟩
      exact h_nLoading ω (hs hωe) sH _ ((E.supportHistory ω).realPath s).property
        (ho.2.1 sH).2.le c
    have hn := (hgn ω hω).2 c
    have hat : |E.ownParts (.inr (.inr (.inl c)))
        (E.ownPresenceWeight (E.mind.η c.2.1) c.1)
        (E.ownPresenceWeightRate (E.mind.η c.2.1) c.1) t ω| < nAllowance c := by
      by_contra hnot
      exact hn ⟨⟨t,ht,not_lt.mp hnot⟩,hl⟩
    simpa only [E.ownPresenceParts_value ω ho.1 c.1 c.2.1 c.2.2 t] using hat

end
end MindFormal
