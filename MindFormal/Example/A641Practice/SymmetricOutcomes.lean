import MindFormal.Example.A641Practice.SymmetricRace

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Symmetric
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The numerical form of one fixed semantic probe. SymmetricEncoding
transports its implication coordinate with the mind's encoding. -/
def instrument (first : Bool) : Readiness.Instrument 6 := {(0,if first then 1 else 2,3)}

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (noise : ℝ) (hn : 0 < noise) (changed : Bool)

theorem answer_on_corridor {z : Ω}
    (C : Corridor ((experiment B hB noise hn changed Preparation.horizon).supportHistory z) noise changed)
    (hc : changed=true) :
    z∈Readiness.answeredFrom (experiment B hB noise hn changed Preparation.horizon)
      (instrument true) (1/10) (duration/100) (fun _ ↦ 0) horizon := by
  change Readiness.answerRead _ _ _ _ _ _ _
  refine ⟨duration,⟨by norm_num [duration],le_rfl⟩,(0,1,3),by simp [instrument],?_,?_,1,?_⟩
  · exact (C.cue_crosses hc).2.le
  · have hm := (C.implication_margins (t:=duration) (by norm_num [duration])).1
    change (1/10:ℝ)+duration/100 ≤ mindActivity _ 1
    norm_num [duration] at hm ⊢
    linarith
  · apply (Readiness.slot_iff_event _ horizon 1 z duration 3).mpr
    rw [← physicalGlobal_native_event]
    exact C.action_at_deadline

theorem no_control_on_corridor {z : Ω}
    (C : Corridor ((experiment B hB noise hn changed Preparation.horizon).supportHistory z) noise changed)
    (hc : changed=false) (first : Bool) :
    z∉Readiness.understoodFrom (experiment B hB noise hn changed Preparation.horizon)
      (instrument first) (1/10) (duration/100) (fun _ ↦ 0) horizon := by
  rintro ⟨t,ht,q,hq,hcue,_⟩
  simp only [instrument,Finset.mem_singleton] at hq
  subst q
  have hx := C.control_below hc (t:=t) ht
  change (1/10:ℝ)+duration/100 ≤ mindActivity _ 0 at hcue
  norm_num [duration] at hcue
  linarith

theorem no_low_on_corridor {z : Ω}
    (C : Corridor ((experiment B hB noise hn changed Preparation.horizon).supportHistory z) noise changed) :
    z∉Readiness.understoodFrom (experiment B hB noise hn changed Preparation.horizon)
      (instrument false) (1/10) (duration/100) (fun _ ↦ 0) horizon := by
  rintro ⟨t,ht,q,hq,_,hmeaning⟩
  simp only [instrument,Bool.false_eq_true,ite_false,Finset.mem_singleton] at hq
  subst q
  have hx := (C.implication_margins (t:=t) ht).2
  change (1/10:ℝ)+duration/100 ≤ mindActivity _ 2 at hmeaning
  norm_num [duration] at hmeaning
  linarith

/-- The probability bill pays all 54 independent positive original
innovations; no latent writer or actual focus pulse is omitted. -/
theorem driver_event :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-min 1 (108*Real.exp (-(allowance^2/(3*noise^2)))) ≤ B.μ.real good ∧
      ∀ z∈good,(experiment B hB noise hn changed Preparation.horizon).own.data.toPhysicalNoiseData.Good z ∧
        ∀ t∈Icc (0:ℝ) (3/2),∀ c,
          |((experiment B hB noise hn changed Preparation.horizon).supportHistory z).driver t.toNNReal c| < allowance := by
  let E := experiment B hB noise hn changed Preparation.horizon
  obtain ⟨good,hgm,hgp,hg⟩ := global_driver_event E (H:=Preparation.horizon)
    (by simp [E,experiment,A595Carried.episodeExperiment,A595Carried.EpisodeCalendar.boundary])
    (fun _ ↦ allowance) (Preparation.loadingBound noise) (fun _ ↦ by norm_num [allowance]) (by
      intro z c
      change ∑ j,((mind noise).amplitude z c j)^2 ≤ _
      rw [amplitude_eq]
      rcases c with c | (c | (c | c)) <;> simp [PageFamily.matrix,Preparation.loadingBound])
  refine ⟨good,hgm,?_,hg⟩
  change 1-min 1 _ ≤ B.μ.real good at hgp
  rw [Finset.sum_filter] at hgp
  have hsum : 1 ≤ B.μ.real good+min 1
      (36*(2*Real.exp (-(allowance^2/(2*noise^2*(3/2)))))+
        (6*(2*Real.exp (-(allowance^2/(2*noise^2*(3/2)))))+
          12*(2*Real.exp (-(allowance^2/(2*noise^2*(3/2))))))) := by
    simpa [Preparation.loadingBound,hn.ne',Fintype.sum_sum_type,Preparation.horizon] using hgp
  have hprice :
      36*(2*Real.exp (-(allowance^2/(2*noise^2*(3/2)))))+
        (6*(2*Real.exp (-(allowance^2/(2*noise^2*(3/2)))))+
          12*(2*Real.exp (-(allowance^2/(2*noise^2*(3/2))))))=
      108*Real.exp (-(allowance^2/(3*noise^2))) := by
    rw [show 2*noise^2*(3/2)=3*noise^2 by ring]
    ring
  rw [hprice] at hsum
  linarith only [hsum]

theorem actual_corridor_on_event {z : Ω}
    (hz : (experiment B hB noise hn changed Preparation.horizon).own.data.toPhysicalNoiseData.Good z)
    (hb : ∀ t∈Icc (0:ℝ) (3/2),∀ c,
      |((experiment B hB noise hn changed Preparation.horizon).supportHistory z).driver t.toNNReal c| < allowance) :
    Corridor ((experiment B hB noise hn changed Preparation.horizon).supportHistory z) noise changed := by
  exact actual_corridor B hB noise hn changed hz (fun t ht c ↦
    (hb t ⟨ht.1,by have hh:=ht.2;norm_num [duration] at hh;linarith⟩ c).le)

theorem response_probability :
    1-min 1 (108*Real.exp (-(allowance^2/(3*noise^2)))) ≤
      B.μ.real (Readiness.answeredFrom (experiment B hB noise hn true Preparation.horizon)
        (instrument true) (1/10) (duration/100) (fun _ ↦ 0) horizon) := by
  let := B.probability
  obtain ⟨good,_,hgp,hg⟩ := driver_event B hB noise hn true
  exact hgp.trans (measureReal_mono (fun z hz ↦ answer_on_corridor B hB noise hn true
    (actual_corridor_on_event B hB noise hn true (hg z hz).1 (hg z hz).2) rfl))

theorem false_probability (first : Bool) (hc : changed=false ∨ first=false) :
    B.μ.real (Readiness.understoodFrom (experiment B hB noise hn changed Preparation.horizon)
      (instrument first) (1/10) (duration/100) (fun _ ↦ 0) horizon) ≤
        min 1 (108*Real.exp (-(allowance^2/(3*noise^2)))) := by
  let := B.probability
  obtain ⟨good,hgm,hgp,hg⟩ := driver_event B hB noise hn changed
  have hs : Readiness.understoodFrom (experiment B hB noise hn changed Preparation.horizon)
      (instrument first) (1/10) (duration/100) (fun _ ↦ 0) horizon ⊆ goodᶜ := by
    intro z hz hzg
    have C := actual_corridor_on_event B hB noise hn changed (hg z hzg).1 (hg z hzg).2
    rcases hc with h | h
    · exact no_control_on_corridor B hB noise hn changed C h first hz
    · subst first
      exact no_low_on_corridor B hB noise hn changed C hz
  have hh := measureReal_mono (μ:=B.μ) hs
  rw [measureReal_compl hgm] at hh
  have hu : B.μ.real univ=1 := by simp
  rw [hu] at hh
  linarith

end
end MindFormal.A641Practice.Symmetric
