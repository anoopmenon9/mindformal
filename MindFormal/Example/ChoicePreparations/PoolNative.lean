import MindFormal.Example.ChoicePreparations.PoolEvent
import MindFormal.Run.SupportRecords
import MindFormal.Run.NativeRecordSpace

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Pool
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators Topology

/-- PI1.4/RT1.7 on enabled outputs only. Nonoutputs require no artificial
score calibration; unoffered outputs are still included in every test. -/
theorem first_from_scores {N : ℕ} (mask : Fin N → Bool) (bar ν H e : ℝ)
    (targets needs : Fin N → ℝ) (score : ℝ → Fin N → ℝ) {r : ℝ}
    (S : NativeSearch (fun t i ↦ if mask i then score t i-bar else -1) score r H)
    (hr : r=0) (hν : 0<ν) (he : 0≤e)
    (hn : ∀ i, mask i=true → e<needs i)
    (enc : ∀ t ∈ Icc (0:ℝ) H, ∀ i, mask i=true →
      |score t i-(referenceActivity ν (targets i) 0 t+bar-needs i)|≤e)
    (w : Fin N) (hw : mask w=true) (hH : 0≤H)
    (deadline : needs w+e≤referenceActivity ν (targets w) 0 H)
    (pairs : ∀ j, j≠w → mask j=true → 0<targets j →
      (needs w+e)*targets j<(needs j-e)*targets w) :
    ∃ t ∈ Icc (0:ℝ) H, S.event=some (t,w) := by
  subst r
  have hnw : 0<needs w+e := by linarith [hn w hw]
  have hreach : needs w+e<targets w := by
    by_contra h
    exact (not_lt_of_ge deadline) (unreachable_reference hν hnw (le_of_not_gt h) hH)
  have hT := hnw.trans hreach
  let U := passageTime ν (targets w) 0 (needs w+e)
  have hU0 : 0≤U := (passageTime_pos hν hnw hreach).le
  have hUH : U≤H := (qualification_iff hν hnw hreach).mp deadline
  have hwin : referenceActivity ν (targets w) 0 U=needs w+e :=
    referenceActivity_at_passage hν hnw hreach
  have hq : 0≤(if mask w then score U w-bar else -1) := by
    rw [ite_eq_left hw]
    have hh := (abs_le.mp (enc U ⟨hU0,hUH⟩ w hw)).1
    rw [hwin] at hh
    linarith
  obtain ⟨t,j,hit,htU⟩ := native_qualified_by S ⟨hU0,hUH⟩ w hq
  obtain ⟨ht0,htH,hj⟩ := S.attained t j hit
  have hjm : mask j=true := by
    split_ifs at hj with hm
    · exact hm
    · norm_num at hj
  rw [ite_eq_left hjm] at hj
  have hjw : j=w := by
    by_contra hne
    have href : referenceActivity ν (targets j) 0 t<needs j-e := by
      by_cases hTj : 0<targets j
      · have hcross : referenceActivity ν (targets j) 0 U*targets w=
            (needs w+e)*targets j := by
          rw [←hwin]
          unfold referenceActivity
          ring
        have hp := pairs j hne hjm hTj
        have hu : referenceActivity ν (targets j) 0 U<needs j-e := by nlinarith
        exact ((referenceActivity_strictMono hν hTj).monotone htU).trans_lt hu
      · exact unreachable_reference hν (sub_pos.mpr (hn j hjm))
          ((le_of_not_gt hTj).trans (sub_pos.mpr (hn j hjm)).le) ht0
    have hh := (abs_le.mp (enc t ⟨ht0,htH⟩ j hjm)).2
    linarith
  subst j
  exact ⟨t,⟨ht0,htH⟩,hit⟩

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- A source-specific constructor changes only the permitted world's
input rule. Mind, preparation distribution, ground and records are shared. -/
def menuExperiment (E : StateExperiment Ω N n T Λ J)
    (world : ConstructedWorld E.mind E.ground) : StateExperiment Ω N n T Λ J :=
  {E with world := world}

theorem native_probability (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (hH : H≤E.horizon)
    (s0 : PhysicalState N n T Λ) (y : C(HorizonTime (H:ℝ),MindState (Fin N) n T Λ))
    (force : ℝ → MindState (Fin N) n T Λ)
    (hf : IntervalIntegrable force volume 0 H)
    (hy : reflectedForcing H.coe_nonneg mindFloor force hf s0.val 0=y)
    (hy0 : y ⟨0,le_rfl,H.coe_nonneg⟩=s0.val)
    (stream : Set Ω) (Gd : CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : Ω → ℝ → ℝ) (failure d0 b L A R clearance : ℝ)
    (hm : MeasurableSet stream) (hmass : 1-failure≤E.ground.μ.real stream)
    (hd0 : 0≤d0) (hb : 0<b) (hL : 0≤L) (hA : 0≤A) (hR : 0≤R)
    (hstart : ∀ ω ∈ stream, ‖(E.start.state ω).val-s0.val‖≤d0)
    (hmis : ∀ ω ∈ stream, IntervalIntegrable (mismatch ω) volume 0 H)
    (hbudget : ∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ),
      (∫ s in (0:ℝ)..t,mismatch ω s)≤A+R)
    (hdrift : ∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ), ∀ s,
      PhysicalMindState s → ‖s-y t‖≤clearance →
      ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) s-force t‖≤L*‖s-y t‖+mismatch ω t)
    (hloading : ∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ), ∀ s,
      PhysicalMindState s → ‖s-y t‖≤clearance → ∀ c,
      (∃ i l, c=.inr (.inr (.inr (i,l)))) ∨
        ∑ j,(E.mind.amplitude (s,(E.supportHistory ω).input t,
          (E.supportHistory ω).pulse t) c j)^2≤(Gd c)^2)
    (hroom : stateError H d0 b L A R<clearance)
    (ν LO refError : ℝ) (targets needs : Fin N → ℝ) (hν : 0<ν)
    (hLO : 0≤LO) (hrefError : 0≤refError)
    (hread : ∀ t : HorizonTime (H:ℝ), ∀ s : PhysicalState N n T Λ,
      ‖s.val-y t‖≤clearance → ∀ i, E.mind.reads.outputs i=true →
      |E.mind.reads.scores false s i-
        (referenceActivity ν (targets i) 0 t+E.mind.reads.actionBar-needs i)|≤
          LO*‖s.val-y t‖+refError)
    (w : Fin N) (hw : E.mind.reads.outputs w=true)
    (hne : ∀ i, E.mind.reads.outputs i=true → LO*stateError H d0 b L A R+refError<needs i)
    (deadline : needs w+(LO*stateError H d0 b L A R+refError)≤
      referenceActivity ν (targets w) 0 H)
    (pairs : ∀ j, j≠w → E.mind.reads.outputs j=true → 0<targets j →
      (needs w+(LO*stateError H d0 b L A R+refError))*targets j<
        (needs j-(LO*stateError H d0 b L A R+refError))*targets w) :
    1-failureBill H b Gd failure≤E.ground.μ.real
      {ω | (E.supportRecord H false 0 ω).2=Sum.inl w} := by
  let := E.ground.probability
  obtain ⟨good,_,_,hp,hg⟩ := comparison_event E H hH s0 y force hf hy hy0 stream Gd
    mismatch failure d0 b L A R clearance hm hmass hd0 hb hL hA hR hstart hmis hbudget
    hdrift hloading hroom
  apply hp.trans (measureReal_mono (h₂ := measure_ne_top _ _) ?_)
  intro ω hω
  let D := E.supportHistory ω
  let S := D.native H false
  have he : 0≤LO*stateError H d0 b L A R+refError := by unfold stateError; positivity
  have henc : ∀ t ∈ Icc (0:ℝ) H, ∀ i, E.mind.reads.outputs i=true →
      |D.reads.scores false (D.realPath t) i-
        (referenceActivity ν (targets i) 0 t+E.mind.reads.actionBar-needs i)|≤
          LO*stateError H d0 b L A R+refError := by
    intro t ht i hi
    have hx := (hg ω hω).2 ⟨t,ht⟩
    exact (hread ⟨t,ht⟩ (D.realPath t) hx.2.le i hi).trans
      (add_le_add (mul_le_mul_of_nonneg_left hx.1 hLO) le_rfl)
  have hguard : (fun t i ↦ D.reads.guards false (D.realPath t) i)=
      fun t i ↦ if E.mind.reads.outputs i then
        D.reads.scores false (D.realPath t) i-E.mind.reads.actionBar else -1 := rfl
  let srch := (S.search 0).reindex hguard rfl S.initial_release
  obtain ⟨t,_,hit⟩ := first_from_scores E.mind.reads.outputs E.mind.reads.actionBar ν H
    (LO*stateError H d0 b L A R+refError) targets needs
    (fun t i ↦ D.reads.scores false (D.realPath t) i) srch rfl hν he hne henc w hw
    H.coe_nonneg deadline pairs
  have hevent : (S.search 0).event=some (t,w) := by
    rwa [NativeSearch.reindex_event] at hit
  exact congrArg Prod.snd ((E.support_record_event_iff H false 0 ω t w).mpr hevent)

end
end MindFormal.ChoicePreparations.Pool
