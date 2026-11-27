import MindFormal.Chapters.Ch10.ReasoningPreparations.Envelopes
import MindFormal.Tools.ForcedPrefix
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Logic.Reasoning
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- One noise event serves every tested pending prefix. `active` is a
downward closed time predicate, not an assumed event or winner. A stopped
input/focus envelope may be set to zero after that prefix. Local coefficient
tests are needed only while active. Own state-dependent loading is retained. -/
theorem pending_event (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (hH : H ≤ E.horizon) {refData : MindDriftData (Fin N) n T Λ}
    (R : Ω → LearningReference refData H)
    (active : Ω → HorizonTime (H : ℝ) → Prop)
    (active_prefix : ∀ ω s t, s ≤ t → active ω t → active ω s)
    (stream : Set Ω) (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : Ω → ℝ → ℝ) (failure e0 L delta clearance : ℝ)
    (ha : ∀ c, 0 < allowance c) (hm : MeasurableSet stream)
    (hmass : 1-failure ≤ E.ground.μ.real stream)
    (hstart : ∀ ω ∈ stream, ‖(E.start.state ω).val-(R ω).start.val‖ ≤ e0)
    (he0 : 0 ≤ e0) (hL : 0 ≤ L) (hd : 0 ≤ delta)
    (hi : ∀ ω ∈ stream, IntervalIntegrable (mismatch ω) volume 0 H)
    (hb : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      active ω t → (∫ s in (0 : ℝ)..(t : ℝ),mismatch ω s) ≤ delta)
    (drift : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), active ω t →
      ∀ s, PhysicalMindState s → ‖s-(R ω).path t‖ ≤ clearance →
      ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
          ((E.supportHistory ω).pulse t) s-
        learningForcing refData H.coe_nonneg (R ω).input (R ω).mode (R ω).path t‖ ≤
          L*‖s-(R ω).path t‖+mismatch ω t)
    (amplitude : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), active ω t →
      ∀ s, PhysicalMindState s → ‖s-(R ω).path t‖ ≤ clearance → ∀ c,
      ∑ j, (E.mind.amplitude (s,(E.supportHistory ω).input t,
        (E.supportHistory ω).pulse t) c j)^2 ≤ loading c^2)
    (hroom : 2*(e0+‖allowance‖+delta)*Real.exp (2*L*H) < clearance) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
        2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t : HorizonTime (H : ℝ), active ω t →
          ‖(E.supportHistory ω).state t-(R ω).path t‖ ≤
            2*(e0+‖allowance‖+delta)*Real.exp (2*L*H) ∧
          ‖(E.supportHistory ω).state t-(R ω).path t‖ < clearance := by
  obtain ⟨good,hgm,hsub,hgood,hp,hnoise⟩ :=
    E.own_allowance_event hH allowance loading ha stream hm hmass
  refine ⟨good,hgm,hsub,hp,fun ω hω ↦ ⟨hgood ω hω,?_⟩⟩
  intro U hU
  let G := E.supportHistory ω
  let D := G.toFinite H
  let f := fun z ↦ assembledDrift G.data (D.coupledInput z) (D.coupledMode z)
    ((D.response D.coupledHistory).IccExtend H.coe_nonneg z)
  let g := learningForcing refData H.coe_nonneg (R ω).input (R ω).mode (R ω).path
  have hs (t : HorizonTime (H : ℝ)) : D.response D.coupledHistory t = G.state t := by
    exact (Set.IccExtend_val H.coe_nonneg _ t).symm.trans
      (physicalGlobal_state_eq G H t t.property).symm
  have hu (t : HorizonTime (H : ℝ)) : D.coupledInput t = G.input t :=
    (physicalGlobal_input_eq G H t t.property).symm
  have hq (t : HorizonTime (H : ℝ)) : D.coupledMode t = G.pulse t :=
    (funext (physicalGlobal_pulse_eq G H t t.property)).symm
  obtain ⟨_,_,hf,hxeq⟩ := physical_response_spec D D.coupledHistory
  have hz : ‖D.response D.coupledHistory ⟨0,le_rfl,H.coe_nonneg⟩-
      (R ω).path ⟨0,le_rfl,H.coe_nonneg⟩‖ < clearance := by
    rw [hs,physicalGlobal_state_zero G,learningReference_initial]
    have he : 1 ≤ Real.exp (2*L*H) := Real.one_le_exp (by positivity)
    have hb' := mul_le_mul_of_nonneg_left he
      (show 0 ≤ 2*(e0+‖allowance‖+delta) by positivity)
    exact (hstart ω (hsub hω)).trans_lt (by nlinarith [norm_nonneg allowance])
  have hc := reflectedForcing_corridor_before H.coe_nonneg mindFloor f g hf (R ω).integrable
    D.start.val (R ω).start.val D.driver 0 (D.response D.coupledHistory) (R ω).path
    hxeq (R ω).equation U he0 (norm_nonneg allowance) hL hd (hstart ω (hsub hω))
    (by
      intro V hVU hbox t ht
      change ‖D.driver t-0‖ ≤ ‖allowance‖
      rw [sub_zero]
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg allowance)).mpr
      intro c
      rw [Real.norm_eq_abs]
      have hn := hnoise ω hω (⟨V,V.property.1⟩ : ℝ≥0)
        (by exact_mod_cast V.property.2) (Filter.Eventually.of_forall (fun z hz c ↦ by
          let zH : HorizonTime (H : ℝ) := ⟨z,z.coe_nonneg,
            (show (z : ℝ) ≤ V from hz.2).trans V.property.2⟩
          have he := hbox zH hz.2
          rw [hs] at he
          exact amplitude ω (hsub hω) zH (active_prefix ω zH U ((show zH ≤ V from hz.2).trans hVU) hU)
            _ (G.realPath z).property he c)) (⟨t,t.property.1⟩ : ℝ≥0) ht c
      exact hn.le.trans ((le_abs_self (allowance c)).trans (norm_le_pi_norm allowance c)))
    (mismatch ω) (hi ω (hsub hω))
    (fun s hs ↦ hb ω (hsub hω) s (active_prefix ω s U hs hU))
    (by
      intro t ht htube
      dsimp only [f,g]
      rw [show (D.response D.coupledHistory).IccExtend H.coe_nonneg t =
        D.response D.coupledHistory t from Set.IccExtend_val H.coe_nonneg _ t,hu,hq,hs]
      rw [hs] at htube
      exact drift ω (hsub hω) t (active_prefix ω t U ht hU) _ (G.realPath t).property htube)
    hz hroom U le_rfl
  simpa only [hs] using hc

end
end MindFormal.Logic.Reasoning
