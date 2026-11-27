import MindFormal.Example.ChoicePreparations.PoolReference

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Pool
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators Topology
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- PI1.2's full-state error, including the omitted reference equations. -/
def stateError (H : ℝ≥0) (d0 b L A R : ℝ) : ℝ :=
  2*(d0+b+A+R)*Real.exp (2*L*H)

/-- Trace rows have no own innovation; every other coordinate remains. -/
def stochasticLoading (Gd : CoordinateIndex (Fin N) n T Λ → ℝ) :
    CoordinateIndex (Fin N) n T Λ → ℝ := fun c ↦ match c with
  | .inr (.inr (.inr _)) => 0
  | c => Gd c

def failureBill (H : ℝ≥0) (b : ℝ) (Gd : CoordinateIndex (Fin N) n T Λ → ℝ)
    (failure : ℝ) : ℝ :=
  min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ stochasticLoading Gd c≠0),
    2*Real.exp (-(b^2/(2*(stochasticLoading Gd c)^2*H))))

/-- PI1.2 for a verified complete or reduced comparison on the original
own-noise experiment. This lemma uses existing continuous paths, reflected
forcing and own-loading events; it introduces no new certificate or run.
The coefficient condition is only on the stated stream and finite tube.
All omitted writers, changed focus/input and returns enter `mismatch`.
Neither an actual-state enclosure nor a native outcome is a premise. -/
theorem comparison_event (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (hH : H≤E.horizon)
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
    (hroom : stateError H d0 b L A R<clearance) :
    ∃ good : Set Ω, MeasurableSet good ∧ good⊆stream ∧
      1-failureBill H b Gd failure≤E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t : HorizonTime (H:ℝ),
          ‖(E.supportHistory ω).state t-y t‖ ≤ stateError H d0 b L A R ∧
          ‖(E.supportHistory ω).state t-y t‖<clearance := by
  obtain ⟨good,hgm,hsub,hgood,hp,hn⟩ := E.own_allowance_event hH (fun _ ↦ b)
    (stochasticLoading Gd) (fun _ ↦ hb) stream hm hmass
  refine ⟨good,hgm,hsub,hp,fun ω hω ↦ ⟨hgood ω hω,?_⟩⟩
  let D := (E.supportHistory ω).toFinite H
  let X := E.supportHistory ω
  have hstate (t : HorizonTime (H:ℝ)) : D.response D.coupledHistory t=X.state t := by
    have he := physicalGlobal_state_eq X H t t.property
    exact ((Set.IccExtend_val H.coe_nonneg _ t).symm.trans he.symm)
  let f := fun s ↦ assembledDrift X.data (D.coupledInput s) (D.coupledMode s)
    ((D.response D.coupledHistory).IccExtend H.coe_nonneg s)
  obtain ⟨_,_,hfi,hxeq⟩ := physical_response_spec D D.coupledHistory
  have hlocal (t : HorizonTime (H:ℝ)) (ht : ‖D.response D.coupledHistory t-y t‖≤clearance) :
      ‖f t-force t‖≤L*‖D.response D.coupledHistory t-y t‖+mismatch ω t := by
    dsimp only [f]
    rw [show (D.response D.coupledHistory).IccExtend H.coe_nonneg t=
      D.response D.coupledHistory t from Set.IccExtend_val H.coe_nonneg _ t,hstate]
    have hi : D.coupledInput t=X.input t := (physicalGlobal_input_eq X H t t.property).symm
    have hq : D.coupledMode t=X.pulse t :=
      (funext (physicalGlobal_pulse_eq X H t t.property)).symm
    rw [hi,hq]
    rw [hstate] at ht
    exact hdrift ω (hsub hω) t _ (X.realPath t).property ht
  have hnoise (U : HorizonTime (H:ℝ))
      (hu : ∀ t, t≤U → ‖D.response D.coupledHistory t-y t‖≤clearance) :
      ∀ t, t≤U → ‖D.driver t-(0:C(HorizonTime (H:ℝ),MindState (Fin N) n T Λ)) t‖≤b := by
    have he := hn ω hω (⟨U,U.property.1⟩:ℝ≥0) (by exact_mod_cast U.property.2)
    have hamp : ∀ᵐ s ∂MathFin.ItoIntegralL2.timeMeasure,
        s ∈ Ioc (0:ℝ≥0) ⟨U,U.property.1⟩ → ∀ c,
          ∑ j,(E.ownLoading ω s c j)^2≤(stochasticLoading Gd c)^2 := by
      apply Filter.Eventually.of_forall
      intro s hs c
      let t : HorizonTime (H:ℝ) := ⟨s,s.coe_nonneg,le_trans hs.2 U.property.2⟩
      have hh := hu t hs.2
      rw [hstate] at hh
      have hl := hloading ω (hsub hω) t _ (X.realPath t).property hh c
      rcases c with c | (c | (c | c))
      · exact hl.resolve_left (by rintro ⟨_,_,h⟩; cases h)
      · exact hl.resolve_left (by rintro ⟨_,_,h⟩; cases h)
      · exact hl.resolve_left (by rintro ⟨_,_,h⟩; cases h)
      · simp [StateExperiment.ownLoading,E.admission.trace_noise_zero,stochasticLoading]
    intro t ht
    rw [ContinuousMap.zero_apply,sub_zero]
    apply (pi_norm_le_iff_of_nonneg hb.le).mpr
    intro c
    exact (he hamp ⟨t,t.property.1⟩ ht c).le
  have hz : ‖D.response D.coupledHistory ⟨0,le_rfl,H.coe_nonneg⟩-
      y ⟨0,le_rfl,H.coe_nonneg⟩‖<clearance := by
    rw [hstate,hy0,physicalGlobal_state_zero]
    have he : 1≤Real.exp (2*L*H) := Real.one_le_exp (by positivity)
    have hmul := mul_le_mul_of_nonneg_left he (show 0≤2*(d0+b+A+R) by positivity)
    have hh := hstart ω (hsub hω)
    change ‖(E.start.state ω).val-s0.val‖<clearance
    dsimp [stateError] at hroom
    nlinarith
  have hc := reflectedForcing_corridor_closed H.coe_nonneg mindFloor f force hfi hf
    D.start.val s0.val D.driver 0 (D.response D.coupledHistory) y hxeq hy
    hd0 hb.le hL (add_nonneg hA hR) (hstart ω (hsub hω)) hnoise
    (mismatch ω) (hmis ω (hsub hω)) (hbudget ω (hsub hω)) hlocal hz
    (by simpa [stateError,add_assoc] using hroom)
  intro t
  simpa only [hstate,stateError,add_assoc] using hc t

end
end MindFormal.ChoicePreparations.Pool
