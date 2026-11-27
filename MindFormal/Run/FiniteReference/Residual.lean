import MindFormal.Run.OwnLoading
import MindFormal.Run.SupportHistory
import MindFormal.Run.LearningReference
import MindFormal.Tools.ForcedCorridor
import MindFormal.Run.ActualWriting
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

/-- NT1, L85: a deterministic comparison from a physical start with its DECLARED complete
forcing and a verified reflected integral equation. The maximum norm ranges
over all x, W, v and D4 trace coordinates. The forcing need not be the mind's
drift; every omitted writer, trace, input and pulse contribution must instead
enter the coefficient mismatch in `residual_reference_event`. This record
contains neither an unknown actual path nor an event/probability premise. -/
structure ResidualReference (N n : ℕ) (T Λ : Type*) [Fintype T] [Fintype Λ]
    (H : ℝ≥0) where
  start : PhysicalState N n T Λ
  forcing : ℝ → MindState (Fin N) n T Λ
  integrable : IntervalIntegrable forcing volume 0 H
  path : C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ)
  equation : reflectedForcing H.coe_nonneg mindFloor forcing integrable start.val 0 = path

/-- NT1, L85: the comparison starts at its physical prescribed start; no
initial-state equality is an additional assumption. -/
theorem ResidualReference.initial {N n : ℕ} {T Λ : Type*}
    [Fintype T] [Fintype Λ] {H : ℝ≥0} (R : ResidualReference N n T Λ H) :
    R.path ⟨0,le_rfl,H.coe_nonneg⟩ = R.start.val := by
  let F := forcingInput H.coe_nonneg R.forcing R.integrable R.start.val 0
  have hF : F ⟨0,le_rfl,H.coe_nonneg⟩ = R.start.val := by
    change R.start.val + (∫ s in (0 : ℝ)..0, R.forcing s) + 0 = _
    simp
  have hp : ∀ j, mindFloor j = true → 0 ≤ F ⟨0,le_rfl,H.coe_nonneg⟩ j := by
    intro j hj
    rw [hF]
    rcases j with ij | (i | (iba | il))
    · simp [mindFloor] at hj
    · exact R.start.property.1 i
    · simp [mindFloor] at hj
    · simp [mindFloor] at hj
  have he := productReflection_initial H.coe_nonneg mindFloor F hp
  change reflectedForcing H.coe_nonneg mindFloor R.forcing R.integrable R.start.val 0 _ = _ at he
  rw [R.equation,hF] at he
  exact he

/-- NT1, L85: an exact complete learning reference is a residual reference
with its actual assembled I--III/D4 forcing. Holding a writer is possible
only with an independently verified different forcing and its paid residual. -/
def LearningReference.toResidual {N n : ℕ} {T Λ : Type*}
    [Fintype T] [Fintype Λ] {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) : ResidualReference N n T Λ H where
  start := R.start
  forcing := learningForcing d H.coe_nonneg R.input R.mode R.path
  integrable := R.integrable
  path := R.path
  equation := R.equation

/-- NT1 N3--N6, L85. P: an admitted own-noise experiment and finite coordinate
sets. E: a comparison from a physical start whose declared forcing/equation are proved,
finite horizon, measurable world event and its mass, initial error d0,
nonnegative local Lipschitz/residual bounds, prefix-integrable mismatch,
strict artificial clearance and local complete loading bounds. The mismatch
must include both writers, full pool, D4, actual pulses/returns, every ramp
and elapsed interval; it is NOT an assumed corridor. The complete own run
satisfies error 2(d0+max allowance+delta)exp(2LH), and the original own integral
satisfies each row allowance, on a single measurable event costing the world
failure once plus the sum of two-sided row prices. Zero loading rows are
omitted by the existing proved zero-bracket case. Physical floors need no
clearance. No acquisition, native label, or success ordering is inferred
without a separate actual construction. U for a case: its reference,
coefficient, loading, world and clearance conditions remain to be proved. -/
theorem StateExperiment.residual_reference_event
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (hH : H ≤ E.horizon)
    (R : Ω → ResidualReference N n T Λ H)
    (stream : Set Ω) (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : Ω → ℝ → ℝ) {d0 L delta clearance : ℝ}
    (h_allowance : ∀ c, 0 < allowance c)
    (h_stream : MeasurableSet stream) {failure : ℝ}
    (h_mass : 1-failure ≤ E.ground.μ.real stream)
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
        (R ω).forcing t‖ ≤
        L*‖s-(R ω).path t‖+mismatch ω t)
    (h_loading : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance → ∀ c,
      ∑ j, (E.mind.amplitude (s,(E.supportHistory ω).input t,
        (E.supportHistory ω).pulse t) c j)^2 ≤ loading c^2)
    (h_clearance : 2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) < clearance) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
        2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        (∀ t : HorizonTime (H : ℝ),
          ‖(E.supportHistory ω).state t-(R ω).path t‖ ≤
            2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) ∧
          ‖(E.supportHistory ω).state t-(R ω).path t‖ < clearance) ∧
        ∀ t : ℝ≥0, t ≤ H → ∀ c,
          |(E.supportHistory ω).driver t c| < allowance c := by
  obtain ⟨good,hm,hs,hg,hp,hn⟩ := E.own_allowance_event hH allowance loading
    h_allowance stream h_stream h_mass
  refine ⟨good,hm,hs,hp,fun ω hω ↦ ?_⟩
  let G := E.supportHistory ω
  let D := G.toFinite H
  have hstate (t : HorizonTime (H : ℝ)) : D.response D.coupledHistory t = G.state t := by
    have he := physicalGlobal_state_eq G H t t.property
    exact ((Set.IccExtend_val H.coe_nonneg _ t).symm.trans he.symm)
  have hdriver (t : HorizonTime (H : ℝ)) : D.driver t = G.driver (⟨t,t.property.1⟩ : ℝ≥0) := rfl
  let f := fun z ↦ assembledDrift G.data (D.coupledInput z) (D.coupledMode z)
    ((D.response D.coupledHistory).IccExtend H.coe_nonneg z)
  let g := (R ω).forcing
  obtain ⟨_,hphys,hf,hxeq⟩ := physical_response_spec D D.coupledHistory
  have hinputs (t : HorizonTime (H : ℝ)) : D.coupledInput t = G.input t :=
    (physicalGlobal_input_eq G H t t.property).symm
  have hmodes (t : HorizonTime (H : ℝ)) : D.coupledMode t = G.pulse t := by
    exact (funext (physicalGlobal_pulse_eq G H t t.property)).symm
  have hlocal (t : HorizonTime (H : ℝ))
      (ht : ‖D.response D.coupledHistory t-(R ω).path t‖ ≤ clearance) :
      ‖f t-g t‖ ≤ L*‖D.response D.coupledHistory t-(R ω).path t‖+mismatch ω t := by
    dsimp only [f,g]
    rw [show (D.response D.coupledHistory).IccExtend H.coe_nonneg t =
      D.response D.coupledHistory t from Set.IccExtend_val H.coe_nonneg _ t,
      hinputs, hmodes, hstate]
    rw [hstate] at ht
    exact h_drift ω (hs hω) t _ (G.realPath t).property ht
  have hprefix (U : HorizonTime (H : ℝ))
      (hu : ∀ t, t ≤ U → ‖D.response D.coupledHistory t-(R ω).path t‖ ≤ clearance) :
      ∀ t : ℝ≥0, t ≤ (⟨U,U.property.1⟩ : ℝ≥0) → ∀ c,
        |G.driver t c| < allowance c := by
    apply hn ω hω _ (by exact_mod_cast U.property.2)
    exact Filter.Eventually.of_forall fun t ht c ↦ by
      have htU : (t : ℝ) ≤ (U : ℝ) := by exact_mod_cast ht.2
      let tH : HorizonTime (H : ℝ) := ⟨t,t.coe_nonneg,htU.trans U.property.2⟩
      have he := hu tH (by exact_mod_cast ht.2)
      rw [hstate] at he
      exact h_loading ω (hs hω) tH _ (G.realPath t).property he c
  have hstart : ‖D.start.val-(R ω).start.val‖ ≤ d0 := by
    change ‖G.start.val-(R ω).start.val‖ ≤ d0
    exact h_start ω (hs hω)
  have hz : ‖D.response D.coupledHistory ⟨0,le_rfl,H.coe_nonneg⟩-
      (R ω).path ⟨0,le_rfl,H.coe_nonneg⟩‖ < clearance := by
    rw [hstate,physicalGlobal_state_zero G,ResidualReference.initial]
    have he : 1 ≤ Real.exp (2*L*H) := Real.one_le_exp (by positivity)
    have hb := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*(d0+‖allowance‖+delta) by positivity)
    exact (h_start ω (hs hω)).trans_lt (by nlinarith [norm_nonneg allowance])
  have hc := reflectedForcing_corridor_closed H.coe_nonneg mindFloor f g hf (R ω).integrable
    D.start.val (R ω).start.val D.driver 0 (D.response D.coupledHistory) (R ω).path
    hxeq (R ω).equation h_d0 (norm_nonneg allowance) h_L h_delta hstart
    (fun U hu t ht ↦ by
      change ‖D.driver t-0‖ ≤ ‖allowance‖
      rw [sub_zero,hdriver]
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg allowance)).mpr
      intro c
      rw [Real.norm_eq_abs]
      exact (hprefix U hu _ (by exact_mod_cast ht) c).le.trans
        ((le_abs_self (allowance c)).trans (norm_le_pi_norm allowance c)))
    (mismatch ω) (h_mismatch ω (hs hω)) (h_budget ω (hs hω)) hlocal hz h_clearance
  refine ⟨hg ω hω,fun t ↦ by simpa only [hstate] using hc t,?_⟩
  have he := hprefix ⟨H,H.coe_nonneg,le_rfl⟩ (fun t _ ↦ (hc t).2.le)
  exact fun t ht c ↦ he t ht c


end
end MindFormal
