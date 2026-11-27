import MindFormal.Chapters.Ch13.CashDirect.WholeRace
import MindFormal.Run.CashDirect.DelayedRace

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CashDirect
noncomputable section
open Set MeasureTheory
open scoped NNReal
open ChoicePreparations.Pool

/-- The strict reference comparison is a ratio test only on the finite,
positive-requirement, initially unqualified branch. -/
theorem ratio_time_iff {ν TP TS bP bS : ℝ}
    (hν : 0<ν) (hbP : 0<bP) (hbS : 0<bS) (hP : bP<TP) (hS : bS<TS) :
    passageTime ν TP 0 bP < passageTime ν TS 0 bS ↔ TS/bS < TP/bP := by
  rw [lt_iff_not_ge,passageTime_le_iff_fraction hν hbS hS hbP hP,not_le]
  simp only [climbFraction,sub_zero]
  rw [div_lt_div_iff₀ (hbP.trans hP) (hbS.trans hS),div_lt_div_iff₀ hbS hbP]
  constructor <;> intro h <;> nlinarith

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The full original-noise whole-race implication, at its conditional
coefficient scope. The premises give primitive drift/loading bounds over
every physical state in the tube, an actual reflected reference forcing,
initial/stream/mismatch controls, local read bounds, every enabled rival
and a raised-bar deadline. They provide no native event or successful run.
All coordinates, both signed writers, every value bank and native focus
enter through assembledDrift and the original amplitude. -/
def WholeRaceBridge : Prop :=
  ∀ (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0), H≤E.horizon →
  ∀ (s0 : PhysicalState N n T Λ)
    (y : C(HorizonTime (H:ℝ),MindState (Fin N) n T Λ))
    (force : ℝ → MindState (Fin N) n T Λ)
    (hf : IntervalIntegrable force volume 0 H),
  reflectedForcing H.coe_nonneg mindFloor force hf s0.val 0=y →
  y ⟨0,le_rfl,H.coe_nonneg⟩=s0.val →
  ∀ (stream : Set Ω) (Gd : CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : Ω → ℝ → ℝ) (failure d0 b L A R clearance : ℝ),
  MeasurableSet stream → 1-failure≤E.ground.μ.real stream →
  0≤d0 → 0<b → 0≤L → 0≤A → 0≤R →
  (∀ ω ∈ stream, ‖(E.start.state ω).val-s0.val‖≤d0) →
  (∀ ω ∈ stream, IntervalIntegrable (mismatch ω) volume 0 H) →
  (∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ),
    (∫ s in (0:ℝ)..t,mismatch ω s)≤A+R) →
  (∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ), ∀ s,
    PhysicalMindState s → ‖s-y t‖≤clearance →
    ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
      ((E.supportHistory ω).pulse t) s-force t‖≤L*‖s-y t‖+mismatch ω t) →
  (∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ), ∀ s,
    PhysicalMindState s → ‖s-y t‖≤clearance → ∀ c,
    (∃ i l, c=.inr (.inr (.inr (i,l)))) ∨
      ∑ j,(E.mind.amplitude (s,(E.supportHistory ω).input t,
        (E.supportHistory ω).pulse t) c j)^2≤(Gd c)^2) →
  stateError H d0 b L A R<clearance →
  ∀ (ν LO refError : ℝ) (targets needs : Fin N → ℝ),
  0<ν → 0≤LO → 0≤refError →
  (∀ t : HorizonTime (H:ℝ), ∀ s : PhysicalState N n T Λ,
    ‖s.val-y t‖≤clearance → ∀ i, E.mind.reads.outputs i=true →
    |E.mind.reads.scores false s i-
      (referenceActivity ν (targets i) 0 t+E.mind.reads.actionBar-needs i)|≤
        LO*‖s.val-y t‖+refError) →
  ∀ w, E.mind.reads.outputs w=true →
  (∀ i, E.mind.reads.outputs i=true →
    LO*stateError H d0 b L A R+refError<needs i) →
  needs w+(LO*stateError H d0 b L A R+refError)≤
    referenceActivity ν (targets w) 0 H →
  (∀ j, j≠w → E.mind.reads.outputs j=true → 0<targets j →
    (needs w+(LO*stateError H d0 b L A R+refError))*targets j<
      (needs j-(LO*stateError H d0 b L A R+refError))*targets w) →
  1-ChoicePreparations.Pool.failureBill H b Gd failure≤E.ground.μ.real
    {ω | (E.supportRecord H false 0 ω).2=Sum.inl w}

theorem whole_race_bridge : WholeRaceBridge (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J) := by
  unfold WholeRaceBridge
  exact ChoicePreparations.Pool.native_probability

end
end MindFormal.CashDirect
