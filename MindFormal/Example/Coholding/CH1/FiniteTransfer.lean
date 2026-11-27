import MindFormal.Example.Coholding.CH1.NativeReference
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! CH1.11: both full continuations on a common ground, with arbitrary
correlations. Coefficient conditions quantify over the physical error tube;
the actual state corridor and its measurable probability event are derived. -/
namespace MindFormal.CoholdingCH1.Transfer
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Primitive conditional enclosure data in CH1 section 6. The reference is
computed from each original native world. `inputError` below is exactly the
full drift discrepancy at the reference state, including received primary
delivery and focus. No held-writer residual or successful trajectory is a field. -/
structure FullComparison (E : Bool → StateExperiment Ω N n T Λ J) (H : ℝ≥0) where
  horizon : ∀ b, H ≤ (E b).horizon
  same_measure : ∀ b, (E b).ground.μ = (E false).ground.μ
  start : Bool → Ω → PhysicalState N n T Λ
  stream : Set Ω
  stream_measurable : MeasurableSet stream
  failure : ℝ
  failure_nonneg : 0 ≤ failure
  stream_mass : 1-failure ≤ (E false).ground.μ.real stream
  (allowance loading : Bool → CoordinateIndex (Fin N) n T Λ → ℝ)
  allowance_pos : ∀ b c, 0 < allowance b c
  (d0 L delta clearance : ℝ)
  d0_nonneg : 0 ≤ d0
  L_nonneg : 0 ≤ L
  delta_nonneg : 0 ≤ delta
  start_error : ∀ b ω, ω ∈ stream → ‖((E b).start.state ω).val-(start b ω).val‖ ≤ d0
  input_integrable : ∀ b ω, ω ∈ stream →
    IntervalIntegrable (fun t ↦
      let R := exactReference (E b) (start b) H ω
      ‖assembledDrift (E b).mind.drift ((E b).supportHistory ω |>.input t)
        ((E b).supportHistory ω |>.pulse t) (R.path.IccExtend H.coe_nonneg t) -
        learningForcing (E b).mind.drift H.coe_nonneg R.input R.mode R.path t‖) volume 0 H
  input_budget : ∀ b ω, ω ∈ stream → ∀ t : HorizonTime (H : ℝ),
    (∫ z in (0 : ℝ)..(t : ℝ),
      let R := exactReference (E b) (start b) H ω
      ‖assembledDrift (E b).mind.drift ((E b).supportHistory ω |>.input z)
        ((E b).supportHistory ω |>.pulse z) (R.path.IccExtend H.coe_nonneg z) -
        learningForcing (E b).mind.drift H.coe_nonneg R.input R.mode R.path z‖) ≤ delta
  drift_lip : ∀ b ω, ω ∈ stream → ∀ t : HorizonTime (H : ℝ),
    ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
    let R := exactReference (E b) (start b) H ω
    ‖s-R.path t‖ ≤ clearance →
    ‖assembledDrift (E b).mind.drift ((E b).supportHistory ω |>.input t)
        ((E b).supportHistory ω |>.pulse t) s -
      assembledDrift (E b).mind.drift ((E b).supportHistory ω |>.input t)
        ((E b).supportHistory ω |>.pulse t) (R.path t)‖ ≤ L*‖s-R.path t‖
  loading_bound : ∀ b ω, ω ∈ stream → ∀ t : HorizonTime (H : ℝ),
    ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
    ‖s-(exactReference (E b) (start b) H ω).path t‖ ≤ clearance → ∀ c,
    ∑ j, ((E b).mind.amplitude (s,((E b).supportHistory ω).input t,
      ((E b).supportHistory ω).pulse t) c j)^2 ≤ loading b c^2
  strict_clearance : 2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) < clearance

namespace FullComparison
variable {E : Bool → StateExperiment Ω N n T Λ J} {H : ℝ≥0}

def reference (B : FullComparison E H) (b : Bool) (ω : Ω) :=
  exactReference (E b) (B.start b) H ω

def inputError (B : FullComparison E H) (b : Bool) (ω : Ω) (t : ℝ) : ℝ :=
  ‖assembledDrift (E b).mind.drift ((E b).supportHistory ω |>.input t)
    ((E b).supportHistory ω |>.pulse t) ((B.reference b ω).path.IccExtend H.coe_nonneg t) -
    (B.reference b ω).toResidual.forcing t‖

def stateError (B : FullComparison E H) : ℝ :=
  2*(B.d0+‖B.allowance‖+B.delta)*Real.exp (2*B.L*H)

def rowPrice (B : FullComparison E H) (b : Bool) : ℝ :=
  ∑ c ∈ Finset.univ.filter (fun c ↦ B.loading b c ≠ 0),
    2*Real.exp (-(B.allowance b c^2/(2*B.loading b c^2*H)))

def probabilityError (B : FullComparison E H) : ℝ :=
  min 1 (B.failure+B.rowPrice false+B.rowPrice true)

/-- All coordinates of both complete paths and every original primitive. -/
def Outcome (B : FullComparison E H) (ω : Ω) : Prop :=
  ∀ b, (E b).own.data.toPhysicalNoiseData.Good ω ∧
    (∀ t : HorizonTime (H : ℝ),
      ‖((E b).supportHistory ω).state t-(B.reference b ω).path t‖ ≤ B.stateError ∧
      ‖((E b).supportHistory ω).state t-(B.reference b ω).path t‖ < B.clearance) ∧
    ∀ t : ℝ≥0, t ≤ H → ∀ c,
      |((E b).supportHistory ω).driver t c| < B.allowance b c

theorem stateError_nonneg (B : FullComparison E H) : 0 ≤ B.stateError := by
  unfold stateError
  positivity [B.d0_nonneg, B.delta_nonneg]

theorem arm_error_le (B : FullComparison E H) (b : Bool) :
    2*(B.d0+‖B.allowance b‖+B.delta)*Real.exp (2*B.L*H) ≤ B.stateError := by
  unfold stateError
  gcongr
  exact norm_le_pi_norm B.allowance b

/-- Full CH1.11. The stream failure is paid once by nesting the second
own-noise event inside the first. Zero loading rows cost zero; all nonzero
rows in both arms enter the displayed two-sided exponential sum. -/
theorem finite_event (B : FullComparison E H) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1-B.probabilityError ≤ (E false).ground.μ.real good ∧
      ∀ ω ∈ good, B.Outcome ω := by
  have one (b : Bool) (A : Set Ω) (hA : MeasurableSet A) (hsub : A ⊆ B.stream)
      (bill : ℝ) (hmass : 1-bill ≤ (E false).ground.μ.real A) :
      ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ A ∧
        1-min 1 (bill+B.rowPrice b) ≤ (E false).ground.μ.real good ∧
        ∀ ω ∈ good, (E b).own.data.toPhysicalNoiseData.Good ω ∧
          (∀ t : HorizonTime (H : ℝ),
            ‖((E b).supportHistory ω).state t-(B.reference b ω).path t‖ ≤ B.stateError ∧
            ‖((E b).supportHistory ω).state t-(B.reference b ω).path t‖ < B.clearance) ∧
          ∀ t : ℝ≥0, t ≤ H → ∀ c,
            |((E b).supportHistory ω).driver t c| < B.allowance b c := by
    obtain ⟨good,hm,hs,hp,hg⟩ := (E b).residual_reference_event H (B.horizon b)
      (fun ω ↦ (B.reference b ω).toResidual) A (B.allowance b) (B.loading b) (B.inputError b)
      (d0 := B.d0) (L := B.L) (delta := B.delta) (clearance := B.clearance)
      (B.allowance_pos b) hA (failure := bill)
      (by simpa only [B.same_measure b] using hmass)
      (fun ω hω ↦ B.start_error b ω (hsub hω)) B.d0_nonneg B.L_nonneg B.delta_nonneg
      (fun ω hω ↦ B.input_integrable b ω (hsub hω))
      (fun ω hω ↦ B.input_budget b ω (hsub hω))
      (by
        intro ω hω t s hs hc
        let f := assembledDrift (E b).mind.drift ((E b).supportHistory ω |>.input t)
          ((E b).supportHistory ω |>.pulse t)
        have hl := B.drift_lip b ω (hsub hω) t s hs hc
        have he : (B.reference b ω).path.IccExtend H.coe_nonneg t =
            (B.reference b ω).path t := Set.IccExtend_val H.coe_nonneg _ t
        change ‖f s-(B.reference b ω).toResidual.forcing t‖ ≤ _
        calc
          _ = ‖(f s-f ((B.reference b ω).path t))+
              (f ((B.reference b ω).path t)-(B.reference b ω).toResidual.forcing t)‖ := by
            rw [sub_add_sub_cancel]
          _ ≤ ‖f s-f ((B.reference b ω).path t)‖+
              ‖f ((B.reference b ω).path t)-(B.reference b ω).toResidual.forcing t‖ :=
            norm_add_le _ _
          _ ≤ B.L*‖s-(B.reference b ω).path t‖+B.inputError b ω t := by
            dsimp only [inputError]
            rw [he]
            exact add_le_add hl le_rfl)
      (fun ω hω ↦ B.loading_bound b ω (hsub hω))
      ((B.arm_error_le b).trans_lt B.strict_clearance)
    refine ⟨good,hm,hs,?_,fun ω hω ↦ ?_⟩
    · simpa only [B.same_measure b,rowPrice] using hp
    · exact ⟨(hg ω hω).1,fun t ↦
        ⟨((hg ω hω).2.1 t).1.trans (B.arm_error_le b),((hg ω hω).2.1 t).2⟩,
        (hg ω hω).2.2⟩
  obtain ⟨a,ha,has,hpa,hga⟩ := one false B.stream B.stream_measurable
    (fun _ h ↦ h) B.failure B.stream_mass
  have hpa' : 1-(B.failure+B.rowPrice false) ≤ (E false).ground.μ.real a :=
    (sub_le_sub_left (min_le_right _ _) 1).trans hpa
  obtain ⟨good,hm,hs,hp,hg⟩ := one true a ha has (B.failure+B.rowPrice false) hpa'
  refine ⟨good,hm,hs.trans has,hp,fun ω hω b ↦ ?_⟩
  cases b
  · exact hga ω (hs hω)
  · exact hg ω hω

end FullComparison
end
end MindFormal.CoholdingCH1.Transfer
