import MindFormal.Example.Coholding.CH1.CutoffObstruction
import MindFormal.Example.Coholding.CH1.CrossingTransfer
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The moving-load obstruction at the level of actual FIRST strict-help
times. The input's native action step at zero is accounted for separately.
No monotonicity or permanent help after the first crossing is assumed. -/
namespace MindFormal.CoholdingCH1.Obstruction
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal Topology
open MindFormal.CoholdingCH1.Order
attribute [local instance] Classical.decEq Classical.propDecidable

def returned (joint high : Bool) : Fin 3 → ℝ :=
  fun i ↦ (preparation joint high).input i + if i = 0 then (scale:ℝ)^2 else 0

theorem target_explicit (e : ℝ) (u q : Fin 3 → ℝ) (s : State) (i : Fin 3) :
    normalizedTarget 1 ((scale:ℝ)/6)
      (assembledInputs (instance_ true e).drift u q s) i =
        explicitTarget scale u q s i := by
  have hi (j : Fin 3) : assembledInputs (instance_ true e).drift u q s j =
      explicitInput scale u q s j := by
    simp [assembledInputs, rawInput, EquationInstance.drift, instance_,
      RationalMind.toInstance, Order.data, CoholdingCH1.data, CoholdingCH1.drive,
      explicitInput, oneContentDriftData, positivePartTransform]
  simp only [normalizedTarget, pool, hi, explicitTarget]

theorem target_continuous (u q : Fin 3 → ℝ) (s : ℝ → State) (hs : Continuous s)
    (i : Fin 3) : Continuous fun t ↦ explicitTarget scale u q (s t) i := by
  have hm : Continuous Saturation.magnitude := Saturation.magnitude_lipschitz.continuous
  have hv (j : Coord) : Continuous fun t ↦ s t j := (continuous_apply j).comp hs
  have hi (j : Fin 3) : Continuous fun t ↦ explicitInput scale u q (s t) j := by
    unfold explicitInput mindValue mindTrace mindRelation mindActivity
    fun_prop
  have hn (t : ℝ) : 1+∑ j, explicitInput scale u q (s t) j ≠ 0 := by
    have h : 0 ≤ ∑ j, explicitInput scale u q (s t) j :=
      Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    linarith
  unfold explicitTarget
  fun_prop

theorem returned_signs :
    explicitTarget scale (returned true false) (heldMode (some 0)) (preparedState true).val 0 >
      explicitTarget scale (returned false false) (heldMode (some 0)) (preparedState false).val 0 ∧
    explicitTarget scale (returned true true) (heldMode (some 0)) (preparedState true).val 0 <
      explicitTarget scale (returned false false) (heldMode (some 0)) (preparedState false).val 0 := by
  norm_num [explicitTarget, explicitInput, returned, preparation, preparedState, stateQ,
    heldMode, scale, mindActivity, mindRelation, mindValue, mindTrace,
    Saturation.magnitude, Saturation.ratio, Fin.sum_univ_three]

variable {Ω : Type*} [MeasurableSpace Ω]

def gap (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) (high : Bool) (t : ℝ) : ℝ :=
  actualTarget (preparation true high) e he G hG ω t 0-
    actualTarget (preparation false false) e he G hG ω t 0

def phaseTarget (joint high : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) (t : ℝ) : ℝ :=
  explicitTarget scale (returned joint high) (heldMode (some 0))
    (((run (preparation joint high) e he G hG).supportHistory ω).state t) 0

theorem phase_continuous (joint high : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) :
    Continuous (phaseTarget joint high e he G hG ω) :=
  target_continuous _ _ _ ((run (preparation joint high) e he G hG).supportHistory ω).state.continuous 0

theorem phase_zero (joint high : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω) :
    phaseTarget joint high e he G hG ω 0 =
      explicitTarget scale (returned joint high) (heldMode (some 0)) (preparedState joint).val 0 := by
  unfold phaseTarget
  rw [physicalGlobal_state_zero]
  rfl

theorem actual_phase (joint high : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (good : (run (preparation joint high) e he G hG).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Ioc (0:ℝ) horizon) :
    actualTarget (preparation joint high) e he G hG ω t 0 = phaseTarget joint high e he G hG ω t := by
  have hr := received (preparation joint high) e he G hG ω good t ⟨ht.1.le,ht.2⟩
  have hf := (short_window (preparation joint high) e he G hG ω).2 t ⟨ht.1.le,ht.2⟩
  have hr' : ((run (preparation joint high) e he G hG).supportHistory ω).input t =
      returned joint high := by
    change ((run (preparation joint high) e he G hG).supportHistory ω).input t =
      fun i ↦ (preparation joint high).input i + if i = 0 then (scale:ℝ)^2 else 0
    simpa only [ht.1, and_true] using hr
  have hσ : (instance_ true e).activity.σ = 1 := by
    norm_num [instance_, RationalMind.toInstance, Order.data, CoholdingCH1.data]
  have hg : (instance_ true e).activity.g = (scale:ℝ)/6 := by
    norm_num [instance_, RationalMind.toInstance, Order.data, CoholdingCH1.data, scale]
  dsimp only [Order.actualTarget]
  rw [hσ, hg, hr', hf, target_explicit]
  rfl

/-- For every draw in the derived mass-one own-run event, the low-load
first strict-help time is zero, while the high-load first time is strictly
positive or infinity. The latter follows from a genuine positive interval
of cost, including both sides of the native action-return discontinuity. -/
theorem first_times (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω)
    (good : ∀ joint high,
      (run (preparation joint high) e he G hG).own.data.toPhysicalNoiseData.Good ω) :
    Transfer.firstStrict (gap e he G hG ω false) 0 horizon = 0 ∧
    (0 : WithTop ℝ) < Transfer.firstStrict (gap e he G hG ω true) 0 horizon := by
  have hzero (high : Bool) : gap e he G hG ω high 0 =
      normalizedTarget 1 ((scale:ℝ)/6) (inputs true high e) 0-
        normalizedTarget 1 ((scale:ℝ)/6) (inputs false false e) 0 := by
    unfold gap
    rw [initial_target _ _ _ _ _ _ (good true high),
      initial_target _ _ _ _ _ _ (good false false)]
    rfl
  have hl : 0 < gap e he G hG ω false 0 := by rw [hzero]; linarith [(signs e).1]
  have hh : gap e he G hG ω true 0 < 0 := by rw [hzero]; linarith [(signs e).2.1]
  constructor
  · apply le_antisymm
    · have hm : (0:ℝ) ∈ {t | t ∈ Icc 0 (horizon:ℝ) ∧ 0 < gap e he G hG ω false t} :=
        ⟨⟨le_rfl,horizon.coe_nonneg⟩,hl⟩
      rw [Transfer.firstStrict, ite_eq_left ⟨0,hm⟩]
      exact_mod_cast csInf_le (show BddBelow {t | t ∈ Icc 0 (horizon:ℝ) ∧
        0 < gap e he G hG ω false t} from ⟨0,fun _ ht ↦ ht.1.1⟩) hm
    · exact Transfer.firstStrict_lower fun _ ht _ ↦ ht.1
  · have hc := (phase_continuous true true e he G hG ω).sub
      (phase_continuous false false e he G hG ω)
    have hn : phaseTarget true true e he G hG ω 0-phaseTarget false false e he G hG ω 0 < 0 := by
      rw [phase_zero, phase_zero]; linarith [returned_signs.2]
    obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp
      (hc.continuousAt.eventually (gt_mem_nhds hn))
    have hno (t : ℝ) (ht : t ∈ Icc 0 (horizon:ℝ)) (help : 0 < gap e he G hG ω true t) :
        δ/2 ≤ t := by
      by_contra hlt
      have htd : t < δ/2 := lt_of_not_ge hlt
      by_cases ht0 : t = 0
      · subst t; linarith
      · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hneg := hnear (show dist t 0 < δ by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]; linarith)
        change phaseTarget true true e he G hG ω t-phaseTarget false false e he G hG ω t < 0 at hneg
        rw [←actual_phase true true e he G hG ω (good true true) t ⟨htp,ht.2⟩,
          ←actual_phase false false e he G hG ω (good false false) t ⟨htp,ht.2⟩] at hneg
        change gap e he G hG ω true t < 0 at hneg
        linarith
    exact lt_of_lt_of_le (show (0:WithTop ℝ) < ((δ/2:ℝ):WithTop ℝ) by exact_mod_cast (half_pos hδ))
      (Transfer.firstStrict_lower hno)

/-- A first-time predictor based on even the stronger full instantaneous
information cannot cover both native received-load preparations. -/
theorem no_first_clock (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω)
    (good : ∀ joint high,
      (run (preparation joint high) e he G hG).own.data.toPhysicalNoiseData.Good ω) :
    ¬ ∃ clock : (State × (Unit → Fin 2 → ℝ) × ℝ × (Fin 3 → ℝ)) → WithTop ℝ,
      ∀ high, clock (information e high) = Transfer.firstStrict (gap e he G hG ω high) 0 horizon := by
  rintro ⟨clock,hclock⟩
  have h := (hclock false).symm.trans ((congrArg clock (information_unchanged e)).trans (hclock true))
  rw [(first_times e he G hG ω good).1] at h
  exact (ne_of_gt (first_times e he G hG ω good).2) h.symm

def ClockCertificate (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) : Prop :=
  Certificate e he G hG ∧
  ∃ good : Set Ω, MeasurableSet good ∧ G.μ.real good = 1 ∧ ∀ ω ∈ good,
    (∀ joint high, (run (preparation joint high) e he G hG).own.data.toPhysicalNoiseData.Good ω) ∧
    Transfer.firstStrict (gap e he G hG ω false) 0 horizon = 0 ∧
    (0:WithTop ℝ) < Transfer.firstStrict (gap e he G hG ω true) 0 horizon ∧
    ¬ ∃ clock : (State × (Unit → Fin 2 → ℝ) × ℝ × (Fin 3 → ℝ)) → WithTop ℝ,
      ∀ high, clock (information e high) = Transfer.firstStrict (gap e he G hG ω high) 0 horizon

theorem clock_certificate (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) : ClockCertificate e he G hG := by
  have hc := certificate e he G hG
  obtain ⟨good,hm,hp,hgood⟩ := hc.2.2.2.2.2.2.2.2.2.2
  refine ⟨hc,good,hm,hp,fun ω hω ↦ ?_⟩
  have hg := (hgood ω hω).1
  exact ⟨hg,(first_times e he G hG ω hg).1,(first_times e he G hG ω hg).2,
    no_first_clock e he G hG ω hg⟩

end
end MindFormal.CoholdingCH1.Obstruction
