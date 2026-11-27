import MindFormal.Example.PaymentRun
import MindFormal.Run.OwnStoppedMean
import MindFormal.Tools.StoppedPrimitive
import MindFormal.Tools.StoppedNeighbourhood
import MindFormal.Tools.BrownianTubeSupport
set_option linter.style.header false

/-! Actual stopped value histories of the active payment family. -/
namespace MindFormal.PaymentMind
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open ItoFiltration
variable {Ω : Type*} [MeasurableSpace Ω]

def ownState {e : ℝ} (he : 0 < e) (p v : ℝ) (hp : 0 ≤ p)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (t : ℝ≥0) (ω : Ω) : MindState (Fin 2) 1 Unit Unit :=
  (((experiment he p v hp G hG).supportHistory ω).path t).val

theorem ownState_continuous {e : ℝ} (he : 0 < e) (p v : ℝ) (hp : 0 ≤ p)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) :
    Continuous fun t ↦ ownState he p v hp G hG t ω :=
  continuous_subtype_val.comp ((experiment he p v hp G hG).supportHistory ω).path.continuous

theorem ownState_adapted {e : ℝ} (he : 0 < e) (p v : ℝ) (hp : 0 ≤ p)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    StronglyAdapted G.filtration (ownState he p v hp G hG) := by
  intro t
  exact (measurable_subtype_coe.comp
    ((physicalBrownian_adapted_stopping
      (experiment he p v hp G hG).own.data.toPhysicalNoiseData).1 t)).stronglyMeasurable

theorem ownState_eq {e : ℝ} (he : 0 < e) (p v : ℝ) (hp : 0 ≤ p)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (t : ℝ) (ω : Ω) :
    ownState he p v hp G hG t.toNNReal ω =
      ((experiment he p v hp G hG).supportHistory ω).state t := rfl

theorem ownState_zero {e : ℝ} (he : 0 < e) (p v : ℝ) (hp : 0 ≤ p)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) :
    ownState he p v hp G hG 0 ω = state p v := by
  have h := ownState_eq he p v hp G hG 0 ω
  rw [Real.toNNReal_zero] at h
  exact h.trans (own_start he p v hp G hG ω)

theorem state_norm_lt_four {p : ℝ} (hp : 0 ≤ p) (hp3 : p ≤ 3) :
    ‖state p 0‖ < 4 := by
  apply (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 4)).mpr
  intro c
  rcases c with c | (c | (c | c))
  · norm_num [state]
  · fin_cases c <;> norm_num [state]
  · rcases c with ⟨i, b, a⟩; fin_cases i <;> norm_num [state]
  · rcases c with ⟨i, l⟩; fin_cases i
    · simpa [state, Real.norm_eq_abs, abs_of_nonneg hp] using lt_of_le_of_lt hp3 (by norm_num)
    · norm_num [state]

/-- The two preparations use the same bounded stopping time, the first
exit of either full state from the radius-four ball, capped at one. -/
def pairStop {e : ℝ} (he : 0 < e) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) : ℝ≥0 :=
  min (stopTime (exitTime (ownState he 1 0 (by norm_num) G hG) 4 ω) 1)
    (stopTime (exitTime (ownState he 2 0 (by norm_num) G hG) 4 ω) 1)

theorem pairStop_stopping {e : ℝ} (he : 0 < e) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    IsStoppingTime G.filtration (fun ω ↦ (pairStop he G hG ω : WithTop ℝ≥0)) := by
  simp only [pairStop, WithTop.coe_min]
  exact (isStoppingTime_stopTime (isStoppingTime_exitTime
    (ownState_adapted he 1 0 (by norm_num) G hG)
    (ownState_continuous he 1 0 (by norm_num) G hG) 4) 1).min
    (isStoppingTime_stopTime (isStoppingTime_exitTime
      (ownState_adapted he 2 0 (by norm_num) G hG)
      (ownState_continuous he 2 0 (by norm_num) G hG) 4) 1)

theorem pairStop_bounds {e : ℝ} (he : 0 < e) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) :
    0 < pairStop he G hG ω ∧ pairStop he G hG ω ≤ 1 := by
  refine ⟨lt_min ?_ ?_, (min_le_left _ _).trans (stopTime_le _ _)⟩
  · apply boundedExit_pos (ownState_continuous he 1 0 (by norm_num) G hG ω) _ zero_lt_one
    rw [ownState_zero]
    exact state_norm_lt_four (by norm_num) (by norm_num)
  · apply boundedExit_pos (ownState_continuous he 2 0 (by norm_num) G hG ω) _ zero_lt_one
    rw [ownState_zero]
    exact state_norm_lt_four (by norm_num) (by norm_num)

theorem pairStop_state_bound {e : ℝ} (he : 0 < e) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (p : ℝ) (hp : p = 1 ∨ p = 2)
    (hp0 : 0 ≤ p) {t : ℝ≥0} (ht : t ≤ pairStop he G hG ω) :
    ‖ownState he p 0 hp0 G hG t ω‖ ≤ 4 := by
  rcases hp with rfl | rfl
  · apply norm_le_before_boundedExit (ownState_continuous he 1 0 hp0 G hG ω) _
      (ht.trans (min_le_left _ _))
    rw [ownState_zero]
    exact (state_norm_lt_four (by norm_num) (by norm_num)).le
  · apply norm_le_before_boundedExit (ownState_continuous he 2 0 hp0 G hG ω) _
      (ht.trans (min_le_right _ _))
    rw [ownState_zero]
    exact (state_norm_lt_four (by norm_num) (by norm_num)).le

theorem valueRate_bound : ∃ K : ℝ≥0, ∀ s : MindState (Fin 2) 1 Unit Unit,
    ‖s‖ ≤ 4 → ‖valueRate s‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : MindState (Fin 2) 1 Unit Unit) 4
    ).exists_bound_of_continuousOn valueRate_continuous.continuousOn
  refine ⟨⟨max K 0, le_max_right _ _⟩, fun s hs ↦ ?_⟩
  exact (hK s (by simpa [Metric.mem_closedBall, dist_zero_right] using hs)).trans
    (le_max_left _ _)

theorem own_value_equation {e : ℝ} (he : 0 < e) (p v : ℝ) (hp : 0 ≤ p)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (experiment he p v hp G hG).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : 0 ≤ t) :
    mindValue (((experiment he p v hp G hG).supportHistory ω).state t) 0 0 () =
      v + (∫ s in (0 : ℝ)..t,
        valueRate (((experiment he p v hp G hG).supportHistory ω).state s)) +
      (experiment he p v hp G hG).ownPath t.toNNReal ω (.inr (.inr (.inl (0, 0, ())))) := by
  let E := experiment he p v hp G hG
  let R := E.supportHistory ω
  have h := E.support_history_equation ω t ht (.inr (.inr (.inl (0, 0, ()))))
  dsimp only at h
  rw [own_start, E.own_driver_eq hω] at h
  simp only [add_zero] at h
  change R.state t _ = _
  rw [h]
  congr 2
  apply intervalIntegral.integral_congr
  intro s _
  exact canonical_valueRate e (R.state s) (R.realPath s).property (R.input s)
    (R.pulse s) (own_primary he p v hp G hG ω hω s)

theorem payment_row_bound (e : ℝ) : ∀ z ∈ instanceArgumentDomain,
    ∑ j, ((mind e).amplitude z (.inr (.inr (.inl (0, 0, ())))) j) ^ 2 ≤ e ^ 2 := by
  intro z _
  simp [mind, RationalMind.toInstance, data, apply_ite]

/-- The stopped mean slope is derived on the actual own-noise run.
The common stop, its positivity, the domination and the innovation mean
are all discharged from this preparation. -/
theorem pair_mean_slope {e : ℝ} (he : 0 < e) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (p : ℝ) (hp : p = 1 ∨ p = 2) (hp0 : 0 ≤ p) :
    HasDerivWithinAt
      (fun t : ℝ ↦ ∫ ω, mindValue
        (((experiment he p 0 hp0 G hG).supportHistory ω).state
          (min t (pairStop he G hG ω : ℝ))) 0 0 () ∂G.μ)
      p (Ici 0) 0 := by
  let := G.probability
  let E := experiment he p 0 hp0 G hG
  let τ := pairStop he G hG
  let f : ℝ → Ω → ℝ := fun t ω ↦ valueRate (ownState he p 0 hp0 G hG t.toNNReal ω)
  have hτ : Measurable τ := by
    convert (pairStop_stopping he G hG).measurable'.untopA using 1
    funext ω
    rfl
  have hτr : Measurable (fun ω ↦ (τ ω : ℝ)) := measurable_coe_nnreal_real.comp hτ
  have hc (ω) : Continuous fun t ↦ f t ω :=
    valueRate_continuous.comp ((ownState_continuous he p 0 hp0 G hG ω).comp (by fun_prop))
  have hf : Measurable (Function.uncurry f) := by
    apply measurable_uncurry_of_continuous_of_measurable hc
    intro t
    exact valueRate_continuous.measurable.comp
      (((ownState_adapted he p 0 hp0 G hG t.toNNReal).measurable).mono
        (G.filtration.le _) le_rfl)
  obtain ⟨K, hK⟩ := valueRate_bound
  have hb (ω) (s : ℝ) (hs : s ≤ (τ ω : ℝ)) : ‖f s ω‖ ≤ K :=
    hK _ (pairStop_state_bound he G hG ω p hp hp0
      (Real.toNNReal_le_iff_le_coe.mpr hs))
  have hpos (ω) : 0 < (τ ω : ℝ) := (pairStop_bounds he G hG ω).1
  have hd := stoppedPrimitive_mean_derivative (μ := G.μ) hf hc hτr
    (Eventually.of_forall hpos) K (Eventually.of_forall hb)
  have hf0 (ω) : f 0 ω = p := by
    simp [f, ownState_zero, valueRate_prepared]
  have hd' : HasDerivAt (fun t ↦ ∫ ω, (∫ s in (0 : ℝ)..min t (τ ω : ℝ), f s ω) ∂G.μ)
      p 0 := by simpa [hf0] using hd.2
  apply hd'.hasDerivWithinAt.congr
  · intro t ht
    let θ : Ω → ℝ≥0 := fun ω ↦ (min t (τ ω : ℝ)).toNNReal
    have hθeq (ω) : θ ω = min t.toNNReal (τ ω) := by
      apply NNReal.coe_injective
      rw [NNReal.coe_min, Real.coe_toNNReal t ht]
      exact Real.coe_toNNReal _ (le_min ht (τ ω).coe_nonneg)
    have hθ : IsStoppingTime G.filtration (fun ω ↦ (θ ω : WithTop ℝ≥0)) := by
      simp_rw [hθeq, WithTop.coe_min]
      exact
        (isStoppingTime_const G.filtration t.toNNReal).min (pairStop_stopping he G hG)
    have hθH : ∀ᵐ ω ∂G.μ, θ ω ≤ E.horizon := Eventually.of_forall fun ω ↦
      (Real.toNNReal_le_iff_le_coe.mpr (min_le_right _ _)).trans (pairStop_bounds he G hG ω).2
    have hm := E.ownPath_stopped_mean (.inr (.inr (.inl (0, 0, ()))))
      (payment_row_bound e) θ hθ hθH
    change Integrable _ G.μ ∧ (∫ ω, E.ownPath (θ ω) ω
      (.inr (.inr (.inl (0, 0, ())))) ∂G.μ) = 0 at hm
    have hi : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..min t (τ ω : ℝ), f s ω) G.μ := by
      apply (integrable_const ((K : ℝ) * |t|)).mono'
        (stoppedPrimitive_measurable hf hτr t).aestronglyMeasurable
      apply Eventually.of_forall
      intro ω
      have hl := (stoppedPrimitive_lipschitz (hc ω) (τ ω) K (hb ω)).dist_le_mul t 0
      simpa [min_eq_left (hpos ω).le, Real.dist_eq, Real.norm_eq_abs] using hl
    have heq : (fun ω ↦ mindValue ((E.supportHistory ω).state (min t (τ ω : ℝ))) 0 0 ())
        =ᵐ[G.μ] fun ω ↦ (∫ s in (0 : ℝ)..min t (τ ω : ℝ), f s ω) +
          E.ownPath (θ ω) ω (.inr (.inr (.inl (0, 0, ())))) := by
      filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hω
      simp only [f, ownState_eq]
      simpa only [zero_add] using own_value_equation he p 0 hp0 G hG ω hω
        (min t (τ ω : ℝ)) (le_min ht (τ ω).coe_nonneg)
    rw [integral_congr_ae heq, integral_add hi hm.1, hm.2, add_zero]
  · have hzero : (fun ω ↦ mindValue ((E.supportHistory ω).state
        (min 0 (τ ω : ℝ))) 0 0 ()) = fun _ ↦ (0 : ℝ) := by
      funext ω
      rw [min_eq_left (τ ω).coe_nonneg, own_start]
      rfl
    change (∫ ω, mindValue ((E.supportHistory ω).state (min 0 (τ ω : ℝ))) 0 0 () ∂G.μ) = _
    rw [hzero, integral_zero]
    symm
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun ω ↦ by simp

/-- An open neighbourhood of the full overforecast preparation has
strictly negative complete III drift at every primary-one input. -/
theorem overforecast_neighbourhood : ∃ r : ℝ≥0, 0 < r ∧
    ∀ s : MindState (Fin 2) 1 Unit Unit, ‖s - state 1 2‖ ≤ r → valueRate s < 0 := by
  have hn : {s | valueRate s < 0} ∈ 𝓝 (state 1 2) := by
    apply (isOpen_Iio.preimage valueRate_continuous).mem_nhds
    change valueRate (state 1 2) < 0
    rw [valueRate_prepared]
    norm_num
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨⟨r / 2, by positivity⟩, ?_, fun s hs ↦ hball ?_⟩
  · change (0 : ℝ) < r / 2
    positivity
  · change dist s (state 1 2) < r
    rw [dist_eq_norm]
    exact hs.trans_lt (by change r / 2 < r; linarith)

/-- The finite stopped neighbourhood and its positive-probability
initial residence are constructed. A joint Brownian tube of radius one
on [0,1] supplies positive probability; continuity and a countable cover
extract a deterministic positive residence time within that tube. -/
theorem overforecast_stopped {e : ℝ} (he : 0 < e) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∃ r : ℝ≥0, ∃ τ : Ω → ℝ≥0, ∃ δ : ℝ,
      0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧
      IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧
      (∀ ω, 0 < τ ω ∧ τ ω ≤ 1) ∧
      (∀ ω t, t ≤ τ ω → ‖ownState he 1 2 (by norm_num) G hG t ω - state 1 2‖ ≤ r) ∧
      (∀ ω, (experiment he 1 2 (by norm_num) G hG).own.data.toPhysicalNoiseData.Good ω →
        ∀ t : ℝ≥0, t ≤ τ ω →
          assembledDrift ((experiment he 1 2 (by norm_num) G hG).supportHistory ω).data
            (((experiment he 1 2 (by norm_num) G hG).supportHistory ω).input t)
            (((experiment he 1 2 (by norm_num) G hG).supportHistory ω).pulse t)
            (((experiment he 1 2 (by norm_num) G hG).supportHistory ω).state t)
              (.inr (.inr (.inl (0, 0, ())))) < 0) ∧
      0 < G.μ {ω | (experiment he 1 2 (by norm_num) G hG).own.data.toPhysicalNoiseData.Good ω ∧
        (∀ j t, t ≤ 1 → |G.brownian j t ω| < 1) ∧ δ < (τ ω : ℝ)} := by
  let E := experiment he 1 2 (by norm_num) G hG
  obtain ⟨r, hr, hneg⟩ := overforecast_neighbourhood
  let Z : ℝ≥0 → Ω → Coord → ℝ := fun t ω ↦
    ownState he 1 2 (by norm_num) G hG t ω - state 1 2
  have hc (ω) : Continuous fun t ↦ Z t ω :=
    (ownState_continuous he 1 2 (by norm_num) G hG ω).sub continuous_const
  have ha : StronglyAdapted G.filtration Z := fun t ↦
    (ownState_adapted he 1 2 (by norm_num) G hG t).sub stronglyMeasurable_const
  have h0 (ω) : ‖Z 0 ω‖ = 0 := by simp [Z, ownState_zero]
  let τ : Ω → ℝ≥0 := fun ω ↦ stopTime (exitTime Z r ω) 1
  have ht : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)) :=
    isStoppingTime_stopTime (isStoppingTime_exitTime ha hc r) 1
  have hp (ω) : 0 < τ ω ∧ τ ω ≤ 1 :=
    ⟨boundedExit_pos (hc ω) (by rw [h0]; exact hr) zero_lt_one, stopTime_le _ _⟩
  have hb (ω) (t : ℝ≥0) (htt : t ≤ τ ω) : ‖Z t ω‖ ≤ r :=
    norm_le_before_boundedExit (hc ω) (by rw [h0]; exact r.coe_nonneg) htt
  have htube : 0 < G.μ {ω | ∀ j t, t ≤ 1 → |G.brownian j t ω| < 1} := by
    simpa using BrownianTube.joint_brownian_translatedTube G.isBrownian G.joint_independent
      (fun _ _ ↦ 0) (fun _ ↦ continuous_const) (fun _ ↦ rfl) 1 (fun _ ↦ 1)
      (fun _ ↦ zero_lt_one)
  let A := {ω | E.own.data.toPhysicalNoiseData.Good ω ∧
    ∀ j t, t ≤ 1 → |G.brownian j t ω| < 1}
  have hA : 0 < G.μ A := htube.trans_le (measure_mono_ae (by
    filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData]
      with ω hω hx using ⟨hω, hx⟩))
  obtain ⟨δ, hδ, hδ1, hprob⟩ := positive_event_before_positive_time hA
    (fun ω ↦ (τ ω : ℝ)) (fun ω ↦ (hp ω).1)
  refine ⟨r, τ, δ, hr, hδ, hδ1, ht, hp, hb, ?_, ?_⟩
  · intro ω hω t htt
    let R := E.supportHistory ω
    have hv := canonical_valueRate e (R.state t) (R.realPath t).property
      (R.input t) (R.pulse t) (own_primary he 1 2 (by norm_num) G hG ω hω t)
    change assembledDrift (canonicalPresenceData (mind e).drift)
      (R.input t) (R.pulse t) (R.state t) _ < 0
    rw [hv]
    apply hneg
    change ‖((experiment he 1 2 (by norm_num) G hG).supportHistory ω).state (t : ℝ) -
      state 1 2‖ ≤ r
    rw [← ownState_eq, Real.toNNReal_coe]
    exact hb ω t htt
  · exact hprob.trans_le (measure_mono (fun _ h ↦ ⟨h.1.1, h.1.2, h.2⟩))

theorem prepared_active {e : ℝ} (he : 0 < e) (p v : ℝ) (hp : 0 < p)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    InstanceAdmission (mind e) ∧
    (mind e).gain (fun _ _ ↦ 0) < (mind e).gain (fun _ _ ↦ 1) ∧
    (∀ i, 0 < (mind e).presence (mindTrace (state p v) i)) ∧
    (∀ c, 0 < (mind e).reads.guards c (physicalState p v hp.le) 0 ∧
      (mind e).reads.scores c (physicalState p v hp.le) 1 <
        (mind e).reads.scores c (physicalState p v hp.le) 0) ∧
    (∀ ω (H : ℝ≥0) c,
      ((((experiment he p v hp.le G hG).supportHistory ω).native H c).search 0).event =
      some (0, 0)) ∧
    (∀ᵐ ω ∂G.μ, (∀ t, ((experiment he p v hp.le G hG).supportHistory ω).input t 1 = 1) ∧
      0 < assembledDrift ((experiment he p v hp.le G hG).supportHistory ω).data
        (((experiment he p v hp.le G hG).supportHistory ω).input 0)
        (((experiment he p v hp.le G hG).supportHistory ω).pulse 0)
        (((experiment he p v hp.le G hG).supportHistory ω).state 0) (.inl (0, 0))) := by
  refine ⟨admission he, ?_, ?_, ?_, own_onset he p v hp.le G hG, ?_⟩
  · rw [(mechanisms e).1, (mechanisms e).2.1]
    norm_num
  · intro i
    rw [(mechanisms e).2.2.1]
    fin_cases i
    · simpa [mindTrace, state] using hp
    · norm_num [mindTrace, state]
  · intro c
    rw [(initial_reads e p v hp.le c 0).1, (initial_reads e p v hp.le c 0).2,
      (initial_reads e p v hp.le c 1).2]
    cases c <;> norm_num
  · filter_upwards [physicalBrownian_good_ae
      (experiment he p v hp.le G hG).own.data.toPhysicalNoiseData] with ω hω
    refine ⟨own_primary he p v hp.le G hG ω hω, ?_⟩
    rw [own_input he p v hp.le G hG ω hω, own_pulse, own_start]
    change 0 < assembledDrift (canonicalPresenceData (mind e).drift)
      input focus (state p v) (.inl (0, 0))
    rw [relation_drift e p v hp.le]
    exact mul_pos hp (lt_of_lt_of_le zero_lt_one
      (le_add_of_nonneg_right (le_min (abs_nonneg _) zero_le_one)))

theorem pair_means_differ {e : ℝ} (he : 0 < e) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    (fun t : ℝ ↦ ∫ ω, mindValue
      (((experiment he 1 0 (by norm_num) G hG).supportHistory ω).state
        (min t (pairStop he G hG ω : ℝ))) 0 0 () ∂G.μ) ≠
    (fun t : ℝ ↦ ∫ ω, mindValue
      (((experiment he 2 0 (by norm_num) G hG).supportHistory ω).state
        (min t (pairStop he G hG ω : ℝ))) 0 0 () ∂G.μ) := by
  intro heq
  have h1 := pair_mean_slope he G hG 1 (Or.inl rfl) (by norm_num)
  have h2 := pair_mean_slope he G hG 2 (Or.inr rfl) (by norm_num)
  rw [heq] at h1
  have h := (h1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (h2.derivWithin (uniqueDiffWithinAt_Ici 0))
  norm_num at h

end
end MindFormal.PaymentMind
