import MindFormal.Run.PhysicalBrownianRun
import MindFormal.Run.CoupledHorizon
import MindFormal.Run.PhysicalRestart
import MindFormal.Tools.StateNoise
import MindFormal.Tools.PredictableVersion
set_option linter.style.header false

/-!
02.12: the admitted mind's run with noise that depends on the state. The run takes the case
`stateCase` (`Tools/StateNoise`): its noise is the driver `Σₖ ∫ σᵢₖ(s, X_s) dBᵏ` read at the state
`X` of a reflected equation. When that equation's drift, along its own state and up to a time `a`,
is the mind's drift read at the state's own native records (its world input from the strict-past
action record, its focus pulse from the focus record), the run equals the state up to `a`: the
state, restricted to `[0, a]`, solves the run's fixed-history equation with its own records, and
the run is the unique such path (`physical_coupled_unique`).
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-! ### The physical retraction -/

/-- 02.12: the physical retraction of a state: activities and traces at least zero, learned
coordinates unchanged. -/
def physicalRetract (x : MindState (Fin N) n T Λ) : PhysicalState N n T Λ :=
  ⟨fun k ↦ match k with
    | .inl ij => x (.inl ij)
    | .inr (.inl i) => max (x (.inr (.inl i))) 0
    | .inr (.inr (.inl iba)) => x (.inr (.inr (.inl iba)))
    | .inr (.inr (.inr il)) => max (x (.inr (.inr (.inr il)))) 0,
   fun _ ↦ le_max_right _ _, fun _ _ ↦ le_max_right _ _⟩

omit [Fintype T] [Fintype Λ] in
theorem continuous_physicalRetract :
    Continuous (physicalRetract (N := N) (n := n) (T := T) (Λ := Λ)) := by
  refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
  rcases k with ij | (i | (iba | il))
  · exact continuous_apply _
  · exact (continuous_apply _).max continuous_const
  · exact continuous_apply _
  · exact (continuous_apply _).max continuous_const

omit [Fintype T] [Fintype Λ] in
theorem physicalRetract_of_physical {x : MindState (Fin N) n T Λ} (hx : PhysicalMindState x) :
    (physicalRetract x).val = x := by
  funext k
  rcases k with ij | (i | (iba | il))
  · rfl
  · exact max_eq_left (hx.1 i)
  · rfl
  · exact max_eq_left (hx.2 il.1 il.2)

/-! ### The state as a path, and its native records -/

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]

/-- 02.12: a process with continuous paths, read on the horizon `[0, H]`. -/
def processPath {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ} (hX : ∀ ω, Continuous fun t ↦ X t ω)
    (H : ℝ≥0) (ω : Ω) : C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ) :=
  ⟨fun t ↦ X (Real.toNNReal t) ω,
    (hX ω).comp (continuous_real_toNNReal.comp continuous_subtype_val)⟩

/-! ### The pathwise step -/

/-- 02.12: a continuous state path read through the physical retraction. -/
def retractPath {H : ℝ} (z : C(HorizonTime H, MindState (Fin N) n T Λ)) :
    C(HorizonTime H, PhysicalState N n T Λ) :=
  ⟨fun t ↦ physicalRetract (z t), continuous_physicalRetract.comp z.continuous⟩

/-- **02.12, the pathwise identification.** Let `z` be the zero-floor reflection of a path `F`
which, up to a time `a` of the horizon, is the run's start plus the integral of a rate `β` plus the
run's driver; and let `β`, at almost every time of `(0, a]`, be the mind's drift (on real
coordinates, `extendMindData`) at `z` read at the world input and focus pulse of `z`'s own native
records (through the physical retraction). Then `z` is physical up to `a`, so `β` is the mind's
own drift there, and `z` equals the run up to `a`. -/
theorem run_eq_of_drift_records {H : ℝ} (D : PhysicalCouplingData H N n T Λ)
    (z F : C(HorizonTime H, MindState (Fin N) n T Λ)) (hz : z = productReflection mindFloor F)
    (aT : HorizonTime H) (β : ℝ → MindState (Fin N) n T Λ)
    (hβi : IntervalIntegrable β volume 0 (aT : ℝ))
    (hF : ∀ t : HorizonTime H, t ≤ aT →
      F t = D.start.val + (∫ x in (0 : ℝ)..(t : ℝ), β x) + D.driver t)
    (hβ : ∀ᵐ x, x ∈ Ioc (0 : ℝ) aT → β x = assembledDrift (extendMindData D.data)
      (D.world.input (nativeActionHistory (D.observe (retractPath z) false)) x)
      (historyPulse (D.pause true) (nativeActionHistory (D.observe (retractPath z) true)) x)
      (z.IccExtend D.horizon_nonneg x)) :
    ∀ t : HorizonTime H, t ≤ aT → PhysicalMindState (z t) ∧ (D.coupledPath t).val = z t := by
  set ha := aT.property.1
  set xr := retractPath z
  set rec : ClockHistories N := fun c ↦
    ⟨nativeActionHistory (D.observe xr c), nativeActionHistory_chronological _⟩
  set za := prefixPath aT z
  set w := prefixPath aT D.driver
  set u := D.world.input (rec false).val
  set q := historyPulse (D.pause true) (rec true).val
  set fe : ℝ → MindState (Fin N) n T Λ := fun x ↦
    assembledDrift (extendMindData D.data) (u x) (q x) (za.IccExtend ha x)
  -- the rate is the drift along `z`, almost everywhere on `(0, a]`
  have hfβ : ∀ᵐ x, x ∈ Set.uIoc (0 : ℝ) aT → β x = fe x := by
    filter_upwards [hβ] with x hx hxI
    rw [uIoc_of_le ha] at hxI
    rw [hx hxI]
    change _ = assembledDrift (extendMindData D.data) (u x) (q x) (za.IccExtend ha x)
    rw [prefixPath_extend D.horizon_nonneg aT z x ⟨hxI.1.le, hxI.2⟩]
  have hfei : IntervalIntegrable fe volume 0 aT :=
    hβi.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 hfβ)
  have hint : ∀ t : HorizonTime (aT : ℝ), ∫ x in (0 : ℝ)..(t : ℝ), β x
      = ∫ x in (0 : ℝ)..(t : ℝ), fe x := fun t ↦ by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hfβ] with x hx hxt
    refine hx ?_
    rw [uIoc_of_le ha]
    rw [uIoc_of_le t.property.1] at hxt
    exact ⟨hxt.1, hxt.2.trans t.property.2⟩
  -- on `[0, a]` the reflected path is the reflected forcing of the drift along it
  have hforce : forcingInput ha fe hfei D.start.val w = prefixPath aT F := by
    ext t i
    have h := hF (prefixTime aT t) t.property.2
    change D.start.val i + (∫ x in (0 : ℝ)..(t : ℝ), fe x) i + w t i = F (prefixTime aT t) i
    rw [h, ← hint t]
    rfl
  have hzae : reflectedForcing ha mindFloor fe hfei D.start.val w = za := by
    rw [reflectedForcing, hforce, productReflection_prefix, ← hz]
  -- the path is physical up to `a`
  have htrace := assembledSolution_trace_properties (extendMindData D.data) ha u q D.start.val
    w za hfei hzae (fun t ↦ D.driver_trace (prefixTime aT t)) D.rate_nonneg D.start.property.2
  have hphys : ∀ t, PhysicalMindState (za t) := by
    intro t
    refine ⟨fun i ↦ ?_, fun i l ↦ (htrace t i l).1⟩
    have := (productReflection_coordinates mindFloor (forcingInput ha fe hfei D.start.val w) t
      (.inr (.inl i))).1 rfl
    rw [← hzae]
    exact this
  -- so the rate is the mind's own drift
  set f : ℝ → MindState (Fin N) n T Λ := fun x ↦
    assembledDrift D.data (u x) (q x) (za.IccExtend ha x)
  have hfe : EqOn fe f (Icc 0 aT) := by
    intro x hx
    change assembledDrift (extendMindData D.data) (u x) (q x) (za.IccExtend ha x)
      = assembledDrift D.data (u x) (q x) (za.IccExtend ha x)
    rw [show za.IccExtend ha x = za ⟨x, hx⟩ from Set.IccExtend_val ha za ⟨x, hx⟩]
    refine extendMindData_drift_eq D.data (u x) (q x) (za ⟨x, hx⟩) ?_ (fun i ↦ ?_)
      (fun i l ↦ (htrace ⟨x, hx⟩ i l).1)
    · change 0 ≤ D.world.read (max x 0) (actionPast (max x 0) (rec false).val)
      rw [max_eq_left hx.1]
      exact D.world.nonnegative _ (rec false).property x ⟨hx.1, hx.2.trans aT.property.2⟩
    · change historyPulse (D.pause true) (rec true).val x i ∈ ({0, 1} : Set ℝ)
      unfold historyPulse
      split_ifs <;> simp
  have hfi : IntervalIntegrable f volume 0 aT := by
    refine hfei.congr fun x hx ↦ ?_
    rw [uIoc_of_le ha] at hx
    exact hfe ⟨hx.1.le, hx.2⟩
  have hza : reflectedForcing ha mindFloor f hfi D.start.val w = za :=
    (reflectedForcing_congr_on ha mindFloor fe f hfei hfi _ _ hfe).symm.trans hzae
  -- the restricted retraction is the path, and it solves the fixed-history equation
  have hxa : ∀ t, ((prefixPath aT xr) t).val = za t := fun t ↦
    physicalRetract_of_physical (hphys t)
  have hval : physicalPathValue (prefixPath aT xr) = za := by
    ext t
    exact congrFun (hxa t) _
  have hstart : za ⟨0, le_rfl, ha⟩ = D.start.val := by
    rw [← hza]
    change productReflection mindFloor (forcingInput ha f hfi D.start.val w) ⟨0, le_rfl, ha⟩ = _
    rw [productReflection_initial ha mindFloor _ fun i hi ↦ ?_]
    · change D.start.val + (∫ x in (0 : ℝ)..(0 : ℝ), f x) + w ⟨0, le_rfl, ha⟩ = _
      rw [intervalIntegral.integral_same, add_zero]
      change D.start.val + D.driver ⟨0, le_rfl, D.horizon_nonneg⟩ = _
      rw [D.driver_zero, add_zero]
    · change 0 ≤ (D.start.val + (∫ x in (0 : ℝ)..(0 : ℝ), f x) + w ⟨0, le_rfl, ha⟩) i
      rw [intervalIntegral.integral_same, add_zero]
      change 0 ≤ (D.start.val + D.driver ⟨0, le_rfl, D.horizon_nonneg⟩) i
      rw [D.driver_zero, add_zero]
      rcases i with ij | (i | (iba | il))
      · simp [mindFloor] at hi
      · exact D.start.property.1 i
      · simp [mindFloor] at hi
      · simp [mindFloor] at hi
  have hfix : PhysicalFixedSolution ha D.data u q D.start.val w
      (physicalPathValue (prefixPath aT xr)) := by
    rw [hval]
    exact ⟨hstart, hphys, hfi, hza⟩
  -- carried to the restricted data and its own restricted records
  have hpast := physical_prefix_history_past D aT xr rec (fun _ ↦ rfl)
  have hfix' := physicalSolution_data_before_transfer ha D.data u q
    ((D.prefix aT).world.input (D.prefixHistories aT xr false).val)
    (historyPulse ((D.prefix aT).pause true) (D.prefixHistories aT xr true).val)
    (physicalWorld_input_before D.world _ _ (hpast false))
    (fun t ht ↦ historyPulse_before _ _ _ (hpast true) ht.2) D.start.val w _ hfix
  have hcs : PhysicalCoupledSolution (D.prefix aT) (prefixPath aT xr) (D.prefixHistories aT xr) :=
    ⟨hfix', fun _ ↦ rfl⟩
  have huniq := (physical_coupled_unique (D.prefix aT) _ _ hcs).2
  rw [← (physical_coupled_horizon D aT).1] at huniq
  intro t ht
  set t' : HorizonTime (aT : ℝ) := ⟨t, t.property.1, ht⟩
  have h1 : prefixTime aT t' = t := rfl
  have hp := hphys t'
  have hc := congrArg (fun x : C(HorizonTime (aT : ℝ), PhysicalState N n T Λ) ↦ (x t').val) huniq
  refine ⟨hp, ?_⟩
  rw [← h1]
  change (D.coupledPath (prefixTime aT t')).val = za t'
  rw [← hxa t']
  exact hc.symm

/-! ### The run is the state -/

omit mΩ in
/-- An almost-everywhere statement in nonnegative time holds at almost every nonnegative real. -/
theorem ae_real_of_ae_timeMeasure {P : ℝ≥0 → Prop} (h : ∀ᵐ s ∂timeMeasure, P s) :
    ∀ᵐ x : ℝ, 0 ≤ x → P x.toNNReal := by
  have he := MathFin.ItoIntegralL2.measurableEmbedding_nnrealCoe
  have h1 : ∀ᵐ x ∂(Measure.map ((↑) : ℝ≥0 → ℝ) timeMeasure), P x.toNNReal :=
    he.ae_map_iff.2 (by simpa only [Real.toNNReal_coe] using h)
  rw [timeMeasure, he.map_comap] at h1
  filter_upwards [(ae_restrict_iff' he.measurableSet_range).1 h1] with x hx hx0
  exact hx ⟨x.toNNReal, Real.coe_toNNReal x hx0⟩

variable (S : PhysicalNoiseData Ω N n T Λ J
  (ItoFiltration.stateCase Ω (CoordinateIndex (Fin N) n T Λ) J))

/-- 02.12: the run's noise data in the state-dependent case. -/
abbrev stateData : ItoFiltration.StateNoise S.μ S.filtration (CoordinateIndex (Fin N) n T Λ) J :=
  S.noise

theorem continuous_state (ω : Ω) : Continuous fun t ↦ (stateData S).state t ω :=
  haveI := (stateData S).probability
  (stateData S).state_spec.1.1 ω

/-- 02.12: the state of the reflected equation on its horizon, as a path. -/
def statePath (ω : Ω) :
    C(HorizonTime ((stateData S).horizon : ℝ), MindState (Fin N) n T Λ) :=
  processPath (continuous_state S) (stateData S).horizon ω

/-- 02.12: the state's own native records, read through the physical retraction with the run's
guards, scores and pauses. -/
def stateRecords (ω : Ω) (c : Bool) : FiniteActionHistory (Fin N) :=
  nativeActionHistory (((S.globalData ω).toFinite (stateData S).horizon).observe
    (retractPath (statePath S ω)) c)

/-- **02.12, the run is the state, path by path.** In the state-dependent case, let the state's
equation reflect at the mind's floor and start at the run's start, and at almost every positive time
at which a condition `P` holds let its drift along the state be the mind's drift read at the state's
own native records: the world input from the strict-past action record, the focus pulse from the
focus record. Then almost surely, up to every time `a` within the horizon such that `P` holds at
every positive time up to `a`, the state is physical and the run is the state; the run's noise is
the state's driver. -/
theorem run_eq_state_on (hR : (stateData S).reflect = PathReflection.floor mindFloor)
    (hstart : ∀ ω, (stateData S).start ω = (S.start ω).val) (P : ℝ≥0 → Ω → Prop)
    (hdrift : ∀ᵐ ω ∂S.μ, ∀ᵐ s ∂timeMeasure, 0 < s → P s ω →
      (stateData S).coeff.drift (s, ω) ((stateData S).state s ω) =
        assembledDrift (extendMindData S.data)
        (strictPastInput S.world s (stateRecords S ω false) ω)
        (historyPulse (S.pause true) (stateRecords S ω true) s) ((stateData S).state s ω)) :
    ∀ᵐ ω ∂S.μ, ∀ a ≤ (stateData S).horizon, (∀ s, 0 < s → s ≤ a → P s ω) →
      ∀ t ≤ a, PhysicalMindState ((stateData S).state t ω) ∧
        ((S.globalData ω).path t).val = (stateData S).state t ω := by
  have := (stateData S).probability
  set R := stateData S
  set H := R.horizon
  obtain ⟨⟨hc, hadp, -, -⟩, -, -⟩ := R.state_spec
  have hXp : StronglyMeasurable[S.filtration.predictable] fun z : ℝ≥0 × Ω ↦ R.state z.1 z.2 :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous hadp
      fun ω _ ↦ (hc ω).continuousWithinAt
  set b : ℝ≥0 × Ω → MindState (Fin N) n T Λ := fun y ↦ R.coeff.drift y (R.state y.1 y.2)
  have hb : Measurable b := (R.coeff.stronglyMeasurable_drift hXp.measurable).measurable.mono
    S.filtration.predictable_le_prod le_rfl
  -- along each path the drift is bounded up to the horizon
  have hbd : ∀ ω, ∃ C : ℝ, ∀ s ≤ H, ‖b (s, ω)‖ ≤ C := fun ω ↦ by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := H)).exists_bound_of_continuousOn
      (hc ω).continuousOn
    exact ⟨R.coeff.K * (1 + M), fun s hs ↦ (R.coeff.drift_growth _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (hM s ⟨zero_le, hs⟩) 1) R.coeff.K.coe_nonneg)⟩
  have hint : ∀ ω, IntegrableOn (fun s ↦ b (s, ω)) (Ioc 0 H) timeMeasure := fun ω ↦ by
    obtain ⟨C, hC⟩ := hbd ω
    refine Measure.integrableOn_of_bounded (M := C) ?_
      (hb.comp measurable_prodMk_right).aestronglyMeasurable ?_
    · rw [MathFin.ItoIntegralL2.timeMeasure_Ioc]
      exact ENNReal.ofReal_ne_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hC s hs.2
  filter_upwards [R.state_eq_reflectPath, physicalBrownian_global_identification S, hdrift,
    physicalBrownian_good_ae S] with ω hX hG hd hgood a ha hPa
  obtain ⟨hdrv, hread, hpath, -⟩ := hG
  set D := (S.globalData ω).toFinite H
  set z := statePath S ω
  set p : ℝ≥0 → MindState (Fin N) n T Λ := fun s ↦
    R.start ω + driftPath b H s ω + R.driverPath s ω
  have hp : Continuous p :=
    (continuous_const.add (continuous_driftPath H (hint ω))).add hgood.1
  set aT : HorizonTime (H : ℝ) := ⟨a, a.property, by exact_mod_cast ha⟩
  set β : ℝ → MindState (Fin N) n T Λ := fun x ↦ b (x.toNNReal, ω)
  -- the state is the floor reflection of its forcing
  have hz : z = productReflection mindFloor (toHorizon H p hp) := by
    ext t i
    have h1 := hX (Real.toNNReal t)
    rw [reflectPath_of_continuous _ _ hp, hR] at h1
    have h2 : horizonPoint H (Real.toNNReal t) = t := by
      refine Subtype.ext ?_
      change ((min (Real.toNNReal t) H : ℝ≥0) : ℝ) = t
      rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 t.property.2),
        Real.coe_toNNReal _ t.property.1]
    change R.state (Real.toNNReal t) ω i = _
    rw [h1, h2]
    rfl
  -- its forcing is the run's start, the integral of the drift and the run's driver
  have hF : ∀ t : HorizonTime (H : ℝ), t ≤ aT →
      toHorizon H p hp t = D.start.val + (∫ x in (0 : ℝ)..(t : ℝ), β x) + D.driver t := by
    intro t _
    have hmin : min (Real.toNNReal (t : ℝ)) H = Real.toNNReal t :=
      min_eq_left (Real.toNNReal_le_iff_le_coe.2 t.property.2)
    change R.start ω + driftPath b H (Real.toNNReal t) ω + R.driverPath (Real.toNNReal t) ω = _
    rw [hstart ω, driftPath, hmin, setIntegral_Ioc_timeMeasure, Real.coe_toNNReal _ t.property.1]
    congr 1
    have e : ∀ s : ℝ≥0, (s : ℝ) = t →
        (S.globalData ω).driver s = R.driverPath (Real.toNNReal t) ω := by
      intro s hs
      rw [hdrv, show s = Real.toNNReal t by rw [← hs, Real.toNNReal_coe]]
      rfl
    exact (e _ rfl).symm
  have hβi : IntervalIntegrable β volume 0 (aT : ℝ) := by
    obtain ⟨C, hC⟩ := hbd ω
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le aT.property.1]
    refine Measure.integrableOn_of_bounded (M := C) ?_
      (hb.comp (measurable_real_toNNReal.prodMk measurable_const)).aestronglyMeasurable ?_
    · exact measure_Ioc_lt_top.ne
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hC _ (Real.toNNReal_le_iff_le_coe.2 (hx.2.trans aT.property.2))
  -- the drift is the mind's drift at the state's own records
  have hβ : ∀ᵐ x, x ∈ Ioc (0 : ℝ) aT → β x = assembledDrift (extendMindData D.data)
      (D.world.input (nativeActionHistory (D.observe (retractPath z) false)) x)
      (historyPulse (D.pause true) (nativeActionHistory (D.observe (retractPath z) true)) x)
      (z.IccExtend D.horizon_nonneg x) := by
    filter_upwards [ae_real_of_ae_timeMeasure hd] with x hx hxI
    have hx0 : (0 : ℝ) ≤ x := hxI.1.le
    have hxc : ((x.toNNReal : ℝ≥0) : ℝ) = x := Real.coe_toNNReal x hx0
    have hxa := hx hx0 (Real.toNNReal_pos.2 hxI.1)
      (hPa _ (Real.toNNReal_pos.2 hxI.1) (Real.toNNReal_le_iff_le_coe.2 hxI.2))
    refine hxa.trans ?_
    have hxH : x ∈ Icc (0 : ℝ) H := ⟨hx0, hxI.2.trans aT.property.2⟩
    rw [show z.IccExtend D.horizon_nonneg x = z ⟨x, hxH⟩ from
      Set.IccExtend_val D.horizon_nonneg z ⟨x, hxH⟩]
    change assembledDrift (extendMindData S.data) _ _ _ = assembledDrift (extendMindData S.data)
      ((S.globalData ω).read (max x 0) (actionPast (max x 0) (stateRecords S ω false)))
      (historyPulse (S.pause true) (stateRecords S ω true) x) (R.state (Real.toNNReal x) ω)
    rw [hread, max_eq_left hx0, strictPastInput, hxc]
  have hrun := run_eq_of_drift_records D z (toHorizon H p hp) hz aT β hβi hF hβ
  intro t ht
  have htH : t ≤ H := ht.trans ha
  set t' : HorizonTime (H : ℝ) := ⟨t, t.property, by exact_mod_cast htH⟩
  have hzt : z t' = R.state t ω := by
    change R.state (Real.toNNReal (t : ℝ)) ω = R.state t ω
    rw [Real.toNNReal_coe]
  obtain ⟨h1, h2⟩ := hrun t' (by exact_mod_cast ht)
  rw [hzt] at h1 h2
  refine ⟨h1, ?_⟩
  rw [hpath H t htH]
  exact h2

end
end MindFormal
