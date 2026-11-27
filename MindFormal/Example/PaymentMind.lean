import MindFormal.Equations.RationalMind
import MindFormal.Equations.NativeComparison
import MindFormal.Run.PhysicalNativeReads
set_option linter.style.header false

/-! The common primitive instance for 24.16's overforecast and unequal
trace preparations. Both contents have positive activity and presence;
every nontrace row has its own strictly positive constant loading. -/
namespace MindFormal.PaymentMind
noncomputable section
open Set
open scoped BigOperators Topology

abbrev Coord := CoordinateIndex (Fin 2) 1 Unit Unit

def data : RationalMind 2 1 Unit Unit Coord where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1 / 20
  β := 1 / 2
  η := fun _ ↦ 1
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 1
  response := fun _ _ ↦ 1
  gainFloor := 1
  gainWeight := fun _ _ ↦ 1
  gainCap := 1
  sensed := Finset.univ
  primary := {1}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun _ _ ↦ 0
  outputs := fun i ↦ i = 0
  awarenessBar := 1 / 4
  attentionBar := 1 / 4
  actionBar := 1 / 2
  pause := fun _ ↦ 1
  loading := fun c j ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => if j = c then 1 else 0
  start := fun _ ↦ 0
  schedule := []

theorem admissible : data.Admissible := by
  constructor <;> norm_num [data, Fin.forall_fin_succ]

def mind (e : ℝ) := data.toInstance admissible e

theorem admission {e : ℝ} (he : 0 < e) : InstanceAdmission (mind e) :=
  data.admission admissible he

/-- The two parameters are the positive proxy trace and its entering value.
Activities, all links, the other trace and value, and all clocks are fixed. -/
def state (p v : ℝ) : MindState (Fin 2) 1 Unit Unit := fun c ↦ match c with
  | .inl _ => 0
  | .inr (.inl i) => if i = 0 then 1 else 1 / 2
  | .inr (.inr (.inl (i, _, _))) => if i = 0 then v else 0
  | .inr (.inr (.inr (i, _))) => if i = 0 then p else 1 / 2

theorem physical {p : ℝ} (hp : 0 ≤ p) (v : ℝ) : PhysicalMindState (state p v) := by
  constructor
  · intro i; fin_cases i <;> norm_num [mindActivity, state]
  · intro i l; fin_cases i
    · simpa [mindTrace, state] using hp
    · norm_num [mindTrace, state]

def physicalState (p v : ℝ) (hp : 0 ≤ p) : PhysicalState 2 1 Unit Unit :=
  ⟨state p v, physical hp v⟩

def input : Fin 2 → ℝ := ![0, 1]
def focus : Fin 2 → ℝ := ![1, 0]

theorem mechanisms (e : ℝ) :
    (mind e).gain (fun _ _ ↦ 0) = 1 ∧
    (mind e).gain (fun _ _ ↦ 1) = 2 ∧
    (∀ r, (mind e).presence r = r ()) ∧
    (∀ z b, (mind e).response z b = z b) ∧
    (∀ r, (mind e).residue r = 0) ∧
    (∀ u b, (mind e).drift.reward u b = u 1) := by
  norm_num [mind, data, RationalMind.toInstance, EquationInstance.drift,
    Fin.sum_univ_succ, Finset.sum_singleton]
  intro u
  change (∑ i : {i : Fin 2 // i ∈ data.primary}, (data.delivery 0 i.val : ℝ) * u i.val) = u 1
  calc
    _ = ∑ i ∈ data.primary, (data.delivery 0 i : ℝ) * u i :=
      Finset.sum_coe_sort data.primary (fun i ↦ (data.delivery 0 i : ℝ) * u i)
    _ = u 1 := by norm_num [data]

theorem presence_derivative (e : ℝ) (r : Unit → ℝ) (hr : 0 ≤ r) (l : Unit) :
    (mind e).drift.presenceDerivative r l = 1 := by
  change (data.drift admissible).presenceDerivative r l = 1
  simpa [data] using data.presenceDerivative_eq admissible r hr l

theorem presence_rate (e p v : ℝ) (hp : 0 ≤ p) :
    assembledPresenceRate (mind e).drift (state p v) 0 = 1 - p ∧
    assembledPresenceRate (mind e).drift (state p v) 1 = 0 := by
  have hp' := (physical hp v).2
  simp only [assembledPresenceRate, Fintype.sum_unique,
    presence_derivative e _ (fun l ↦ hp' 0 l), presence_derivative e _ (fun l ↦ hp' 1 l)]
  norm_num [mind, data, RationalMind.toInstance, EquationInstance.drift,
    state, mindActivity, mindTrace]

theorem residual (e p v : ℝ) (hp : 0 ≤ p) :
    assembledResidual (mind e).drift input (state p v) () 0 = 1 + (1 - 2 * p) * v := by
  simp only [assembledResidual]
  rw [Fin.sum_univ_succ, Fin.sum_univ_one, (presence_rate e p v hp).1,
    (mechanisms e).2.2.2.2.2]
  norm_num [mind, data, RationalMind.toInstance, EquationInstance.drift,
    input, state, mindTrace, mindValue]
  ring_nf
  simp

/-- The actual III coefficient includes the changing trace derivative. -/
theorem value_drift (e p v : ℝ) (hp : 0 ≤ p) :
    assembledDrift (mind e).drift input focus (state p v) (.inr (.inr (.inl (0, 0, ())))) =
      p * (1 + (1 - 2 * p) * v) := by
  change (mind e).drift.presence (mindTrace (state p v) 0) * (mind e).drift.η 0 *
    (mind e).drift.response (fun b ↦ assembledResidual (mind e).drift input (state p v) () b) 0 = _
  change (mind e).presence (mindTrace (state p v) 0) * (mind e).η 0 *
    (mind e).response (fun b ↦ assembledResidual (mind e).drift input (state p v) () b) 0 = _
  rw [(mechanisms e).2.2.2.1, residual e p v hp]
  norm_num [mind, data, RationalMind.toInstance, EquationInstance.drift, state, mindTrace]

/-- At the overforecast start III writes -1, while the proxy's II self
coordinate writes 2; both are the complete coefficients. -/
theorem overforecast (e : ℝ) :
    assembledPresenceRate (mind e).drift (state 1 2) 0 = 0 ∧
    assembledPresenceRate (mind e).drift (state 1 2) 1 = 0 ∧
    (mind e).drift.reward input 0 = 1 ∧
    (∑ i, (mind e).presence (mindTrace (state 1 2) i) * mindValue (state 1 2) i 0 ()) = 2 ∧
    assembledDrift (mind e).drift input focus (state 1 2) (.inr (.inr (.inl (0, 0, ())))) = -1 ∧
    assembledDrift (mind e).drift input focus (state 1 2) (.inl (0, 0)) = 2 := by
  refine ⟨by simpa using (presence_rate e 1 2 (by norm_num)).1,
    (presence_rate e 1 2 (by norm_num)).2, ?_, ?_, ?_, ?_⟩
  · rw [(mechanisms e).2.2.2.2.2]; norm_num [input]
  · norm_num [mind, data, RationalMind.toInstance, state, mindTrace, mindValue, Fin.sum_univ_succ]
  · rw [value_drift e 1 2 (by norm_num)]; norm_num
  · change ((1 - (mind e).drift.β) * (mind e).drift.presence (mindTrace (state 1 2) 0) *
      ((mind e).drift.drive (input 0) (focus 0) (mindValue (state 1 2) 0) -
        ∑ l, mindRelation (state 1 2) 0 l * mindActivity (state 1 2) l) +
      (mind e).drift.β * mindActivity (state 1 2) 0 *
        ((mind e).drift.presence (mindTrace (state 1 2) 0) - mindRelation (state 1 2) 0 0)) *
      (mind e).drift.gain (fun a b ↦ |assembledResidual (mind e).drift input (state 1 2) a b|) = 2
    have hr : (fun a b ↦ |assembledResidual (mind e).drift input (state 1 2) a b|) =
        fun _ _ ↦ (1 : ℝ) := by
      funext a b
      fin_cases b
      cases a
      change |assembledResidual (mind e).drift input (state 1 2) () 0| = 1
      rw [residual e 1 2 (by norm_num)]; norm_num
    rw [hr]
    norm_num [mind, data, RationalMind.toInstance, EquationInstance.drift,
      input, focus, state, mindActivity, mindRelation, mindTrace]

/-- The prescribed pair has identical entering activity and value arrays;
their different positive traces give exact III coefficients 1 and 2. -/
theorem zero_bank_pair (e : ℝ) :
    mindActivity (state 1 0) = mindActivity (state 2 0) ∧
    mindValue (state 1 0) = mindValue (state 2 0) ∧
    mindTrace (state 1 0) 0 () = 1 ∧ mindTrace (state 2 0) 0 () = 2 ∧
    assembledDrift (mind e).drift input focus (state 1 0) (.inr (.inr (.inl (0, 0, ())))) = 1 ∧
    assembledDrift (mind e).drift input focus (state 2 0) (.inr (.inr (.inl (0, 0, ())))) = 2 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [value_drift e 1 0 (by norm_num)]; norm_num
  · rw [value_drift e 2 0 (by norm_num)]; norm_num

/-- Both original IV and V guards and scores at the prepared start. -/
theorem initial_reads (e p v : ℝ) (hp : 0 ≤ p) (c : Bool) (i : Fin 2) :
    (mind e).reads.guards c (physicalState p v hp) i =
      (if c then (if i = 0 then 3 / 4 else 1 / 4)
        else (if i = 0 then 1 / 2 else -1)) ∧
    (mind e).reads.scores c (physicalState p v hp) i = (if i = 0 then 1 else 1 / 2) := by
  cases c <;> fin_cases i <;>
    norm_num [PhysicalNativeReads.guards, PhysicalNativeReads.scores, physicalReadState,
      physicalState, mind, data, RationalMind.toInstance, RationalMind.readMap,
      linearRead_apply, state, mindActivity, mindValue, Fin.sum_univ_succ]

/-- Native onset events are derived from the original search contract,
including the strict winning margin; no event is supplied in the data. -/
theorem native_onset (e p v : ℝ) (hp : 0 ≤ p) (c : Bool) (H : ℝ) (hH : 0 ≤ H)
    (path : ℝ → PhysicalState 2 1 Unit Unit) (hstart : path 0 = physicalState p v hp)
    (S : NativeSearch (fun t ↦ (mind e).reads.guards c (path t))
      (fun t ↦ (mind e).reads.scores c (path t)) 0 H) : S.event = some (0, 0) := by
  apply (native_event_iff S 0).2
  refine ⟨le_rfl, hH, ?_, ?_, ?_, ?_⟩
  · rw [hstart, (initial_reads e p v hp c 0).1]
    cases c <;> norm_num
  · intro t ht hlt
    exact False.elim (not_lt_of_ge ht hlt)
  · intro j _
    rw [hstart, (initial_reads e p v hp c 0).2, (initial_reads e p v hp c j).2]
    fin_cases j <;> norm_num
  · intro j _ he
    rw [hstart, (initial_reads e p v hp c 0).2, (initial_reads e p v hp c j).2] at he
    exact Fin.zero_le j

/-- The complete value coefficient when the primary port delivers one.
The nonprimary return and native focus do not enter this coordinate. -/
def valueRate (s : MindState (Fin 2) 1 Unit Unit) : ℝ :=
  mindTrace s 0 () * (1 +
    (mindActivity s 0 - 2 * mindTrace s 0 ()) * mindValue s 0 0 () +
    (mindActivity s 1 - 2 * mindTrace s 1 ()) * mindValue s 1 0 ())

theorem valueRate_continuous : Continuous valueRate := by
  unfold valueRate mindTrace mindActivity mindValue
  fun_prop

theorem valueRate_prepared (p v : ℝ) :
    valueRate (state p v) = p * (1 + (1 - 2 * p) * v) := by
  norm_num [valueRate, state, mindTrace, mindActivity, mindValue]

theorem canonical_valueRate (e : ℝ) (s : MindState (Fin 2) 1 Unit Unit)
    (hs : PhysicalMindState s) (u q : Fin 2 → ℝ) (hu : u 1 = 1) :
    assembledDrift (canonicalPresenceData (mind e).drift) u q s
      (.inr (.inr (.inl (0, 0, ())))) = valueRate s := by
  have hr (i : Fin 2) : assembledPresenceRate (mind e).drift s i =
      mindActivity s i - mindTrace s i () := by
    simp only [assembledPresenceRate, Fintype.sum_unique,
      presence_derivative e _ (fun l ↦ hs.2 i l)]
    norm_num [mind, data, RationalMind.toInstance, EquationInstance.drift]
  change assembledDrift (mind e).drift u q s _ = _
  change (mind e).presence (mindTrace s 0) * (mind e).η 0 *
    (mind e).response (assembledResidual (mind e).drift u s ()) 0 = _
  rw [(mechanisms e).2.2.1, (mechanisms e).2.2.2.1]
  simp only [assembledResidual, Fin.sum_univ_two, hr, (mechanisms e).2.2.2.2.2, hu]
  norm_num [mind, data, RationalMind.toInstance, EquationInstance.drift, valueRate]
  ring_nf
  simp

theorem relation_drift (e p v : ℝ) (hp : 0 ≤ p) :
    assembledDrift (canonicalPresenceData (mind e).drift) input focus (state p v)
      (.inl (0, 0)) = p * (1 + min |1 + (1 - 2 * p) * v| 1) := by
  change ((1 - (mind e).drift.β) * (mind e).drift.presence (mindTrace (state p v) 0) *
    ((mind e).drift.drive (input 0) (focus 0) (mindValue (state p v) 0) -
      ∑ l, mindRelation (state p v) 0 l * mindActivity (state p v) l) +
    (mind e).drift.β * mindActivity (state p v) 0 *
      ((mind e).drift.presence (mindTrace (state p v) 0) - mindRelation (state p v) 0 0)) *
    (mind e).drift.gain (fun a b ↦ |assembledResidual (mind e).drift input (state p v) a b|) = _
  have hr : (fun a b ↦ |assembledResidual (mind e).drift input (state p v) a b|) =
      fun _ _ ↦ |1 + (1 - 2 * p) * v| := by
    funext a b
    fin_cases b
    cases a
    change |assembledResidual (mind e).drift input (state p v) () 0| = _
    rw [residual e p v hp]
  rw [hr]
  norm_num [mind, data, RationalMind.toInstance, EquationInstance.drift,
    input, focus, state, mindActivity, mindRelation, mindTrace]
  ring_nf
  simp

end
end MindFormal.PaymentMind
