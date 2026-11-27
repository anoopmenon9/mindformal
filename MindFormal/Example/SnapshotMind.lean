import MindFormal.Equations.RationalMind
import MindFormal.Equations.NativeComparison
import MindFormal.Run.PhysicalNativeReads
set_option linter.style.header false

/-! 16.12: an admitted pair with a silent cue. The four contents are the
two outputs, cue, and initial focus carrier. Every required noise row is
nonzero; presence, delivery, unequal learning and nonconstant gain remain.
Only a coefficient calculation is asserted: noisy paths are not twice
differentiable. -/
namespace MindFormal.SnapshotMind
noncomputable section
open Set
open scoped BigOperators Topology

abbrev Coord := CoordinateIndex (Fin 4) 2 Unit Unit

/-- Primitive rational coefficients; no reference path or winner is data. -/
def data : RationalMind 4 2 Unit Unit Coord where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1 / 20
  β := 1 / 2
  η := ![1, 2]
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 1
  response := fun b c ↦ if b = c then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 1
  gainCap := 1
  sensed := Finset.univ
  primary := Finset.univ
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun b _ ↦ if b = 0 then 1 else -1
  outputs := fun i ↦ i < 2
  awarenessBar := 1 / 4
  attentionBar := 1 / 4
  actionBar := 1
  pause := fun _ ↦ 1
  loading := fun c j ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => if j = c then 1 else 0
  start := fun _ ↦ 0
  schedule := []

/-- All finite primitive admission obligations are decided in the kernel. -/
theorem admissible : data.Admissible := by
  constructor <;> norm_num [data, Fin.forall_fin_succ]

/-- The instance carries its own positive noise amplitude e. -/
def mind (e : ℝ) := data.toInstance admissible e

/-- Complete admission, with only the primitive positive noise size held. -/
theorem admission {e : ℝ} (he : 0 < e) : InstanceAdmission (mind e) :=
  data.admission admissible he

/-- Change only the two cue-to-output relations by reversing K. -/
def state (K : ℝ) : MindState (Fin 4) 2 Unit Unit := fun c ↦ match c with
  | .inl (i, j) => if j = 2 then (if i = 0 then K else if i = 1 then -K else 0) else 0
  | .inr (.inl i) => if i = 3 then 1 / 2 else 0
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr _)) => 0

/-- Both preparations lie on the ordinary physical activity/trace orthant. -/
theorem physical (K : ℝ) : PhysicalMindState (state K) := by
  constructor
  · intro i; fin_cases i <;> norm_num [mindActivity, state]
  · intro i l; simp [mindTrace, state]

def input : Fin 4 → ℝ := fun _ ↦ 1
def focus : Fin 4 → ℝ := fun i ↦ if i = 3 then 1 else 0

/-- The actual full vector field at either preparation. No writer is held. -/
def velocity : MindState (Fin 4) 2 Unit Unit := fun c ↦ match c with
  | .inl _ => 0
  | .inr (.inl i) => if i = 3 then -13 / 60 else 7 / 60
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (i, _))) => if i = 3 then 1 / 2 else 0

/-- The complete present support vector is independent of the hidden K. -/
theorem inputs (e K : ℝ) :
    assembledInputs (mind e).drift input focus (state K) =
      fun i ↦ if i = 3 then 2 else 1 := by
  funext i
  fin_cases i <;>
    norm_num [assembledInputs, rawInput, mind, data, RationalMind.toInstance,
      EquationInstance.drift, positivePartTransform, oneContentDriftData,
      input, focus, state, mindActivity, mindRelation, mindTrace, Fin.sum_univ_succ]

/-- All I/II/III/D4 components are evaluated, including the moving D4 carrier.
The vanishing instantaneous writers follow from the entering zero presences
and the specified rows; they are not frozen on a subsequent interval. -/
theorem drift (e K : ℝ) :
    assembledDrift (mind e).drift input focus (state K) = velocity := by
  funext c
  rcases c with ⟨i, j⟩ | (i | (⟨i, b, a⟩ | ⟨i, l⟩))
  · fin_cases i <;> fin_cases j <;>
      simp [assembledDrift, mind, data, RationalMind.toInstance, EquationInstance.drift,
        state, mindTrace, mindActivity, mindRelation, velocity]
  · change (mind e).activity.ν *
      (normalizedTarget (mind e).activity.σ (mind e).activity.g
        (assembledInputs (mind e).drift input focus (state K)) i -
          mindActivity (state K) i) = velocity (.inr (.inl i))
    rw [inputs]
    fin_cases i <;>
      norm_num [mind, data, RationalMind.toInstance, normalizedTarget, pool,
        Fin.sum_univ_succ, state, mindActivity, velocity]
  · simp [assembledDrift, mind, data, RationalMind.toInstance, EquationInstance.drift,
      state, mindTrace, velocity]
  · simp [assembledDrift, mind, data, RationalMind.toInstance, EquationInstance.drift,
      state, mindActivity, mindTrace, velocity]

/-- Exact supports along the complete entering velocity, before choosing a
positive branch. The sum includes the focus carrier and the silent cue. -/
theorem inputs_ray (e K t : ℝ) :
    assembledInputs (mind e).drift input focus (state K + t • velocity) =
      ![max (1 + K * t * (7 / 60)) 0, max (1 - K * t * (7 / 60)) 0, 1, 2] := by
  funext i
  fin_cases i <;>
    simp [assembledInputs, rawInput, mind, data, RationalMind.toInstance,
      EquationInstance.drift, positivePartTransform, oneContentDriftData,
      input, focus, state, velocity, mindActivity, mindRelation,
      Fin.sum_univ_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> congr 1 <;> ring

/-- A positive branch preserves the derivative of its argument. -/
theorem positive_derivative {f : ℝ → ℝ} {a v : ℝ}
    (hf : HasDerivAt f v a) (hp : 0 < f a) :
    HasDerivAt (fun t ↦ max (f t) 0) v a := by
  apply hf.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.eventually (Ioi_mem_nhds hp)] with t ht
  exact max_eq_left ht.le

/-- The derivative of the full activity-race drift in its own entering
direction is 7K/180. This is a coefficient acceleration, not a derivative
of a Brownian sample path. All four equation components supply the direction. -/
theorem acceleration (e K : ℝ) :
    HasDerivAt (fun t : ℝ ↦
      mindActivity (assembledDrift (mind e).drift input focus
        (state K + t • assembledDrift (mind e).drift input focus (state K))) 0 -
      mindActivity (assembledDrift (mind e).drift input focus
        (state K + t • assembledDrift (mind e).drift input focus (state K))) 1)
      (7 * K / 180) 0 := by
  rw [drift]
  have hplus : HasDerivAt (fun t : ℝ ↦ 1 + K * t * (7 / 60)) (K * (7 / 60)) 0 := by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id (0 : ℝ)).const_mul K).mul_const (7 / 60)).const_add 1
  have hminus : HasDerivAt (fun t : ℝ ↦ 1 - K * t * (7 / 60)) (-K * (7 / 60)) 0 := by
    simpa only [id_eq, mul_one, neg_mul] using
      (((hasDerivAt_id (0 : ℝ)).const_mul K).mul_const (7 / 60)).const_sub 1
  have hp := positive_derivative hplus (by norm_num)
  have hm := positive_derivative hminus (by norm_num)
  have hpool := ((hp.add hm).add_const 1).add_const 3
  have hpool0 :
      (max (1 + K * 0 * (7 / 60)) 0 + max (1 - K * 0 * (7 / 60)) 0 + 1 + 3) ≠ 0 := by
    norm_num
  have hout0 := positive_derivative ((hp.div hpool hpool0).sub_const (1 / 20))
    (by norm_num)
  have hout1 := positive_derivative ((hm.div hpool hpool0).sub_const (1 / 20))
    (by norm_num)
  have hx := (hasDerivAt_id (0 : ℝ)).mul_const (7 / 60)
  convert (hout0.sub hx).sub (hout1.sub hx) using 1
  · funext t
    change (mind e).activity.ν *
      (normalizedTarget (mind e).activity.σ (mind e).activity.g
        (assembledInputs (mind e).drift input focus (state K + t • velocity)) 0 -
          mindActivity (state K + t • velocity) 0) -
      (mind e).activity.ν *
      (normalizedTarget (mind e).activity.σ (mind e).activity.g
        (assembledInputs (mind e).drift input focus (state K + t • velocity)) 1 -
          mindActivity (state K + t • velocity) 1) = _
    rw [inputs_ray]
    simp only [mind, data, RationalMind.toInstance, normalizedTarget, pool,
      Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one,
      mindActivity, state, velocity, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    norm_num
    congr 3 <;> ring
  · norm_num
    ring

/-- Equal snapshots include all current vector values, hence any current
requirement computed from them, and all activities and traces. -/
theorem snapshot (e K : ℝ) :
    assembledInputs (mind e).drift input focus (state K) =
      assembledInputs (mind e).drift input focus (state (-K)) ∧
    mindActivity (state K) = mindActivity (state (-K)) ∧
    mindValue (state K) = mindValue (state (-K)) ∧
    mindTrace (state K) = mindTrace (state (-K)) := by
  rw [inputs, inputs]
  exact ⟨rfl, rfl, rfl, rfl⟩

def physicalState (K : ℝ) : PhysicalState 4 2 Unit Unit := ⟨state K, physical K⟩

/-- The carrier is the unique qualifying initial focus. This uses the
instance's original native guard, including awareness, and its actual read. -/
theorem initial_focus (e K : ℝ) (i : Fin 4) :
    (mind e).reads.guards true (physicalState K) i = (if i = 3 then 1 / 4 else -1 / 4) ∧
    (mind e).reads.scores true (physicalState K) i = (if i = 3 then 1 / 2 else 0) := by
  fin_cases i <;>
    norm_num [PhysicalNativeReads.guards, PhysicalNativeReads.scores, physicalReadState,
      physicalState, mind, data, RationalMind.toInstance, RationalMind.readMap,
      linearRead_apply, state, mindActivity, mindValue, Fin.sum_univ_succ]

/-- Every native first search from this preparation selects the same carrier
at zero. The arbitrary continuing path is used only through its initial state;
its search contract supplies the native first-event, maximum and priority rules. -/
theorem native_focus (e K H : ℝ) (hH : 0 ≤ H)
    (path : ℝ → PhysicalState 4 2 Unit Unit) (hstart : path 0 = physicalState K)
    (S : NativeSearch (fun t ↦ (mind e).reads.guards true (path t))
      (fun t ↦ (mind e).reads.scores true (path t)) 0 H) :
    S.event = some (0, 3) := by
  apply (native_event_iff S 3).2
  refine ⟨le_rfl, hH, ?_, ?_, ?_, ?_⟩
  · rw [hstart, (initial_focus e K 3).1]; norm_num
  · intro t ht hn
    exact False.elim (not_lt_of_ge ht hn)
  · intro j hj
    rw [hstart, (initial_focus e K j).1] at hj
    have he : j = 3 := by split_ifs at hj with h <;> norm_num at hj; exact h
    rw [he]
  · intro j hj _
    rw [hstart, (initial_focus e K j).1] at hj
    have he : j = 3 := by split_ifs at hj with h <;> norm_num at hj; exact h
    rw [he]

/-- Nonconstant gain, unequal rates, positive deliveries and live presence
are properties of the actual admitted coefficients, not claims about a toy
with its learning mechanisms removed. -/
theorem mechanisms (e : ℝ) :
    (mind e).η 0 ≠ (mind e).η 1 ∧
    (mind e).gain (fun _ _ ↦ 0) < (mind e).gain (fun _ _ ↦ 1) ∧
    (mind e).presence (fun _ ↦ 1) = 1 ∧
    (∀ b, 0 < (mind e).delivery (fun _ ↦ 1) b) := by
  norm_num [mind, data, RationalMind.toInstance, Fin.sum_univ_succ,
    Finset.mem_univ]
  constructor <;> dsimp only [mind, RationalMind.toInstance] <;> norm_num [data]

/-- Directional derivative of the complete race drift along its own field.
No source path, averaged path, or freely specified velocity enters this read. -/
def raceAcceleration (e : ℝ) (s : MindState (Fin 4) 2 Unit Unit) : ℝ :=
  deriv (fun t : ℝ ↦
    mindActivity (assembledDrift (mind e).drift input focus
      (s + t • assembledDrift (mind e).drift input focus s)) 0 -
    mindActivity (assembledDrift (mind e).drift input focus
      (s + t • assembledDrift (mind e).drift input focus s)) 1) 0

/-- Opposite initial coefficient accelerations on the positive branches. -/
theorem acceleration_value (e K : ℝ) : raceAcceleration e (state K) = 7 * K / 180 :=
  (acceleration e K).deriv

/-- No function of the complete present support, activity, value and trace
arrays recovers this race acceleration for every physical preparation of the
admitted instance. In particular the current-value requirements cannot do so. -/
theorem no_snapshot_acceleration (e : ℝ) :
    ¬ ∃ f : (Fin 4 → ℝ) → (Fin 4 → ℝ) →
      (Fin 4 → Fin 2 → Unit → ℝ) → (Fin 4 → Unit → ℝ) → ℝ,
      ∀ s, PhysicalMindState s →
        raceAcceleration e s = f (assembledInputs (mind e).drift input focus s)
          (mindActivity s) (mindValue s) (mindTrace s) := by
  rintro ⟨f, hf⟩
  have hpos := hf (state 1) (physical 1)
  have hneg := hf (state (-1)) (physical (-1))
  rw [acceleration_value, inputs] at hpos hneg
  have he : f (fun i ↦ if i = 3 then 2 else 1) (mindActivity (state 1))
      (mindValue (state 1)) (mindTrace (state 1)) =
      f (fun i ↦ if i = 3 then 2 else 1) (mindActivity (state (-1)))
        (mindValue (state (-1))) (mindTrace (state (-1))) := rfl
  linarith

end
end MindFormal.SnapshotMind
