import MindFormal.Run.A759CompleteRestart.Restart
import MindFormal.Tools.A764RetentionMonotone.Orbit

set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! The actual delay semigroup of a native delay with a constant input.

On a complete native experiment whose world emits one constant input `u` from the
delay onset `p` on, the complete-history restart (`restart_chain`) at the fixed
cuts `p + d + j e` makes the laws of complete information after each delay an
orbit of one Markov delay continuation per delay length: the restart kernel of
duration `e` (`nativeOrbit`, `nativeOrbit_law`, `nativeOrbit_kernel`). Its
delayed observable is the actual mean of a bounded read of complete information
after the delay (`nativeOrbit_read`), so every test of `DelayOrbit` applies to it.
The well-posed coupling of every native continuation started at a finite stopping
time is the restart's printed hypothesis (OM1/GN6), kept as a hypothesis. -/

namespace MindFormal.A764RetentionMonotone
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A699Shared A759CompleteRestart
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- The complete information at time `t`: every mind's state, both remaining
releases and the live attention pulses. -/
def infoAt (r : ObservedContinuation μ ℱ A N n V Λ J) (t : ℝ≥0) (ω : Ω) :
    MindsEntering A N n V Λ :=
  ((fun a ↦ r.path a t ω), ((fun a c ↦ cutRelease r (fun _ ↦ t) a ω c),
    (fun a ↦ cutPulse r (fun _ ↦ t) a ω)))

omit [Countable J] [Finite J] [IsProbabilityMeasure μ] in
theorem entering_cut (r : ObservedContinuation μ ℱ A N n V Λ J) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0))) (ω : Ω) :
    entering (cutObserved r hσ) ω = infoAt r (σ ω) ω := by
  simp only [entering, infoAt]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
  · funext a
    change r.path a (σ ω + 0) ω = r.path a (σ ω) ω
    rw [add_zero]
  · funext a c
    exact cutRelease_congr r rfl a c
  · funext a
    exact cutPulse_congr r rfl a

theorem const_stopping (t : ℝ≥0) :
    IsStoppingTime ℱ (fun _ : Ω ↦ ((t : ℝ≥0) : WithTop ℝ≥0)) :=
  isStoppingTime_const ℱ _

omit [Countable J] [Finite J] [IsProbabilityMeasure μ] in
theorem infoAt_measurable (r : ObservedContinuation μ ℱ A N n V Λ J) (t : ℝ≥0) :
    Measurable (infoAt r t) := by
  have h := entering_measurable (cutObserved r (const_stopping (ℱ := ℱ) t))
  have he : entering (cutObserved r (const_stopping (ℱ := ℱ) t)) = infoAt r t :=
    funext fun ω ↦ entering_cut r _ ω
  rw [he] at h
  exact h.mono ((cutFiltration _).le 0) le_rfl

/-- Constant world data have the point-mass conditional law. -/
theorem unit_edgeLaw {S : Type*} [MeasurableSpace S] (G : MeasurableSpace Ω) {X : Ω → S}
    (hX : AEMeasurable X μ) :
    EdgeLaw G μ X (fun _ ↦ ()) (Kernel.const S (Measure.dirac ())) := by
  intro F _
  rw [Measure.compProd_const, Measure.prod_dirac,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX.restrict]
  rfl

/-- The fixed-duration instrument of a delay `e`; it records nothing else. -/
def delayInstrument (e : ℝ≥0) : Instrument A N n V Λ Unit Unit Unit where
  duration _ := e
  duration_measurable := measurable_const
  record _ := ()
  record_measurable := measurable_const

/-- The world's response after every cut of a constant delay input `u`. -/
def constRespond (u : GroupInput A N) : ℝ≥0 → MindsEntering A N n V Λ × Unit → Unit →
    ((a : A) → FiniteActionHistory (Fin (N a))) → GroupInput A N := fun _ _ _ _ ↦ u

/-- The fixed cuts `p + d + j e`. -/
def delayCuts (p d e : ℝ≥0) (j : ℕ) (_ : Ω) : ℝ≥0 := p + d + j * e

theorem delayCuts_stopping (p d e : ℝ≥0) (j : ℕ) :
    IsStoppingTime ℱ (fun ω ↦ (delayCuts (Ω := Ω) p d e j ω : WithTop ℝ≥0)) :=
  const_stopping _

variable (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- A constant delay world: from the onset `p` the world emits `u` whatever the
action history; its retained state and data are trivial. -/
def constWorld (u : GroupInput A N) {p : ℝ≥0}
    (hu : ∀ t, p ≤ t → ∀ h ω, E.receipts.emit t h ω = u) (d e : ℝ≥0) :
    HomogeneousWorld hB E (delayCuts p d e) (delayCuts_stopping p d e) Unit Unit where
  state _ _ := ()
  state_known _ := measurable_const
  data _ _ := ()
  data_measurable _ := measurable_const
  respond := constRespond u
  actual _ _ _ _ := hu _ (le_add_right (le_add_right (le_add_right le_rfl))) _ _
  law := Kernel.const _ (Measure.dirac ())
  law_markov := inferInstance
  conditional j := unit_edgeLaw _
    ((((entering_measurable _).mono ((cutFiltration _).le 0) le_rfl).prodMk
      measurable_const).aemeasurable.prodMk (hB.aemeasurable_futureAt (delayCuts_stopping p d e j)))
  update _ := ()
  update_measurable := measurable_const
  next _ := .of_forall fun _ ↦ rfl

variable {E} {u : GroupInput A N} {p : ℝ≥0}
  {hu : ∀ t, p ≤ t → ∀ h ω, E.receipts.emit t h ω = u}

/-- The delay continuation of duration `e` on complete information: the state
marginal of the restart kernel of the constant delay world. -/
def delayKernel (P : ∀ e : ℝ≥0, WellPosed hB E.observed.member (constRespond u) (delayInstrument e))
    (e : ℝ≥0) : Kernel (MindsEntering A N n V Λ × Unit) (MindsEntering A N n V Λ × Unit) :=
  stateKernel (kernel (constWorld E u hu 0 e) (delayInstrument e) (P e))

omit [Finite J] in
theorem delayKernel_markov
    (P : ∀ e : ℝ≥0, WellPosed hB E.observed.member (constRespond u) (delayInstrument e))
    (e : ℝ≥0) : IsMarkovKernel (delayKernel (hu := hu) P e) := by
  unfold delayKernel
  infer_instance

/-- The restart at the fixed cuts `p + d + j e`: at every cut the conditional law
of the next complete information given everything at the cut is the delay
continuation of duration `e` read at the actual complete information. -/
theorem nativeOrbit_restart (floor : A674GeneralNoise.FloorOnly E)
    (P : ∀ e : ℝ≥0, WellPosed hB E.observed.member (constRespond u) (delayInstrument e))
    (d e : ℝ≥0) :
    Chain μ (fun j ↦ (delayCuts_stopping (ℱ := ℱ) p d e j).measurableSpace)
      (retained (constWorld E u hu d e)) (record (constWorld E u hu d e) (delayInstrument e))
      (kernel (constWorld E u hu 0 e) (delayInstrument e) (P e)) :=
  restart_chain floor (constWorld E u hu d e) (delayInstrument e) (P e)
    (fun j ω ↦ by simp only [delayCuts, delayInstrument]; push_cast; ring)
    (fun _ ↦ measurable_const)

omit [Finite J] in
theorem retained_cut (d e : ℝ≥0) (j : ℕ) :
    retained (constWorld E u hu d e) j =
      fun ω ↦ (infoAt E.observed (p + d + j * e) ω, ()) := by
  funext ω
  simp only [retained, cut, constWorld]
  rw [entering_cut]
  rfl

/-- **The actual delay semigroup of a native constant-input delay.** The laws of
complete information after each delay from the onset `p`, carried by the restart
kernels of every duration. -/
def nativeOrbit (floor : A674GeneralNoise.FloorOnly E)
    (P : ∀ e : ℝ≥0, WellPosed hB E.observed.member (constRespond u) (delayInstrument e)) :
    DelayOrbit (MindsEntering A N n V Λ × Unit) where
  K := delayKernel (hu := hu) P
  markov := delayKernel_markov P
  law d := μ.map (fun ω ↦ (infoAt E.observed (p + d) ω, ()))
  probability _ := inferInstance
  orbit d e := by
    have := delayKernel_markov (hu := hu) P e
    have hs := (nativeOrbit_restart (hu := hu) floor P d e).step 0
    rw [retained_cut, retained_cut] at hs
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, zero_add] at hs
    rw [← add_assoc, hs]
    rfl

theorem nativeOrbit_law (floor : A674GeneralNoise.FloorOnly E)
    (P : ∀ e : ℝ≥0, WellPosed hB E.observed.member (constRespond u) (delayInstrument e))
    (d : ℝ≥0) :
    (nativeOrbit (hu := hu) floor P).law d = μ.map (fun ω ↦ (infoAt E.observed (p + d) ω, ())) :=
  rfl

theorem nativeOrbit_kernel (floor : A674GeneralNoise.FloorOnly E)
    (P : ∀ e : ℝ≥0, WellPosed hB E.observed.member (constRespond u) (delayInstrument e))
    (e : ℝ≥0) :
    (nativeOrbit (hu := hu) floor P).K e =
      stateKernel (kernel (constWorld E u hu 0 e) (delayInstrument e) (P e)) :=
  rfl

/-- **The native delayed observable.** The orbit's read of a bounded probe read of
complete information is its actual mean after the delay. -/
theorem nativeOrbit_read (floor : A674GeneralNoise.FloorOnly E)
    (P : ∀ e : ℝ≥0, WellPosed hB E.observed.member (constRespond u) (delayInstrument e))
    {H : MindsEntering A N n V Λ × Unit → ℝ} (hH : Measurable H) (d : ℝ) :
    (nativeOrbit (hu := hu) floor P).read H d =
      ∫ ω, H (infoAt E.observed (p + d.toNNReal) ω, ()) ∂μ := by
  simp only [DelayOrbit.read, nativeOrbit]
  rw [integral_map ((infoAt_measurable _ _).prodMk measurable_const).aemeasurable
    hH.aestronglyMeasurable]

end
end MindFormal.A764RetentionMonotone
