import MindFormal.Run.A784CutWellPosed.Step
import MindFormal.Run.A784CutWellPosed.Flow
set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! The complete transition of a constant input is a transition family on the physical states.

At time zero a continuation's complete information is its state with its own entering releases
and pulses (`infoAt_zero`). From any physical complete information `z` the mind runs (`pointRun`,
the constructed run from `z` under the constant input), and its complete information after `e`
has the law `K_v(e) z` (`pointRun_law`): the constant-input kernel is the law of the run from `z`.
Hence the kernels keep the physical states, are the identity at duration zero and obey the
semigroup law at every physical state (`inputFlow`). -/

namespace MindFormal.A784CutWellPosed
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld GroupsWorld.PrimitiveGroup
  A775KilledProbe A759CompleteRestart A769RestartConsumers A764RetentionMonotone A699Shared
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- The physical complete information: every mind's activity and traces nonnegative. -/
def physInfo (A : Type*) (N n : A → ℕ) (V Λ : A → Type*) [∀ a, Fintype (V a)]
    [∀ a, Fintype (Λ a)] : Set (Info A N n V Λ) :=
  {z | ∀ a, PhysicalMindState (z.1.1 a)}

omit [Fintype J] [Fintype A] in
theorem physInfo_measurable [Finite A] : MeasurableSet (physInfo A N n V Λ) := by
  have hc : ∀ (a : A) (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)),
      Measurable fun z : Info A N n V Λ ↦ z.1.1 a c := fun a c ↦
    (measurable_pi_apply c).comp ((measurable_pi_apply a).comp (measurable_fst.comp measurable_fst))
  have : physInfo A N n V Λ = ⋂ a, ((⋂ i, {z | 0 ≤ z.1.1 a (.inr (.inl i))}) ∩
      ⋂ i, ⋂ l, {z | 0 ≤ z.1.1 a (.inr (.inr (.inr (i, l))))}) := by
    ext z
    simp [physInfo, PhysicalMindState, mindActivity, mindTrace]
  rw [this]
  exact MeasurableSet.iInter fun a ↦ (MeasurableSet.iInter fun i ↦
    measurableSet_le measurable_const (hc a _)).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦
      measurableSet_le measurable_const (hc a _))

theorem nextIndex_actionPast_zero {C : Type*} {h : FiniteActionHistory C}
    (hh : ChronologicalHistory h) : RetainedClock.nextIndex (actionPast 0 h) = 0 := by
  unfold RetainedClock.nextIndex
  rw [Nat.find_eq_zero]
  change (if (h.val 0).1 < 0 then h.val 0 else emptyActionSlot C).2 = Sum.inr ()
  split_ifs with hlt
  · rcases hs : (h.val 0).2 with c | u
    · exact absurd (hh.1 0 c hs) (not_le.mpr hlt)
    · rfl
  · rfl

omit [Fintype J] [IsProbabilityMeasure μ] in
/-- At time zero the complete information is the state with the entering clocks. -/
theorem infoAt_zero (r : ObservedContinuation μ ℱ A N n V Λ J) (ω : Ω) :
    infoAt r 0 ω = ((fun a ↦ r.path a 0 ω), ((fun a c ↦ r.release a ω c),
      (fun a ↦ r.pulseRemaining a ω))) := by
  simp only [infoAt, cutRelease, cutPulse]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only
  · funext a c
    have h := nextIndex_actionPast_zero (r.records (0 : ℝ≥0) ω a c).property
    simp only [RetainedClock.remainingRelease, RetainedClock.release, NNReal.coe_zero, h,
      ite_true, sub_zero, max_eq_left (r.release a ω c).coe_nonneg, Real.toNNReal_coe]
  · funext a i
    have h := nextIndex_actionPast_zero (r.records (0 : ℝ≥0) ω a true).property
    simp only [RetainedClock.remainingPulse, NNReal.coe_zero, h, ne_eq, not_true_eq_false,
      false_and, ite_false, sub_zero, Real.toNNReal_coe, max_eq_left zero_le]

theorem admissible_zero (sensed : (a : A) → Finset (Fin (N a))) :
    Admissible sensed (fun _ ↦ (0 : GroupInput A N)) :=
  ⟨measurable_const, fun _ ↦ ⟨0, le_rfl, fun _ _ ↦ by simp⟩, fun _ ↦ le_rfl,
    fun _ _ _ _ ↦ rfl⟩

/-- The group of one physical complete information, in the zero world. -/
def pointGroup (E₀ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (z : Info A N n V Λ) (hz : z ∈ physInfo A N n V Λ) : PrimitiveGroup μ ℱ A N n V Λ J where
  member := E₀.observed.member
  admission := E₀.admitted
  start a _ := z.1.1 a
  start_measurable _ := stronglyMeasurable_const
  start_physical a := .of_forall fun _ ↦ hz a
  release a _ := z.1.2.1 a
  release_measurable _ := measurable_const
  pulseRemaining a _ := z.1.2.2 a
  pulse_measurable _ := measurable_const
  world := programWorld (admissible_zero (fun a ↦ (E₀.observed.member a).sensed))

omit [Fintype J] in
theorem pointGroup_bound (E₀ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (z : Info A N n V Λ) (hz : z ∈ physInfo A N n V Λ) :
    WorldBound (pointGroup E₀ z hz)
      (programBound (admissible_zero (fun a ↦ (E₀.observed.member a).sensed))) := by
  intro k t ht h ω
  have h1 := ((admissible_zero (fun a ↦ (E₀.observed.member a).sensed)).bounded k).choose_spec.2
    t ht
  exact h1.trans (by exact_mod_cast Nat.le_ceil _)

variable [ℱ.IsRightContinuous] (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

/-- The experiment of one physical complete information. -/
def pointExp (E₀ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (z : Info A N n V Λ) (hz : z ∈ physInfo A N n V Λ) :
    CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB :=
  runOf hnull (pointGroup E₀ z hz)
    (programBound (admissible_zero (fun a ↦ (E₀.observed.member a).sensed)))
    (pointGroup_bound E₀ z hz)

/-- The run from one complete information enters with exactly it. -/
theorem pointRun_zero (E₀ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    {v : GroupInput A N} (hv : Admissible (fun a ↦ (E₀.observed.member a).sensed) fun _ ↦ v)
    {z : Info A N n V Λ} (hz : z ∈ physInfo A N n V Λ) :
    μ.map (info (programRun hnull (pointExp hnull E₀ z hz) hv).observed 0) = Measure.dirac z := by
  have hae : info (programRun hnull (pointExp hnull E₀ z hz) hv).observed 0 =ᵐ[μ]
      fun _ ↦ z := by
    filter_upwards [runOf_initial hnull _ _ (programBound_spec (E := pointExp hnull E₀ z hz) hv),
      runOf_initial hnull _ _ (pointGroup_bound E₀ z hz)] with ω h1 h2
    simp only [info, infoAt_zero]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    funext a
    exact (h1 a).trans (h2 a)
  rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]

/-- **The constant-input kernel is the law of the run from one complete information.** -/
theorem pointRun_law (E₀ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    {v : GroupInput A N} (hv : Admissible (fun a ↦ (E₀.observed.member a).sensed) fun _ ↦ v)
    (Pv : ∀ e : ℝ≥0, WellPosed hB E₀.observed.member (constRespond (n := n) (V := V) (Λ := Λ) v)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) e))
    {z : Info A N n V Λ} (hz : z ∈ physInfo A N n V Λ) (e : ℝ≥0) :
    μ.map (info (programRun hnull (pointExp hnull E₀ z hz) hv).observed e) = constKernel (Pv e) z
    := by
  have hs := constant_step hnull (pointExp hnull E₀ z hz) hv (c := 0) (ℓ := e) hv
    (fun _ _ _ ↦ rfl) (retarget (Pv e) rfl rfl)
  rw [zero_add, pointRun_zero hnull E₀ hv hz] at hs
  rw [hs]
  exact Measure.dirac_bind (Kernel.measurable _) z

/-- **The complete transition family of a constant input**, on the physical states. -/
def inputFlow (E₀ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    {v : GroupInput A N} (hv : Admissible (fun a ↦ (E₀.observed.member a).sensed) fun _ ↦ v)
    (Pv : ∀ e : ℝ≥0, WellPosed hB E₀.observed.member (constRespond (n := n) (V := V) (Λ := Λ) v)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) e)) :
    Spacing.Flow (physInfo A N n V Λ) where
  measurableSet := physInfo_measurable
  K e := constKernel (Pv e)
  markov _ := inferInstance
  stays e z hz := by
    rw [← pointRun_law hnull E₀ hv Pv hz e,
      Measure.map_apply (info_measurable _ _) physInfo_measurable.compl]
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [(programRun hnull (pointExp hnull E₀ z hz) hv).observed.physical] with ω hω
    simp only [Set.mem_preimage, Set.mem_compl_iff, not_not]
    exact fun a ↦ hω a e
  zero z hz := by
    rw [← pointRun_law hnull E₀ hv Pv hz 0]
    exact pointRun_zero hnull E₀ hv hz
  semigroup s t z hz := by
    rw [← pointRun_law hnull E₀ hv Pv hz (s + t), ← pointRun_law hnull E₀ hv Pv hz s]
    exact constant_step hnull (pointExp hnull E₀ z hz) hv (c := s) (ℓ := t) hv
      (fun _ _ _ ↦ rfl) (retarget (Pv t) rfl rfl)

end
end MindFormal.A784CutWellPosed
