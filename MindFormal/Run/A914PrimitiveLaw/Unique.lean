import MindFormal.Run.A914PrimitiveLaw.Identify
import MindFormal.Run.A876FoundationsRepair.NativeContinuation
set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

/-! Pathwise uniqueness of complete experiments. A complete experiment that
matches a primitive group (its members, releases, live pulses and entering
state, and its received input the group's world read at its own actions) is,
at every finite horizon, a native finite continuation of that group: its
input and focus are frozen at the horizon's records, the constructed
realization of those is its own path, and its own records feed the frozen
world and pulse back. Hence it is a native continuation of the group, and two
such experiments on one ground are indistinguishable. -/

namespace MindFormal.A914PrimitiveLaw
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open GroupsWorld.PrimitiveGroup
open scoped NNReal ENNReal Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- A complete experiment matches a primitive group: the same members, releases and live
pulses, the same entering state almost surely, and its received input is the group's world
read at its own actions. -/
structure Matches (G : PrimitiveGroup μ ℱ A N n V Λ J)
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) : Prop where
  floor : A674GeneralNoise.FloorOnly E
  member : ∀ a, E.observed.member a = G.member a
  release : ∀ a, E.observed.release a = G.release a
  pulse : ∀ a, E.observed.pulseRemaining a = G.pulseRemaining a
  start : ∀ᵐ ω ∂μ, ∀ a, E.observed.path a 0 ω = G.start a ω
  world : ∀ᵐ ω ∂μ, ∀ H t : ℝ≥0, t ≤ H →
    E.observed.input t ω = G.world.read t (fun a ↦ E.observed.records H ω a false) ω

theorem carried_congr {N' n' : ℕ} {V' Λ' : Type*}
    (R R' : PhysicalNativeReads N' n' V') (pause pause' : Bool → ℝ)
    (hp : ∀ c, 0 < pause c) (hp' : ∀ c, 0 < pause' c) (rem rem' : Ω → Bool → ℝ≥0)
    {X Y : ℝ≥0 → Ω → MindState (Fin N') n' V' Λ'}
    (hX : ∀ ω, Continuous fun t ↦ X t ω) (hY : ∀ ω, Continuous fun t ↦ Y t ω)
    (hR : R = R') (hpa : pause = pause') (hr : rem = rem') (H : ℝ≥0) (ω : Ω)
    (hag : ∀ t ≤ H, X t ω = Y t ω) :
    carriedProcRecords R pause hp rem hX H ω = carriedProcRecords R' pause' hp' rem' hY H ω := by
  subst hR hpa hr
  have he := carriedProcRecords_prefix R pause hp rem hX hY (le_refl H) ω hag
  have hs := carriedProcRecords_prefix R pause hp rem hY hY (le_refl H) ω (fun _ _ ↦ rfl)
  exact he.trans hs.symm

theorem knownAt_records (X : ObservedContinuation μ ℱ A N n V Λ J) (k : ℝ≥0) :
    KnownAt ℱ (fun _ ↦ (k : WithTop ℝ≥0)) (emptyGroupClocks A N)
      (fun ω a ↦ X.records k ω a) := by
  classical
  intro t
  by_cases hkt : (k : WithTop ℝ≥0) ≤ t
  · simp only [hkt, ite_true]
    exact (X.measurable_records k).mono (ℱ.mono (WithTop.coe_le_coe.mp hkt)) le_rfl
  · simp only [hkt, ite_false]
    exact measurable_const

variable [ℱ.IsRightContinuous] (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
  (G : PrimitiveGroup μ ℱ A N n V Λ J)
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}

/-- The input frozen at the records of horizon `k` after `k`. -/
def frozenInput (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (k : ℝ≥0) : ℝ≥0 → Ω → GroupInput A N :=
  switchInput (fun _ ↦ (k : WithTop ℝ≥0)) E.observed.input
    (G.world.after (fun _ ↦ (k : WithTop ℝ≥0)) (fun ω a ↦ E.observed.records k ω a false))

/-- The focus mode frozen at the records of horizon `k` after `k`. -/
def frozenMode (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (k : ℝ≥0) : ℝ≥0 → Ω → GroupInput A N :=
  switchInput (fun _ ↦ (k : WithTop ℝ≥0)) E.observed.rawMode
    (fun t ω a ↦ carriedPiecePulse ((E.observed.member a).pause true)
      (E.observed.pulseRemaining a) (fun _ ↦ (k : WithTop ℝ≥0))
      (fun ω ↦ E.observed.records k ω a) t ω)

theorem frozenInput_progressive (k : ℝ≥0) : Progressive ℱ (frozenInput G E k) :=
  progressive_switchInput (isStoppingTime_const ℱ k) E.observed.input_progressive
    (G.world.after_progressive (isStoppingTime_const ℱ k) _
      (knownAt_map (knownAt_records E.observed k)
        (Measurable.of_eval fun a ↦ (measurable_pi_apply false).comp (measurable_pi_apply a))))

theorem frozenMode_progressive (k : ℝ≥0) : Progressive ℱ (frozenMode E k) := by
  apply progressive_switchInput (isStoppingTime_const ℱ k)
    E.observed.rawMode_progressive
  intro t
  have hp : ∀ a, StronglyMeasurable[(inferInstance : MeasurableSpace (Iic t)).prod (ℱ t)]
      (fun p : Iic t × Ω ↦ carriedPiecePulse ((E.observed.member a).pause true)
        (E.observed.pulseRemaining a) (fun _ ↦ (k : WithTop ℝ≥0))
        (fun ω ↦ E.observed.records k ω a) p.1 p.2) := fun a ↦
    carriedPiecePulse_progressive _ (E.observed.pulse_measurable a)
      (isStoppingTime_const ℱ k)
      (knownAt_map (knownAt_records E.observed k) (measurable_pi_apply a)) t
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun a ↦ (hp a).measurable).stronglyMeasurable

/-- The stage of horizon `k`: the group's realizations of the frozen input and mode. -/
def frozenStage (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (k : ℝ≥0) : G.Stage hB :=
  G.stageOfInputs hB hnull (fun _ ↦ 0) (isStoppingTime_const ℱ 0)
    (fun _ ↦ emptyGroupClocks A N) (knownAt_const _ _)
    (frozenInput G E k) (frozenMode E k) (frozenInput_progressive G k) (frozenMode_progressive k)
    (locallyBounded_switchInput E.observed.input_locallyBounded
      (G.world.after_locallyBounded _ _))
    (fun t ω ↦ by
      unfold frozenInput switchInput
      split_ifs
      · exact G.world.after_nonnegative _ _ _ _
      · exact E.observed.input_nonnegative t ω)
    (fun t ω a i ↦ by
      unfold frozenMode switchInput
      split_ifs
      · exact carriedPiecePulse_binary _ _ _ _ t ω i
      · exact E.observed.rawMode_binary t ω a i)

variable {G}

/-- Up to the horizon the frozen stage is the experiment. -/
theorem frozenStage_state (hM : Matches G E) (k : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), t ≤ k →
      (frozenStage hnull G E k).state a t ω = E.observed.path a t ω := by
  apply ae_all_iff.mpr
  intro a
  have hst := (frozenStage hnull G E k)
  have hu := progressive_group_apply (frozenInput_progressive G (E := E) k) a
  have hq := progressive_group_apply (frozenMode_progressive (E := E) k) a
  have hloc := locallyBounded_group_apply (locallyBounded_switchInput
    (τ := fun _ ↦ (k : WithTop ℝ≥0)) E.observed.input_locallyBounded (G.world.after_locallyBounded
      (fun _ ↦ (k : WithTop ℝ≥0)) (fun ω a ↦ E.observed.records k ω a false))) a
  have hqb : ∀ t ω, ‖frozenMode E k t ω a‖ ≤ 1 := fun t ω ↦ binary_mode_norm fun i ↦ by
    unfold frozenMode switchInput
    split_ifs
    · exact carriedPiecePulse_binary _ _ _ _ t ω i
    · exact E.observed.rawMode_binary t ω a i
  have hd : (E.observed.member a).drift = (G.member a).drift := by rw [hM.member a]
  have hL : ∀ u' q' s, 0 ≤ u' → (∀ i, q' i ∈ ({0, 1} : Set ℝ)) → PhysicalMindState s →
      ∀ c j, (G.admission a).nativeLoading.amp (u', q', s) c j =
        (E.observed.member a).amplitude (s, u', q') c j := by
    intro u' q' s hu' hq' hs c j
    rw [(G.admission a).nativeLoading_eq u' q' s hu' hq' hs c j, hM.member a]
  have hin : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ (k : WithTop ℝ≥0) →
      E.observed.input t ω a = frozenInput G E k t ω a := .of_forall fun ω t ht ↦ by
    unfold frozenInput
    rw [switchInput_of_le (fun _ ↦ (k : WithTop ℝ≥0)) _ _ ht]
  have hmo : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ (k : WithTop ℝ≥0) →
      E.observed.rawMode t ω a = frozenMode E k t ω a := .of_forall fun ω t ht ↦ by
    unfold frozenMode
    rw [switchInput_of_le (fun _ ↦ (k : WithTop ℝ≥0)) _ _ ht]
  have h := path_eq_realization (E := E) (a := a) hnull hM.floor hu hq hloc hqb hd hL
    (G.start_measurable a) ((frozenStage hnull G E k).response a)
    (isStoppingTime_const ℱ k) hin hmo (hM.start.mono fun _ h ↦ h a)
  filter_upwards [h] with ω hω t ht
  exact (hω t (WithTop.coe_le_coe.mpr ht)).symm

/-- The frozen stage's records at the horizon are the experiment's. -/
theorem frozenStage_records (hM : Matches G E) (k : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ a, (frozenStage hnull G E k).records k ω a = E.observed.records k ω a := by
  filter_upwards [frozenStage_state hnull hM k] with ω hω a
  exact carried_congr _ _ _ _ _ _ _ _ _ _ (congrArg EquationInstance.reads (hM.member a)).symm
    (congrArg EquationInstance.pause (hM.member a)).symm (hM.release a).symm k ω
    (fun t ht ↦ hω a t ht)

/-- **At every horizon a matching experiment is a native finite continuation.** -/
def frozenFinite (hM : Matches G E) (k : ℕ) : FiniteNativeContinuation G hB k where
  carrier := frozenStage hnull G E k
  input_own := by
    filter_upwards [frozenStage_records hnull hM k, hM.world] with ω hr hw t
    have hh : (fun a ↦ (frozenStage hnull G E k).records k ω a false) =
        fun a ↦ E.observed.records k ω a false := funext fun a ↦ by rw [hr a]
    change frozenInput G E k t ω = _
    rw [hh]
    unfold frozenInput switchInput
    split_ifs with hkt
    · simp only [PrimitiveWorld.after, hkt, ite_true]
    · exact hw k t (WithTop.coe_le_coe.mp (not_lt.mp hkt))
  mode_own := by
    filter_upwards [frozenStage_records hnull hM k] with ω hr
    refine .of_forall fun t ↦ ?_
    change frozenMode E k t ω = _
    funext a
    rw [hr a, ← hM.pulse a, ← hM.member a]
    unfold frozenMode switchInput
    split_ifs with hkt
    · funext i
      simp only [carriedPiecePulse, piecePulse, hkt, ite_true, residualPulse, enteringPulse,
        NNReal.coe_lt_coe]
    · rw [E.observed.rawMode_horizon (WithTop.coe_le_coe.mp (not_lt.mp hkt)) ω]

/-- **A matching experiment is a native continuation of the group.** -/
def asNative (hM : Matches G E) : NativeContinuation G hB where
  finite k := frozenFinite hnull hM k
  path := E.observed.path
  adapted := E.observed.adapted
  continuous := E.observed.continuous
  identifies := by
    filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ frozenStage_state hnull hM (k : ℝ≥0)]
      with ω hω k a t ht
    exact (hω k a t ht).symm

variable {E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}

include hnull in
/-- **Pathwise uniqueness of complete experiments.** Two complete experiments on one ground,
both matching one primitive group, have the same paths and the same records almost surely. -/
theorem experiments_unique (hM : Matches G E) (hM' : Matches G E') :
    ∀ᵐ ω ∂μ, (∀ a t, E.observed.path a t ω = E'.observed.path a t ω) ∧
      ∀ H a, E.observed.records H ω a = E'.observed.records H ω a := by
  filter_upwards [A876FoundationsRepair.native_complete_equality (asNative hnull hM)
    (asNative hnull hM') hnull] with ω hω
  refine ⟨hω.1, fun H a ↦ ?_⟩
  have h1 := hω.2.1 H a
  have e1 : (asNative hnull hM).records H ω a = E.observed.records H ω a :=
    carried_congr _ _ _ _ _ _ _ _ _ _ (congrArg EquationInstance.reads (hM.member a)).symm
      (congrArg EquationInstance.pause (hM.member a)).symm (hM.release a).symm H ω
      (fun _ _ ↦ rfl)
  have e2 : (asNative hnull hM').records H ω a = E'.observed.records H ω a :=
    carried_congr _ _ _ _ _ _ _ _ _ _ (congrArg EquationInstance.reads (hM'.member a)).symm
      (congrArg EquationInstance.pause (hM'.member a)).symm (hM'.release a).symm H ω
      (fun _ _ ↦ rfl)
  rw [← e1, ← e2, h1]

end
end MindFormal.A914PrimitiveLaw
