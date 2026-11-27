import MindFormal.Tools.A914PrimitiveLaw.FloorNormal
import MindFormal.Run.A784CutWellPosed.Complete
import MindFormal.Run.GroupsWorld.PhysicalNative
import MindFormal.Tools.GroupsWorld.HilbertLocality
import MindFormal.Tools.GroupsWorld.RowStopping
import MindFormal.Tools.GroupsWorld.OccupationAgreement
import MindFormal.Tools.A771GlobalWellPosed.Localization
import MindFormal.Run.CountableScopeRepair.Projected
set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

/-! A complete native experiment is the constructed realization of its own
input and focus. Whatever process satisfies the stopped native equations
with the zero floor, if its received input and its focus mode agree with a
given progressive input and mode up to a stopping time, then up to that
time its path is the constructed global realization of that input and mode
from the same start. The comparison is made on each entering band, input
level and state box against the installed cutoff solution, by the stopped
Grönwall uniqueness; the floor push is identified as the minimal one. -/

namespace MindFormal.A914PrimitiveLaw
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal ENNReal Topology
open MathFin.ItoIntegralL2 (timeMeasure)
open A771GlobalWellPosed (ae_section_eq_of_ae_eq)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

section Band
variable {I : Type*} [Fintype I]

open Classical in
/-- A time on a set of paths known at time zero, and zero off it. -/
def bandTime (S : Set Ω) (σ : Ω → WithTop ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  if ω ∈ S then σ ω else 0

theorem isStoppingTime_bandTime {S : Set Ω} (hS : MeasurableSet[ℱ 0] S)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) : IsStoppingTime ℱ (bandTime S σ) := by
  classical
  intro t
  have he : {ω | bandTime S σ ω ≤ t} = (S ∩ {ω | σ ω ≤ t}) ∪ Sᶜ := by
    ext ω
    by_cases h : ω ∈ S
    · simp [bandTime, h]
    · simp [bandTime, h]
  rw [he]
  exact ((ℱ.mono zero_le _ hS).inter (hσ t)).union (ℱ.mono zero_le _ hS).compl

open Classical in
/-- A path stopped at `σ` on a set known at time zero, and a fixed start off it. -/
def bandPath (S : Set Ω) (X : ℝ≥0 → Ω → I → ℝ) (σ : Ω → WithTop ℝ≥0)
    (x₀ : Ω → I → ℝ) (t : ℝ≥0) (ω : Ω) : I → ℝ :=
  if ω ∈ S then X (stopTime (σ ω) t) ω else x₀ ω

theorem bandPath_continuous (S : Set Ω) {X : ℝ≥0 → Ω → I → ℝ}
    (hX : ∀ ω, Continuous fun t ↦ X t ω) (σ : Ω → WithTop ℝ≥0) (x₀ : Ω → I → ℝ) (ω : Ω) :
    Continuous fun t ↦ bandPath S X σ x₀ t ω := by
  classical
  by_cases h : ω ∈ S
  · have hc := (hX ω).comp (continuous_untopA_min (σ ω))
    simp only [bandPath, h, ite_true]
    exact hc
  · simpa only [bandPath, h, ite_false] using continuous_const

theorem bandPath_adapted {S : Set Ω} (hS : MeasurableSet[ℱ 0] S) {X : ℝ≥0 → Ω → I → ℝ}
    (hXa : StronglyAdapted ℱ X) (hX : ∀ ω, Continuous fun t ↦ X t ω)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) {x₀ : Ω → I → ℝ}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) : StronglyAdapted ℱ (bandPath S X σ x₀) := by
  classical
  intro t
  have hs := (hXa.stoppedProcess hX hσ) t
  have he : stoppedProcess X σ t = fun ω ↦ X (stopTime (σ ω) t) ω := rfl
  rw [he] at hs
  exact StronglyMeasurable.ite (ℱ.mono zero_le _ hS) hs (hx₀.mono (ℱ.mono zero_le))

theorem bandPath_of_mem {S : Set Ω} {X : ℝ≥0 → Ω → I → ℝ} {σ : Ω → WithTop ℝ≥0}
    {x₀ : Ω → I → ℝ} {ω : Ω} (h : ω ∈ S) {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ σ ω) :
    bandPath S X σ x₀ t ω = X t ω := by
  classical
  simp only [bandPath, h, ite_true, stopTime_of_le ht]

end Band

variable (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)

/-- The paths entering at level `p` whose start is the given one. -/
def startBand (s₀ : Ω → MindState (Fin (N a)) (n a) (V a) (Λ a)) (p : ℕ) : Set Ω :=
  {ω | startLevel s₀ ω = p ∧ E.observed.path a 0 ω = s₀ ω}

theorem startBand_measurable {s₀ : Ω → MindState (Fin (N a)) (n a) (V a) (Λ a)}
    (hs₀ : StronglyMeasurable[ℱ 0] s₀) (p : ℕ) : MeasurableSet[ℱ 0] (startBand E a s₀ p) := by
  have h1 := startLevel_measurable hs₀ (measurableSet_singleton p)
  have h2 : MeasurableSet[ℱ 0] {ω | E.observed.path a 0 ω = s₀ ω} :=
    StronglyMeasurable.measurableSet_eq_fun (m := ℱ 0) (E.observed.adapted a 0) hs₀
  exact h1.inter h2

/-- The comparison stop: the given stop, the input level, the state box and the window. -/
def compTime (u : ℝ≥0 → Ω → Fin (N a) → ℝ) (τ : Ω → WithTop ℝ≥0) (K U nb : ℕ)
    (ω : Ω) : WithTop ℝ≥0 :=
  min (min (min (τ ω) (occupationStop u U ω)) (exitTime (E.observed.path a) nb ω))
    ((E.equations.window K).time ω : WithTop ℝ≥0)

theorem isStoppingTime_compTime [ℱ.IsRightContinuous] {u : ℝ≥0 → Ω → Fin (N a) → ℝ}
    (hu : Progressive ℱ u) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (K U nb : ℕ) :
    IsStoppingTime ℱ (compTime E a u τ K U nb) :=
  ((hτ.min (isStoppingTime_occupationStop hu U)).min
    (isStoppingTime_exitTime (E.observed.adapted a) (E.observed.continuous a) nb)).min
    (E.equations.window K).stopping

theorem compTime_le_window (u : ℝ≥0 → Ω → Fin (N a) → ℝ) (τ : Ω → WithTop ℝ≥0)
    (K U nb : ℕ) (ω : Ω) :
    compTime E a u τ K U nb ω ≤ ((E.equations.window K).time ω : WithTop ℝ≥0) :=
  min_le_right _ _

theorem compTime_le_exit (u : ℝ≥0 → Ω → Fin (N a) → ℝ) (τ : Ω → WithTop ℝ≥0)
    (K U nb : ℕ) (ω : Ω) :
    compTime E a u τ K U nb ω ≤ exitTime (E.observed.path a) nb ω :=
  (min_le_left _ _).trans (min_le_right _ _)

theorem compTime_le_occupation (u : ℝ≥0 → Ω → Fin (N a) → ℝ) (τ : Ω → WithTop ℝ≥0)
    (K U nb : ℕ) (ω : Ω) : compTime E a u τ K U nb ω ≤ occupationStop u U ω :=
  ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)

theorem compTime_le_stop (u : ℝ≥0 → Ω → Fin (N a) → ℝ) (τ : Ω → WithTop ℝ≥0)
    (K U nb : ℕ) (ω : Ω) : compTime E a u τ K U nb ω ≤ τ ω :=
  ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)

/-- Two continuous paths agreeing up to a time not after the first one's exit:
the second has not exited before that time either. -/
theorem le_exitTime_of_agree {I : Type*} [Fintype I] {X Z : ℝ≥0 → Ω → I → ℝ} {R : ℝ≥0}
    {ω : Ω} (hX : Continuous fun t ↦ X t ω) (hZ : Continuous fun t ↦ Z t ω)
    {σ : WithTop ℝ≥0} (hσ : σ ≤ exitTime X R ω)
    (he : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ → X t ω = Z t ω) :
    σ ≤ exitTime Z R ω := by
  by_contra hlt
  push Not at hlt
  cases hz : exitTime Z R ω with
  | top => rw [hz] at hlt; exact not_top_lt hlt
  | coe e =>
    rw [hz] at hlt
    obtain ⟨s, hs, hn⟩ := (exitTime_le_iff hZ e).mp (by rw [hz])
    have hsσ : (s : WithTop ℝ≥0) ≤ σ := (WithTop.coe_le_coe.mpr hs).trans hlt.le
    rw [← he s hsσ] at hn
    have hx : exitTime X R ω ≤ e := (exitTime_le_iff hX e).mpr ⟨s, hs, hn⟩
    exact absurd (hσ.trans hx) (not_le.mpr hlt)

variable {E a}

set_option maxHeartbeats 1600000 in
-- The comparison expands the realization chain and both coefficient forms.
/-- **The local identification.** On the entering band at level `p`, up to the
comparison stop at window `K`, input level `U` and state box `nb`, the
experiment's path is the constructed global realization. -/
theorem local_identify [ℱ.IsRightContinuous]
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (floor : A674GeneralNoise.FloorOnly E)
    {u q : ℝ≥0 → Ω → Fin (N a) → ℝ} (hu : Progressive ℱ u) (hq : Progressive ℱ q)
    (hqb : ∀ t ω, ‖q t ω‖ ≤ 1)
    {d : MindDriftData (Fin (N a)) (n a) (V a) (Λ a)} (hd : (E.observed.member a).drift = d)
    {L : NativeHSLoading (Fin (N a)) (n a) (V a) (Λ a) J}
    (hL : ∀ u' q' s, 0 ≤ u' → (∀ i, q' i ∈ ({0, 1} : Set ℝ)) → PhysicalMindState s →
      ∀ c j, L.amp (u', q', s) c j = (E.observed.member a).amplitude (s, u', q') c j)
    {s₀ : Ω → MindState (Fin (N a)) (n a) (V a) (Λ a)} (hs₀ : StronglyMeasurable[ℱ 0] s₀)
    (r : NativeGlobalRealization (extendMindData d) L hB s₀ u q)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hin : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → E.observed.input t ω a = u t ω)
    (hmo : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → E.observed.rawMode t ω a = q t ω)
    (h0 : ∀ᵐ ω ∂μ, E.observed.path a 0 ω = s₀ ω) (K p U nb : ℕ) :
    ∀ᵐ ω ∂μ, ω ∈ startBand E a s₀ p → ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ compTime E a u τ K U nb ω → E.observed.path a t ω = r.path t ω := by
  classical
  subst hd
  set w := E.equations.window K
  set R := r.finite K
  set Ip := R.bounded p
  set Rz := Ip.bounded U
  set c := (Ip.coeff U).truncate nb
  set S := startBand E a s₀ p
  have hS : MeasurableSet[ℱ 0] S := startBand_measurable E a hs₀ p
  set σ := compTime E a u τ K U nb
  have hσ : IsStoppingTime ℱ σ := isStoppingTime_compTime E a hu hτ K U nb
  set σ' := bandTime S σ
  have hσ' : IsStoppingTime ℱ σ' := isStoppingTime_bandTime hS hσ
  let x₀ : Ω → MindState (Fin (N a)) (n a) (V a) (Λ a) := fun ω ↦ clampBox (p : ℝ≥0) (s₀ ω)
  have hx₀ : StronglyMeasurable[ℱ 0] x₀ :=
    (clampBox_lipschitz (p : ℝ≥0)).continuous.comp_stronglyMeasurable hs₀
  set Z := bandPath S (E.observed.path a) σ x₀
  have hZc : ∀ ω, Continuous fun t ↦ Z t ω :=
    bandPath_continuous S (E.observed.continuous a) σ x₀
  have hZa : StronglyAdapted ℱ Z :=
    bandPath_adapted hS (E.observed.adapted a) (E.observed.continuous a) hσ hx₀
  have hZp : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ Z z.1 z.2) :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous hZa
      (fun ω _ ↦ (hZc ω).continuousWithinAt)
  have hZb : ∀ t ω, ‖Z t ω‖ ≤ max (nb : ℝ) p := by
    intro t ω
    by_cases hω : ω ∈ S
    · simp only [Z, bandPath, hω, ite_true]
      by_cases h0 : stopTime (σ ω) t = 0
      · rw [h0, hω.2]
        have h := hω.1
        have hle : ‖s₀ ω‖ ≤ (startLevel s₀ ω : ℝ) := Nat.le_ceil _
        rw [h] at hle
        exact hle.trans (le_max_right _ _)
      · have hpos : 0 < stopTime (σ ω) t := pos_iff_ne_zero.mpr h0
        have hle : (stopTime (σ ω) t : WithTop ℝ≥0) ≤ exitTime (E.observed.path a) nb ω := by
          rw [coe_stopTime]
          exact (min_le_right _ _).trans (compTime_le_exit E a u τ K U nb ω)
        exact (norm_le_of_le_exitTime (E.observed.continuous a ω) hpos hle).trans
          (by exact_mod_cast le_max_left (nb : ℝ) p)
    · simp only [Z, bandPath, hω, ite_false]
      exact (mem_closedBall_zero_iff.mp (clampBox_mem (p : ℝ≥0) (s₀ ω))).trans
        (by exact_mod_cast le_max_right (nb : ℝ) p)
  have hZm : MemLp (fun z : ℝ≥0 × Ω ↦ Z z.1 z.2) 2 (predMeasure ℱ μ K) :=
    MemLp.of_bound hZp.aestronglyMeasurable (max (nb : ℝ) p)
      (.of_forall fun z ↦ hZb z.1 z.2)
  set X := hZm.toLp _
  -- The two coefficient forms agree along the experiment before the comparison stop.
  have hXZ : ∀ᵐ ω ∂μ, ∀ᵐ v : ℝ≥0 ∂(timeMeasure.restrict (Ioc 0 (K : ℝ≥0))),
      X (v, ω) = Z v ω :=
    ae_section_eq_of_ae_eq (Lp.stronglyMeasurable _) hZp hZm.coeFn_toLp
  have hamp : ∀ᵐ ω ∂μ, ∀ᵐ v : ℝ≥0 ∂(timeMeasure.restrict (Ioc 0 (K : ℝ≥0))), ∀ i j,
      c.ampRows X i j (v, ω) = c.amp (v, ω) (X (v, ω)) i j := by
    have h := c.coeFn_ampRows X
    have hm : ∀ i j, StronglyMeasurable[ℱ.predictable] (c.ampRows X i j) :=
      fun i j ↦ Lp.stronglyMeasurable _
    have hm' : ∀ i j, StronglyMeasurable[ℱ.predictable] (fun z ↦ c.amp z (X z) i j) :=
      fun i j ↦ (hilbertLoading_coordinate_continuous i j).comp_stronglyMeasurable
        (c.stronglyMeasurable_amp (Lp.stronglyMeasurable X).measurable)
    have hall := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      ae_section_eq_of_ae_eq (μ := μ) (T := (K : ℝ≥0)) (hm i j) (hm' i j)
        (h.mono fun z hz ↦ hz i j)
    filter_upwards [hall] with ω hω
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hω i j] with v hv i j
    exact hv i j
  have hum := measurable_progressive_path hu
  have hqm := measurable_progressive_path hq
  have huc : ∀ t ω, ‖clampBox (U : ℝ≥0) (u t ω)‖ ≤ (U : ℝ≥0) :=
    fun _ _ ↦ mem_closedBall_zero_iff.mp (clampBox_mem _ _)
  have hCI : ∀ᵐ ω ∂μ, ω ∈ S → ∀ᵐ v : ℝ≥0 ∂(timeMeasure.restrict (Ioc 0 (K : ℝ≥0))),
      (v : WithTop ℝ≥0) ≤ σ ω →
      c.drift (v, ω) (X (v, ω)) = w.drift a (v, ω) ∧
        ∀ i j, c.ampRows X i j (v, ω) = w.rows a i j (v, ω) := by
    filter_upwards [hXZ, hamp, w.drift_native, w.rows_native, E.observed.physical, hin, hmo]
      with ω hXω hampω hdω hrω hphys hinω hmoω hωS
    filter_upwards [hXω, hampω, hdω, hrω,
      ae_restrict_of_ae (ae_boundedPredVersion_eq huc
        (fun ω ↦ (clampBox_lipschitz _).continuous.measurable.comp (hum ω)) ω),
      ae_restrict_of_ae (ae_boundedPredVersion_eq (U := 1)
        (fun t ω ↦ by simpa only [NNReal.coe_one] using hqb t ω) hqm ω),
      ae_restrict_of_ae (ae_clamp_eq_on_occupationStop hu (le_refl (U : ℝ≥0)) K ω),
      ae_restrict_mem measurableSet_Ioc] with v hXv hampv hdv hrv hbu hbq hcl hvK hvσ
    have hvw : v ≤ w.time ω :=
      WithTop.coe_le_coe.mp (hvσ.trans (compTime_le_window E a u τ K U nb ω))
    have hZv : Z v ω = E.observed.path a v ω := bandPath_of_mem hωS hvσ
    have hn : ‖E.observed.path a v ω‖ ≤ (nb : ℝ≥0) :=
      norm_le_of_le_exitTime (E.observed.continuous a ω) hvK.1
        (hvσ.trans (compTime_le_exit E a u τ K U nb ω))
    have htr := (Ip.coeff U).truncate_eq hn (v, ω)
    have hu' : boundedPredVersion (U : ℝ≥0) (fun t ω ↦ clampBox (U : ℝ≥0) (u t ω)) (v, ω) =
        E.observed.input v ω a := by
      rw [hbu, hcl hvK (hvσ.trans (compTime_le_occupation E a u τ K U nb ω)),
        hinω v (hvσ.trans (compTime_le_stop E a u τ K U nb ω))]
    have hq' : boundedPredVersion 1 q (v, ω) = E.observed.rawMode v ω a := by
      rw [hbq, hmoω v (hvσ.trans (compTime_le_stop E a u τ K U nb ω))]
    have hun : 0 ≤ E.observed.input v ω a := fun i ↦ E.observed.input_nonnegative v ω a i
    have hqbin : ∀ i, E.observed.rawMode v ω a i ∈ ({0, 1} : Set ℝ) :=
      fun i ↦ E.observed.rawMode_binary v ω a i
    rw [hXv, hZv]
    constructor
    · rw [hdv a, ite_eq_left hvw, htr.1, Ip.drift_eq U, hu', hq']
      exact extendMindData_drift_eq _ _ _ _ hun hqbin (hphys a v).2
    · intro i j
      rw [hampv i j, hXv, hZv, hrv a i j, ite_eq_left hvw, htr.2, Ip.amp_eq U, hu', hq']
      exact hL _ _ _ hun hqbin (hphys a v) i j
  have hsK : ∀ ω, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ σ ω → s ≤ (K : ℝ≥0) := fun ω s hs ↦
    (WithTop.coe_le_coe.mp (hs.trans (compTime_le_window E a u τ K U nb ω))).trans (w.time_le ω)
  -- The drift integrals agree before the stop.
  have hD : ∀ᵐ ω ∂μ, ω ∈ S → ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ σ ω →
      driftPath (fun z ↦ c.drift z (X z)) K s ω = driftPath (w.drift a) K s ω := by
    filter_upwards [hCI] with ω hω hωS s hs
    unfold driftPath
    rw [min_eq_left (hsK ω s hs)]
    apply setIntegral_congr_ae measurableSet_Ioc
    have h := (ae_restrict_iff' measurableSet_Ioc).mp (hω hωS)
    filter_upwards [h] with v hv hvs
    exact (hv ⟨hvs.1, hvs.2.trans (hsK ω s hs)⟩
      ((WithTop.coe_le_coe.mpr hvs.2).trans hs)).1
  -- The stochastic integrals agree before the stop.
  have hSσ' : MeasurableSet[ℱ.predictable] (stopSet σ') := measurableSet_stopSet hσ'
  have hrow : ∀ i, restrictRow (K : ℝ≥0) (stopSet σ') hSσ' (c.ampRows X i) =
      restrictRow (K : ℝ≥0) (stopSet σ') hSσ' (w.rows a i) := by
    intro i
    have hp : ∀ᵐ z ∂predMeasure ℱ μ K, z ∈ stopSet σ' → ∀ j,
        c.ampRows X i j z = w.rows a i j z := by
      apply CountableScopeRepair.ae_pred_of_time
      · have hm : MeasurableSet[ℱ.predictable] ((stopSet σ')ᶜ ∪
            ⋂ j, {z | c.ampRows X i j z = w.rows a i j z}) := by
          let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
          exact hSσ'.compl.union (MeasurableSet.iInter fun j ↦
            (Lp.stronglyMeasurable _).measurableSet_eq_fun (Lp.stronglyMeasurable _))
        convert hm using 1
        ext z
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_iInter]
        tauto
      · filter_upwards [hCI] with ω hω
        by_cases hωS : ω ∈ S
        · filter_upwards [hω hωS] with v hv hvst j
          have hvσ : (v : WithTop ℝ≥0) ≤ σ ω := by
            simpa only [stopSet, σ', bandTime, hωS, ite_true, mem_ofPred_eq] using hvst
          exact (hv hvσ).2 i j
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hvK hvst
          have h0' : (v : WithTop ℝ≥0) ≤ 0 := by
            simpa only [stopSet, σ', bandTime, hωS, ite_false, mem_ofPred_eq] using hvst
          exact absurd (WithTop.coe_le_coe.mp h0') (not_le.mpr hvK.1)
    apply Subtype.ext
    funext j
    change restrictPred (stopSet σ') hSσ' (c.ampRows X i j) =
      restrictPred (stopSet σ') hSσ' (w.rows a i j)
    apply Lp.ext
    filter_upwards [coeFn_indicatorCLM (stopSet σ') hSσ' (c.ampRows X i j),
      coeFn_indicatorCLM (stopSet σ') hSσ' (w.rows a i j), hp] with z h1 h2 h3
    rw [h1, h2]
    by_cases hz : z ∈ stopSet σ'
    · rw [indicator_of_mem hz, indicator_of_mem hz, h3 hz j]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  have hM : ∀ᵐ ω ∂μ, ∀ i, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ σ' ω →
      rowCont hB K (c.ampRows X i) s ω = rowCont hB K (w.rows a i) s ω := by
    have h1 := ae_all_iff.mpr fun i ↦ rowCont_stopSet hB (K : ℝ≥0) (c.ampRows X i) hσ'
    have h2 := ae_all_iff.mpr fun i ↦ rowCont_stopSet hB (K : ℝ≥0) (w.rows a i) hσ'
    filter_upwards [h1, h2] with ω h1 h2 i s hs
    have e1 := h1 i s
    have e2 := h2 i s
    rw [hrow i] at e1
    have hstop : ∀ f : ℝ≥0 → Ω → ℝ, stoppedProcess f σ' s ω = f s ω := fun f ↦ by
      simp only [stoppedProcess, min_eq_left hs]
      rfl
    rw [hstop] at e1 e2
    exact e1.symm.trans e2
  -- The experiment is the reflected free path before the stop.
  have hsolEq : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ' ω →
      Z t ω = c.solPath hB (.floor mindFloor) x₀ X t ω := by
    filter_upwards [hD, hM, w.equation, c.continuous_freePath hB x₀ X, E.normal.lower_monotone,
      E.normal.zero, E.normal.net, E.normal.lower_absent, E.normal.upper_absent,
      E.normal.lower_support, E.normal.trace_zero, E.observed.physical, h0]
      with ω hDω hMω heqω hfree hmon hzero hnet hlabs huabs hsupp htrace hphys h0ω t ht
    set P : ℝ≥0 → MindState (Fin (N a)) (n a) (V a) (Λ a) :=
      fun s ↦ c.freePath hB x₀ X s ω
    have hpush0 : ∀ c', E.observed.push a 0 ω c' = 0 := by
      intro c'
      rw [hnet a 0, (hzero a).1, (hzero a).2]
      simp
    have hupper : ∀ c' s, E.normal.upper a s ω c' = 0 := fun c' s ↦
      huabs a c' (floor.upper a c') s
    have hpushL : ∀ c' s, E.observed.push a s ω c' = E.normal.lower a s ω c' := by
      intro c' s
      rw [hnet a s]
      simp [hupper c' s]
    by_cases hωS : ω ∈ S
    · have htσ : (t : WithTop ℝ≥0) ≤ σ ω := by
        simpa only [σ', bandTime, hωS, ite_true] using ht
      have htK := hsK ω t htσ
      change bandPath S (E.observed.path a) σ x₀ t ω = _
      rw [bandPath_of_mem hωS htσ]
      have hx0 : x₀ ω = E.observed.path a 0 ω := by
        change clampBox (p : ℝ≥0) (s₀ ω) = _
        rw [← hωS.1, startLevel_identifies, hωS.2]
      have hstar : ∀ s ≤ t, P s = E.observed.path a s ω - E.observed.push a s ω := by
        intro s hst
        have hsσ : (s : WithTop ℝ≥0) ≤ σ ω := (WithTop.coe_le_coe.mpr hst).trans htσ
        have hsw : s ≤ w.time ω :=
          WithTop.coe_le_coe.mp (hsσ.trans (compTime_le_window E a u τ K U nb ω))
        have he := heqω a s (hsK ω s hsσ)
        rw [min_eq_left hsw] at he
        have hd := hDω hωS s hsσ
        have hm : rowVector hB K (c.ampRows X) s ω = fun i ↦ rowCont hB K (w.rows a i) s ω :=
          funext fun i ↦ hMω i s (by simpa only [σ', bandTime, hωS, ite_true] using hsσ)
        change x₀ ω + driftPath (fun z ↦ c.drift z (X z)) K s ω +
          rowVector hB K (c.ampRows X) s ω = _
        rw [hd, hm, hx0, he]
        abel
      change E.observed.path a t ω = reflectPath (.floor mindFloor) K P t
      funext i
      rw [reflectPath_floor_eq K mindFloor hfree t i, min_eq_left htK]
      rcases i with ⟨i, j⟩ | (i | (⟨i, b, v⟩ | ⟨i, l⟩))
      · have hl : E.observed.push a t ω (.inl (i, j)) = 0 := by
          rw [hpushL, hlabs a _ (floor.links a i j) t]
        simp only [floorPush, mindFloor, Sum.elim_inl, dite_eq_ite, ite_self, Bool.false_eq_true,
          ite_false, add_zero]
        rw [hstar t le_rfl]
        simp [hl]
      · have hfl := floorPush_eq_of_normal K mindFloor hfree (i := .inr (.inl i)) rfl
          (l := fun s ↦ E.observed.push a s ω (.inr (.inl i)))
          ((continuous_apply _).comp (E.observed.push_continuous a ω)) htK (hpush0 _)
          (fun s s' hss _ ↦ by
            rw [hpushL, hpushL]
            exact hmon a (.inr (.inl i)) hss)
          (fun s hs ↦ by
            rw [hstar s hs]
            have h := (hphys a s).1 i
            simp only [Pi.sub_apply, sub_add_cancel]
            exact h)
          (fun s s' hss hs't hpos ↦ by
            rw [hpushL, hpushL]
            apply hsupp a _ 0 (floor.activity a i) s s' hss
            intro v hv
            have h := hpos v hv
            rw [hstar v (hv.2.trans hs't)] at h
            simpa only [Pi.sub_apply, sub_add_cancel] using h)
        rw [hfl, hstar t le_rfl]
        simp
      · have hl : E.observed.push a t ω (.inr (.inr (.inl (i, b, v)))) = 0 := by
          rw [hpushL, hlabs a _ (floor.values a i b v) t]
        simp only [floorPush, mindFloor, Sum.elim_inr, Sum.elim_inl, dite_eq_ite, ite_self,
          Bool.false_eq_true, ite_false, add_zero]
        rw [hstar t le_rfl]
        simp [hl]
      · simp only [floorPush, mindFloor, Sum.elim_inr, dite_eq_ite, ite_self,
          Bool.false_eq_true, ite_false, add_zero]
        rw [hstar t le_rfl]
        simp [htrace a t i l]
    · have ht0 : t = 0 := by
        have h : (t : WithTop ℝ≥0) ≤ 0 := by
          simpa only [σ', bandTime, hωS, ite_false] using ht
        exact WithTop.coe_le_coe.mp h |>.antisymm zero_le
      subst ht0
      change bandPath S (E.observed.path a) σ x₀ 0 ω = _
      simp only [bandPath, hωS, ite_false]
      have hP0 : P 0 = x₀ ω := by
        change x₀ ω + driftPath (fun z ↦ c.drift z (X z)) K 0 ω +
          rowVector hB K (c.ampRows X) 0 ω = _
        have hd : driftPath (fun z ↦ c.drift z (X z)) K 0 ω = 0 := by
          simp [driftPath]
        have hm : rowVector hB K (c.ampRows X) 0 ω = 0 :=
          funext fun i ↦ rowCont_zero hB _ _ ω
        rw [hd, hm]
        simp
      have hx₀p : ∀ i, 0 ≤ x₀ ω (.inr (.inl i)) := by
        intro i
        change 0 ≤ max (-((p : ℝ≥0) : ℝ)) (min (p : ℝ≥0) (s₀ ω (.inr (.inl i))))
        rw [← h0ω]
        exact le_max_of_le_right (le_min (by positivity) ((hphys a 0).1 i))
      change x₀ ω = reflectPath (.floor mindFloor) K P 0
      funext i
      rw [reflectPath_floor_eq K mindFloor hfree 0 i, min_eq_left zero_le, hP0]
      rcases i with ⟨i, j⟩ | (i | (⟨i, b, v⟩ | ⟨i, l⟩))
      · simp [floorPush, mindFloor]
      · have hfl := floorPush_eq_of_normal K mindFloor hfree (i := .inr (.inl i)) rfl
          (l := fun _ ↦ 0) continuous_const zero_le rfl (fun _ _ _ _ ↦ le_rfl)
          (fun s hs ↦ by
            rw [nonpos_iff_eq_zero.mp hs]
            simpa [P, hP0] using hx₀p i)
          (fun _ _ _ _ _ ↦ rfl)
        rw [hfl]
        simp
      · simp [floorPush, mindFloor]
      · simp [floorPush, mindFloor]
  have hsol : c.IsSolutionUntil (μ := μ) (T := (K : ℝ≥0)) hB (.floor mindFloor) x₀ σ' Z :=
    ⟨hZc, hZa, hZm, hsolEq⟩
  have hcut := HSLipschitzCoeff.IsSolution.isSolutionUntil hB (Rz.solves nb) σ'
  have hag := HSLipschitzCoeff.eq_of_agree_until_of_until hB hσ' hnull (.floor mindFloor) c c
    hsol hcut (.of_forall fun _ _ _ _ ↦ ⟨rfl, rfl⟩)
  filter_upwards [hag, Rz.identifies, Ip.identifies, r.identifies] with ω hagω hRz hIp hr hωS t ht
  have hE : ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ σ ω →
      E.observed.path a s ω = Rz.cutoffs nb s ω := by
    intro s hs
    rw [← bandPath_of_mem (X := E.observed.path a) (x₀ := x₀) hωS hs]
    exact hagω s (by simpa only [σ', bandTime, hωS, ite_true] using hs)
  have hex : σ ω ≤ exitTime (Rz.cutoffs nb) nb ω :=
    le_exitTime_of_agree (E.observed.continuous a ω) ((Rz.solves nb).1 ω)
      (compTime_le_exit E a u τ K U nb ω) hE
  calc E.observed.path a t ω = Rz.cutoffs nb t ω := hE t ht
    _ = Rz.path t ω := (hRz nb t (ht.trans hex)).symm
    _ = Ip.path t ω := (hIp U t (ht.trans (compTime_le_occupation E a u τ K U nb ω))).symm
    _ = R.path t ω := by rw [R.identifies ω t, hωS.1]
    _ = r.path t ω := (hr K t (hsK ω t ht)).symm

/-- **A complete experiment is the constructed realization of its own input and mode.** If its
received input and focus mode agree with a progressive input and a binary mode up to a stopping
time, its path agrees, up to that time, with the global realization of that input and mode from
its own start, at the instance's drift and any loading equal to its amplitude on physical
arguments. Every entering level, input level and state box is covered. -/
theorem path_eq_realization [ℱ.IsRightContinuous]
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (floor : A674GeneralNoise.FloorOnly E)
    {u q : ℝ≥0 → Ω → Fin (N a) → ℝ} (hu : Progressive ℱ u) (hq : Progressive ℱ q)
    (hlocal : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hqb : ∀ t ω, ‖q t ω‖ ≤ 1)
    {d : MindDriftData (Fin (N a)) (n a) (V a) (Λ a)} (hd : (E.observed.member a).drift = d)
    {L : NativeHSLoading (Fin (N a)) (n a) (V a) (Λ a) J}
    (hL : ∀ u' q' s, 0 ≤ u' → (∀ i, q' i ∈ ({0, 1} : Set ℝ)) → PhysicalMindState s →
      ∀ c j, L.amp (u', q', s) c j = (E.observed.member a).amplitude (s, u', q') c j)
    {s₀ : Ω → MindState (Fin (N a)) (n a) (V a) (Λ a)} (hs₀ : StronglyMeasurable[ℱ 0] s₀)
    (r : NativeGlobalRealization (extendMindData d) L hB s₀ u q)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hin : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → E.observed.input t ω a = u t ω)
    (hmo : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → E.observed.rawMode t ω a = q t ω)
    (h0 : ∀ᵐ ω ∂μ, E.observed.path a 0 ω = s₀ ω) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → E.observed.path a t ω = r.path t ω := by
  have hloc := ae_all_iff.mpr fun K ↦ ae_all_iff.mpr fun p ↦ ae_all_iff.mpr fun U ↦
    ae_all_iff.mpr fun nb ↦ local_identify hnull floor hu hq hqb hd hL hs₀ r hτ hin hmo h0 K p U nb
  filter_upwards [hloc, E.equations.coverage, hlocal, h0] with ω hω hcov hlocω h0ω t ht
  obtain ⟨K, hK⟩ := hcov t
  obtain ⟨U, hU⟩ := occupationStop_coverage hu ω hlocω t
  obtain ⟨nb, hnb⟩ := (eventually_lt_exitTime (E.observed.continuous a ω) t).exists
  exact hω K (startLevel s₀ ω) U nb ⟨rfl, h0ω⟩ t
    (le_min (le_min (le_min ht hU.le) hnb.le) (WithTop.coe_le_coe.mpr hK))

end
end MindFormal.A914PrimitiveLaw
