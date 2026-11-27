import MindFormal.Run.A771GlobalWellPosed.Stages
import MindFormal.Tools.A771GlobalWellPosed.Localization
set_option linter.style.header false

/-!
02.12, G01: **two processes solving the mind's equation on their own records agree.** A process
solves the equation at a bridge (`SolvesOwn`) when it starts at the given start and, almost surely,
at every time up to its own exit from the bridge's ball and clamp it is the activity-floor
reflection of its free path: the start, the drift integral and the integral against the sources of
the mind's own coefficients read along the process itself (`ownCoeff`), at its clamped state. No
moment of the process, no stage of a constructed run and no stopping-time property of its exit is
assumed. Two such processes from one start agree up to the earlier of their exits on every path
starting in the ball (`candidates_agree`): stage by stage, up to the next switch of either their
coefficients read the same accepted history, so the clamped processes, set to zero off the
start's ball, solve one equation and agree there (`agree_of_args`, by the Grönwall step of
`eq_of_agree_cut`); agreeing paths have the same next switch and the same accepted records
(`firstNew_of_agree`, `censor_eq_of_agree`); after the last stage the switch is at infinity.
-/

namespace MindFormal.A771GlobalWellPosed
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)
open MindFormal.StateMindData MindFormal.ItoFiltration

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T]
  [Fintype Λ] [Fintype J] {M : StateMindData Ω N n T Λ J}
  {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ} (hX : ∀ ω, Continuous fun t ↦ X t ω)
  (hXa : StronglyAdapted M.filtration X)

/-- 02.12: the class of a process clamped to the bridge's ball, in the integrand space. -/
def clampLp : Lp (CoordinateIndex (Fin N) n T Λ → ℝ) 2
    (predMeasure M.filtration M.μ M.horizon) :=
  (memLp_clampCandidate (μ := M.μ) (T := M.horizon) M.radius hX hXa).toLp _

/-- **02.12, G01: a process solves the mind's equation on its own records at a bridge**, from the
start `x₀`: it starts at `x₀` almost surely, and almost surely, at every time within the bridge's
horizon up to its own exit (the first time it reaches the bridge's radius, or the last time its
world input along its own action record stays within the clamp at almost every time), it is the
bridge's reflection (at the activity floor) of `x₀` plus the drift integral plus the integral
against the ground's sources of the mind's own coefficients read along it (`ownCoeff`), at its
state clamped to the ball. -/
def SolvesOwn (x₀ : Ω → MindState (Fin N) n T Λ) : Prop :=
  (∀ᵐ ω ∂M.μ, X 0 ω = x₀ ω) ∧
    ∀ᵐ ω ∂M.μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ownExit M hX ω → t ≤ M.horizon →
      X t ω = ((ownCoeff M hX hXa).truncate M.radius).solPath M.sources M.ranges.pathReflection
        x₀ (clampLp hX hXa) t ω

/-- The time `ρ` on the paths of `A`, and zero off them. -/
def onSet (A : Set Ω) (ρ : Ω → WithTop ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  min (ρ ω) (A.indicator (fun _ ↦ ⊤) ω)

omit mΩ [Fintype T] [Fintype Λ] [Fintype J] in
theorem onSet_of_mem {A : Set Ω} {ρ : Ω → WithTop ℝ≥0} {ω : Ω} (h : ω ∈ A) :
    onSet A ρ ω = ρ ω := by
  simp [onSet, h]

omit mΩ [Fintype T] [Fintype Λ] [Fintype J] in
theorem onSet_of_not_mem {A : Set Ω} {ρ : Ω → WithTop ℝ≥0} {ω : Ω} (h : ω ∉ A) :
    onSet A ρ ω = 0 := by
  simp [onSet, h]

omit [Fintype T] [Fintype Λ] [Fintype J] in
theorem measurableSet_stopSet_onSet {ℱ : Filtration ℝ≥0 mΩ} {A : Set Ω}
    (hA : MeasurableSet[ℱ 0] A) {ρ : Ω → WithTop ℝ≥0}
    (hρ : MeasurableSet[ℱ.predictable] (stopSet ρ)) :
    MeasurableSet[ℱ.predictable] (stopSet (onSet A ρ)) := by
  classical
  have hst : IsStoppingTime ℱ (A.indicator (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0))) := by
    intro t
    have he : {ω | A.indicator (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) ω ≤ t} = Aᶜ := by
      ext ω
      by_cases h : ω ∈ A
      · simp only [Set.mem_ofPred_eq, Set.indicator_of_mem h, Set.mem_compl_iff, h,
          not_true_eq_false, iff_false]
        exact not_le.mpr (WithTop.coe_lt_top t)
      · simp only [Set.mem_ofPred_eq, Set.indicator_of_notMem h, Set.mem_compl_iff, h,
          not_false_eq_true, iff_true]
        exact zero_le
    rw [he]
    exact (ℱ.mono zero_le _ hA).compl
  have he : stopSet (onSet A ρ) = stopSet ρ ∩ stopSet (A.indicator fun _ ↦ ⊤) := by
    ext z
    change (z.1 : WithTop ℝ≥0) ≤ min (ρ z.2) _ ↔ _
    exact le_min_iff
  rw [he]
  exact hρ.inter (measurableSet_stopSet hst)

open Classical in
/-- 02.12: the clamped process on the paths of `A`, zero off them. -/
def zeroOff (A : Set Ω) (t : ℝ≥0) (ω : Ω) : MindState (Fin N) n T Λ :=
  if ω ∈ A then clampCandidate M.radius X t ω else 0

include hX hXa in
theorem zeroOff_spec [IsProbabilityMeasure M.μ] {A : Set Ω}
    (hA : MeasurableSet[M.filtration 0] A) :
    (∀ ω, Continuous fun t ↦ zeroOff (M := M) (X := X) A t ω) ∧
      StronglyAdapted M.filtration (zeroOff (M := M) (X := X) A) ∧
      MemLp (fun z : ℝ≥0 × Ω ↦ zeroOff (M := M) (X := X) A z.1 z.2) 2
        (predMeasure M.filtration M.μ M.horizon) := by
  classical
  have hc : ∀ ω, Continuous fun t ↦ zeroOff (M := M) (X := X) A t ω := by
    intro ω
    by_cases h : ω ∈ A
    · simpa [zeroOff, h] using continuous_clampCandidate M.radius hX ω
    · simpa [zeroOff, h] using continuous_const
  have ha : StronglyAdapted M.filtration (zeroOff (M := M) (X := X) A) := by
    intro t
    exact StronglyMeasurable.ite ((M.filtration.mono zero_le) _ hA)
      (adapted_clampCandidate M.radius hXa t) stronglyMeasurable_const
  refine ⟨hc, ha, ?_⟩
  have hp := StronglyAdapted.isStronglyPredictable_of_leftContinuous ha
    (fun ω _ ↦ (hc ω).continuousWithinAt)
  let : MeasurableSpace (ℝ≥0 × Ω) := M.filtration.predictable
  refine MemLp.of_bound hp.aestronglyMeasurable M.radius (Eventually.of_forall fun z ↦ ?_)
  simp only [zeroOff]
  split_ifs
  · exact mem_closedBall_zero_iff.mp (clampBox_mem M.radius (X z.1 z.2))
  · simp

include hXa in
/-- **The clamped process, zero off the start's ball, solves the equation up to the time on the
ball**: from the start set to zero off the ball. -/
theorem zeroOff_isSolutionUntil {x₀ : Ω → MindState (Fin N) n T Λ}
    (hx₀ : StronglyMeasurable[M.filtration 0] x₀) (hsol : SolvesOwn hX hXa x₀)
    {ρ : Ω → WithTop ℝ≥0} (hρ : ∀ ω, ρ ω ≤ ownExit M hX ω)
    (hρH : ∀ ω, ρ ω ≤ M.horizon) :
    let A := {ω | ‖x₀ ω‖ ≤ M.radius}
    ((ownCoeff M hX hXa).truncate M.radius).IsSolutionUntil (μ := M.μ) (T := M.horizon)
      M.sources M.ranges.pathReflection (fun ω ↦ if ω ∈ A then x₀ ω else 0) (onSet A ρ)
      (zeroOff (M := M) (X := X) A) := by
  classical
  intro A
  have hA : MeasurableSet[M.filtration 0] A :=
    (continuous_norm.measurable.comp hx₀.measurable) measurableSet_Iic
  obtain ⟨hc, ha, hm⟩ := zeroOff_spec hX hXa hA
  refine ⟨hc, ha, hm, ?_⟩
  set c := (ownCoeff M hX hXa).truncate M.radius
  set x₀A : Ω → MindState (Fin N) n T Λ := fun ω ↦ if ω ∈ A then x₀ ω else 0
  -- on the ball the two classes agree at almost every time
  have hcl : ∀ᵐ ω ∂M.μ, ω ∈ A → ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 M.horizon)),
      (clampLp hX hXa) (s, ω) = (hm.toLp _) (s, ω) := by
    have h1 := ae_section_eq_of_ae_eq (μ := M.μ) (T := M.horizon) (Lp.stronglyMeasurable _)
      (StronglyAdapted.isStronglyPredictable_of_leftContinuous (adapted_clampCandidate M.radius hXa)
        (fun ω _ ↦ (continuous_clampCandidate M.radius hX ω).continuousWithinAt))
      (memLp_clampCandidate (μ := M.μ) (T := M.horizon) M.radius hX hXa).coeFn_toLp
    have h2 := ae_section_eq_of_ae_eq (μ := M.μ) (T := M.horizon) (Lp.stronglyMeasurable _)
      (StronglyAdapted.isStronglyPredictable_of_leftContinuous ha
        (fun ω _ ↦ (hc ω).continuousWithinAt)) hm.coeFn_toLp
    filter_upwards [h1, h2] with ω h1 h2 hωA
    filter_upwards [h1, h2] with s hs1 hs2
    rw [clampLp, hs1, hs2]
    simp [zeroOff, hωA]
  have hcong := solPath_congr_on (A := A) M.brownian c M.ranges.pathReflection
    (x₁ := x₀) (x₂ := x₀A) (fun ω hω ↦ by simp [x₀A, hω]) hcl
  filter_upwards [hsol.1, hsol.2, hcong, c.continuous_freePath M.brownian x₀A (hm.toLp _)]
    with ω h0 heq hcg hfree t ht
  by_cases hωA : ω ∈ A
  · rw [onSet_of_mem hωA] at ht
    have hx0 : ‖X 0 ω‖ ≤ M.radius := by rw [h0]; exact hωA
    have hex : (t : WithTop ℝ≥0) ≤ exitTime X M.radius ω := (ht.trans (hρ ω)).trans
      (min_le_left _ _)
    rw [show zeroOff (M := M) (X := X) A t ω = clampCandidate M.radius X t ω from ite_eq_left hωA,
      clampCandidate_eq_until_exit M.radius (hX ω) hx0 hex,
      heq t (ht.trans (hρ ω)) (WithTop.coe_le_coe.mp (ht.trans (hρH ω))), hcg hωA t]
  · rw [onSet_of_not_mem hωA, nonpos_iff_eq_zero, WithTop.coe_eq_zero] at ht
    subst ht
    rw [show zeroOff (M := M) (X := X) A 0 ω = 0 from ite_eq_right hωA]
    have hz : c.freePath M.sources x₀A (hm.toLp _) 0 ω = 0 := by
      simp only [LipschitzCoeff.freePath, x₀A, hωA, ite_false, driftPath, min_eq_left zero_le,
        Ioc_self, Measure.restrict_empty, integral_zero_measure, zero_add,
        (itoVecCont_spec M.brownian M.horizon _).2.1]
      rfl
    change 0 = reflectPath M.ranges.pathReflection M.horizon
      (fun s ↦ c.freePath M.sources x₀A (hm.toLp _) s ω) 0
    rw [reflectPath_eq_of_eqOn M.ranges.pathReflection M.horizon hfree continuous_const
      (q := fun _ ↦ 0) (fun s hs ↦ by rw [nonpos_iff_eq_zero.mp hs, hz])]
    rw [reflectPath_of_continuous M.ranges.pathReflection M.horizon continuous_const]
    have : toHorizon M.horizon (fun _ : ℝ≥0 ↦ (0 : CoordinateIndex (Fin N) n T Λ → ℝ))
        continuous_const = 0 := rfl
    rw [this, M.ranges.pathReflection.map_zero]
    rfl

variable {X' : ℝ≥0 → Ω → MindState (Fin N) n T Λ} (hX' : ∀ ω, Continuous fun t ↦ X' t ω)
  (hX'a : StronglyAdapted M.filtration X')

include hX hXa hX' hX'a in
/-- **Agreement where the coefficients' arguments agree**: two processes solving the equation from
one start agree, on every path starting in the ball, up to any time no later than both exits and
with predictable interval, at almost every positive time before which the mind's own coefficients
along the two read the same arguments. -/
theorem agree_of_args {x₀ : Ω → MindState (Fin N) n T Λ}
    (hx₀ : StronglyMeasurable[M.filtration 0] x₀) (hsol : SolvesOwn hX hXa x₀)
    (hsol' : SolvesOwn hX' hX'a x₀) {ρ : Ω → WithTop ℝ≥0}
    (hρS : MeasurableSet[M.filtration.predictable] (stopSet ρ))
    (hρ : ∀ ω, ρ ω ≤ ownExit M hX ω) (hρ' : ∀ ω, ρ ω ≤ ownExit M hX' ω)
    (hρH : ∀ ω, ρ ω ≤ M.horizon)
    (hargs : ∀ᵐ ω ∂M.μ, ‖x₀ ω‖ ≤ M.radius → ∀ᵐ s : ℝ≥0 ∂timeMeasure, 0 < s →
      (s : WithTop ℝ≥0) ≤ ρ ω → ∀ x, M.pieceArgs (fun _ ↦ 0) (ownRecs M hX) (s, ω) x =
        M.pieceArgs (fun _ ↦ 0) (ownRecs M hX') (s, ω) x) :
    ∀ᵐ ω ∂M.μ, ‖x₀ ω‖ ≤ M.radius → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ρ ω → X t ω = X' t ω := by
  classical
  set A := {ω | ‖x₀ ω‖ ≤ M.radius}
  have hA : MeasurableSet[M.filtration 0] A :=
    (continuous_norm.measurable.comp hx₀.measurable) measurableSet_Iic
  have hZ := zeroOff_isSolutionUntil hX hXa hx₀ hsol hρ hρH
  have hZ' := zeroOff_isSolutionUntil hX' hX'a hx₀ hsol' hρ' hρH
  have hS := measurableSet_stopSet_onSet hA hρS
  set c := (ownCoeff M hX hXa).truncate M.radius
  set c' := (ownCoeff M hX' hX'a).truncate M.radius
  set Z := zeroOff (M := M) (X := X) A
  have hZp : Measurable[M.filtration.predictable] fun z : ℝ≥0 × Ω ↦ Z z.1 z.2 :=
    (StronglyAdapted.isStronglyPredictable_of_leftContinuous hZ.2.1 fun ω _ ↦
      (hZ.1 ω).continuousWithinAt).measurable
  have hP : MeasurableSet[M.filtration.predictable] {z : ℝ≥0 × Ω | z ∈ stopSet (onSet A ρ) →
      c.drift z (Z z.1 z.2) = c'.drift z (Z z.1 z.2) ∧
        c.amp z (Z z.1 z.2) = c'.amp z (Z z.1 z.2)} := by
    let : MeasurableSpace (ℝ≥0 × Ω) := M.filtration.predictable
    have he : {z : ℝ≥0 × Ω | z ∈ stopSet (onSet A ρ) → c.drift z (Z z.1 z.2) =
        c'.drift z (Z z.1 z.2) ∧ c.amp z (Z z.1 z.2) = c'.amp z (Z z.1 z.2)} =
          (stopSet (onSet A ρ))ᶜ ∪ ({z | c.drift z (Z z.1 z.2) = c'.drift z (Z z.1 z.2)} ∩
            {z | c.amp z (Z z.1 z.2) = c'.amp z (Z z.1 z.2)}) := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff]
      tauto
    rw [he]
    exact hS.compl.union (((c.stronglyMeasurable_drift hZp).measurableSet_eq_fun
      (c'.stronglyMeasurable_drift hZp)).inter
        ((stronglyMeasurable_coeff_comp c.amp_meas (fun z ↦ (c.amp_lip z).continuous)
          hZp).measurableSet_eq_fun (stronglyMeasurable_coeff_comp c'.amp_meas
            (fun z ↦ (c'.amp_lip z).continuous) hZp)))
  have hz : ∀ᵐ s : ℝ≥0 ∂timeMeasure, s ≠ 0 := by
    refine ae_iff.mpr ?_
    simpa using MathFin.ItoIntegralL2.timeMeasure_singleton 0
  have hagP := ae_predMeasure_of_ae_ae (T := M.horizon) hP (by
    filter_upwards [hargs] with ω hω
    by_cases hωA : ω ∈ A
    · filter_upwards [hω hωA, hz] with s hs hs0 hsτ
      have hsρ : (s : WithTop ℝ≥0) ≤ ρ ω := by
        have := hsτ
        change (s : WithTop ℝ≥0) ≤ onSet A ρ ω at this
        rwa [onSet_of_mem hωA] at this
      have h := hs (pos_iff_ne_zero.mpr hs0) hsρ (clampBox M.radius (Z s ω))
      refine ⟨?_, ?_⟩
      · change M.driftMap (M.pieceArgs _ (ownRecs M hX) (s, ω) _) =
          M.driftMap (M.pieceArgs _ (ownRecs M hX') (s, ω) _)
        rw [h]
      · change M.amp (M.pieceArgs _ (ownRecs M hX) (s, ω) _) =
          M.amp (M.pieceArgs _ (ownRecs M hX') (s, ω) _)
        rw [h]
    · filter_upwards [hz] with s hs0 hsτ
      exfalso
      change (s : WithTop ℝ≥0) ≤ onSet A ρ ω at hsτ
      rw [onSet_of_not_mem hωA, nonpos_iff_eq_zero, WithTop.coe_eq_zero] at hsτ
      exact hs0 hsτ)
  have heq := LipschitzCoeff.eq_of_agree_cut M.brownian hS M.ranges.pathReflection c c' hZ hZ'
    (fun Y Y' ↦ LipschitzCoeff.freePath_sub_eq_stopDiff M.brownian hS _ _ _ Y Y') hagP
  filter_upwards [heq, hsol.1, hsol'.1] with ω h h0 h0' hωA t ht
  have h1 := h t (by rw [onSet_of_mem (A := A) hωA]; exact ht)
  rw [show zeroOff (M := M) (X := X) A t ω = clampCandidate M.radius X t ω from ite_eq_left hωA,
    show zeroOff (M := M) (X := X') A t ω = clampCandidate M.radius X' t ω from
      ite_eq_left hωA] at h1
  have hx0 : ‖X 0 ω‖ ≤ M.radius := by rw [h0]; exact hωA
  have hx0' : ‖X' 0 ω‖ ≤ M.radius := by rw [h0']; exact hωA
  rwa [clampCandidate_eq_until_exit M.radius (hX ω) hx0 ((ht.trans (hρ ω)).trans
      (min_le_left _ _)),
    clampCandidate_eq_until_exit M.radius (hX' ω) hx0' ((ht.trans (hρ' ω)).trans
      (min_le_left _ _))] at h1

/-- Two processes' stages agree up to `σ`: every switch of the first at or before `σ` is a switch
of the second at the same time with the same accepted records, and every switch of the first
after `σ` is after `σ` in the second too. -/
def CStagesAgree (k : ℕ) (ω : Ω) (σ : WithTop ℝ≥0) : Prop :=
  ∀ j ≤ k, ((candStage hX hXa j).time ω ≤ σ →
      (candStage hX' hX'a j).time ω = (candStage hX hXa j).time ω ∧
        (candStage hX' hX'a j).hist ω = (candStage hX hXa j).hist ω) ∧
    (σ < (candStage hX hXa j).time ω → σ < (candStage hX' hX'a j).time ω)

/-- **Where the stages agree, the coefficients read the same arguments**: at every positive time up
to `σ` and both next switches. -/
theorem args_agree_of_stages {k : ℕ} {ω : Ω} {σ : WithTop ℝ≥0}
    (hag : CStagesAgree hX hXa hX' hX'a k ω σ) {s : ℝ≥0} (hs0 : 0 < s)
    (hsσ : (s : WithTop ℝ≥0) ≤ σ) (hs1 : (s : WithTop ℝ≥0) ≤ (candStage hX hXa (k + 1)).time ω)
    (hs1' : (s : WithTop ℝ≥0) ≤ (candStage hX' hX'a (k + 1)).time ω)
    (x : MindState (Fin N) n T Λ) :
    M.pieceArgs (fun _ ↦ 0) (ownRecs M hX) (s, ω) x =
      M.pieceArgs (fun _ ↦ 0) (ownRecs M hX') (s, ω) x := by
  classical
  have hex : ∃ j, (s : WithTop ℝ≥0) ≤ (candStage hX hXa (j + 1)).time ω := ⟨k, hs1⟩
  set j := Nat.find hex with hjdef
  have hj1 : (s : WithTop ℝ≥0) ≤ (candStage hX hXa (j + 1)).time ω := Nat.find_spec hex
  have hjk : j ≤ k := Nat.find_min' hex hs1
  have hj0 : (candStage hX hXa j).time ω < (s : WithTop ℝ≥0) := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0]
      change ((0 : ℝ≥0) : WithTop ℝ≥0) < s
      exact WithTop.coe_lt_coe.mpr hs0
    · have hm := Nat.find_min hex (show j - 1 < j by omega)
      rw [show j - 1 + 1 = j by omega] at hm
      exact not_le.mp hm
  obtain ⟨hθ, -⟩ := hag j hjk
  obtain ⟨-, hhj⟩ := hθ (hj0.le.trans hsσ)
  have hj1' : (s : WithTop ℝ≥0) ≤ (candStage hX' hX'a (j + 1)).time ω := by
    rcases Nat.lt_or_eq_of_le hjk with hlt | heq
    · obtain ⟨h1, h2⟩ := hag (j + 1) hlt
      by_cases hle : (candStage hX hXa (j + 1)).time ω ≤ σ
      · rw [(h1 hle).1]
        exact hj1
      · exact hsσ.trans (h2 (not_le.mp hle)).le
    · rw [heq]
      exact hs1'
  rw [ownArgs_eq_stage hX hXa (candStage hX hXa j) (candStage_inv hX hXa j ω) hj1 x,
    ownArgs_eq_stage hX' hX'a (candStage hX' hX'a j) (candStage_inv hX' hX'a j ω) hj1' x, hhj]

/-- **Agreeing paths have the same next switch and the same accepted records.** If the stages
agree up to `σ` through stage `k` and the two paths agree up to `σ` and both next switches, the
stages agree through stage `k + 1`. -/
theorem stagesAgree_succ {k : ℕ} {ω : Ω} {σ : WithTop ℝ≥0}
    (hag : CStagesAgree hX hXa hX' hX'a k ω σ)
    (hst : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ min σ (min ((candStage hX hXa (k + 1)).time ω)
      ((candStage hX' hX'a (k + 1)).time ω)) → X t ω = X' t ω) :
    CStagesAgree hX hXa hX' hX'a (k + 1) ω σ := by
  intro j hj
  rcases Nat.lt_or_eq_of_le hj with hjk | rfl
  · exact hag j (Nat.lt_succ_iff.mp hjk)
  set a := (candStage hX hXa (k + 1)).time ω
  set b := (candStage hX' hX'a (k + 1)).time ω
  set θ := (candStage hX hXa k).time ω
  set h := (candStage hX hXa k).hist ω
  have ha : a = max θ
      (firstNew M.cap (procRecords M.reads M.pause M.pause_pos hX M.horizon ω) h) := rfl
  have hb : b = max ((candStage hX' hX'a k).time ω)
      (firstNew M.cap (procRecords M.reads M.pause M.pause_pos hX' M.horizon ω)
        ((candStage hX' hX'a k).hist ω)) := rfl
  obtain ⟨hk1, hk2⟩ := hag k le_rfl
  -- where the earlier switch is at or before `σ`, the two switches agree
  have hmin : min a b ≤ σ → a = b ∧
      (candStage hX' hX'a (k + 1)).hist ω = (candStage hX hXa (k + 1)).hist ω := by
    intro hm
    have hθσ : θ ≤ σ := by
      by_contra hlt
      have h1 := hk2 (not_le.mp hlt)
      have : σ < min a b := lt_min ((not_le.mp hlt).trans_le (le_max_left _ _))
        (h1.trans_le (le_max_left _ _))
      exact absurd hm (not_le.mpr this)
    obtain ⟨hθ', hh'⟩ := hk1 hθσ
    have hb' : b = max θ (firstNew M.cap (procRecords M.reads M.pause M.pause_pos hX' M.horizon ω)
        h) := by rw [hb, hθ', hh']
    have hab : a = b := by
      rcases le_total a b with hle | hle
      · have hagr : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ max θ
            (firstNew M.cap (procRecords M.reads M.pause M.pause_pos hX M.horizon ω) h) →
            X' t ω = X t ω := fun t ht ↦
          (hst t (le_min ((ha ▸ ht).trans (min_eq_left hle ▸ hm))
            (le_min (ha ▸ ht) ((ha ▸ ht).trans hle)))).symm
        have hF := (firstNew_of_agree M hX hX' hagr h).1 (le_max_right _ _)
        rw [hb', hF, ← ha]
      · have hagr : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ max θ
            (firstNew M.cap (procRecords M.reads M.pause M.pause_pos hX' M.horizon ω) h) →
            X t ω = X' t ω := fun t ht ↦
          hst t (le_min ((hb' ▸ ht).trans (min_eq_right hle ▸ hm))
            (le_min ((hb' ▸ ht).trans hle) (hb' ▸ ht)))
        have hF := (firstNew_of_agree M hX' hX hagr h).1 (le_max_right _ _)
        rw [ha, hF, ← hb']
    refine ⟨hab, ?_⟩
    have hagr : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ a → X' t ω = X t ω := fun t ht ↦
      (hst t (le_min (ht.trans ((min_eq_left (le_of_eq hab)).symm ▸ hm))
        (le_min ht (hab ▸ ht)))).symm
    funext c
    refine Subtype.ext ?_
    change censorHistory b (procRecord M.reads M.pause M.pause_pos hX' M.horizon ω c) =
      censorHistory a (procRecord M.reads M.pause M.pause_pos hX M.horizon ω c)
    rw [← hab]
    exact censor_eq_of_agree M hX hX' hagr le_rfl c
  refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
  · obtain ⟨hab, hh⟩ := hmin ((min_le_left _ _).trans hle)
    exact ⟨hab.symm, hh⟩
  · by_contra hle
    obtain ⟨hab, -⟩ := hmin ((min_le_right _ _).trans (not_lt.mp hle))
    exact absurd (hab ▸ not_lt.mp hle) (not_le.mpr hlt)

include hX hXa hX' hX'a in
/-- **02.12, G01: two processes solving the mind's equation on their own records from one start
agree**: almost surely, on every path starting in the bridge's ball, at every time up to the
earlier of their own exits. -/
theorem candidates_agree {x₀ : Ω → MindState (Fin N) n T Λ}
    (hx₀ : StronglyMeasurable[M.filtration 0] x₀) (hsol : SolvesOwn hX hXa x₀)
    (hsol' : SolvesOwn hX' hX'a x₀) :
    ∀ᵐ ω ∂M.μ, ‖x₀ ω‖ ≤ M.radius → ∀ t : ℝ≥0, t ≤ M.horizon →
      (t : WithTop ℝ≥0) ≤ min (ownExit M hX ω) (ownExit M hX' ω) → X t ω = X' t ω := by
  set σ : Ω → WithTop ℝ≥0 := fun ω ↦
    min (min (ownExit M hX ω) (ownExit M hX' ω)) (M.horizon : WithTop ℝ≥0)
  have hσS : MeasurableSet[M.filtration.predictable] (stopSet σ) := by
    have he : stopSet σ = (stopSet (ownExit M hX) ∩ stopSet (ownExit M hX')) ∩
        stopSet (fun _ ↦ (M.horizon : WithTop ℝ≥0)) := by
      ext z
      change (z.1 : WithTop ℝ≥0) ≤ min (min _ _) _ ↔ _
      rw [le_min_iff, le_min_iff]
      rfl
    rw [he]
    exact ((measurableSet_stopSet_ownExit M hX hXa).inter
      (measurableSet_stopSet_ownExit M hX' hX'a)).inter
        (measurableSet_stopSet (isStoppingTime_const _ _))
  have hall : ∀ k, ∀ᵐ ω ∂M.μ, ‖x₀ ω‖ ≤ M.radius →
      CStagesAgree hX hXa hX' hX'a k ω (σ ω) := by
    intro k
    induction k with
    | zero =>
      refine Eventually.of_forall fun ω _ j hj ↦ ?_
      rw [Nat.le_zero.mp hj]
      exact ⟨fun _ ↦ ⟨rfl, rfl⟩, id⟩
    | succ k ih =>
      set ρ : Ω → WithTop ℝ≥0 := fun ω ↦ min (σ ω)
        (min ((candStage hX hXa (k + 1)).time ω) ((candStage hX' hX'a (k + 1)).time ω))
      have hρS : MeasurableSet[M.filtration.predictable] (stopSet ρ) := by
        have he : stopSet ρ = stopSet σ ∩ (stopSet (candStage hX hXa (k + 1)).time ∩
            stopSet (candStage hX' hX'a (k + 1)).time) := by
          ext z
          change (z.1 : WithTop ℝ≥0) ≤ min (σ z.2) (min _ _) ↔
            (z.1 : WithTop ℝ≥0) ≤ σ z.2 ∧ ((z.1 : WithTop ℝ≥0) ≤ _ ∧ (z.1 : WithTop ℝ≥0) ≤ _)
          exact ⟨fun h ↦ ⟨(le_min_iff.mp h).1, le_min_iff.mp (le_min_iff.mp h).2⟩,
            fun h ↦ le_min h.1 (le_min h.2.1 h.2.2)⟩
        rw [he]
        exact hσS.inter ((measurableSet_stopSet (candStage hX hXa (k + 1)).stop).inter
          (measurableSet_stopSet (candStage hX' hX'a (k + 1)).stop))
      have hagree := agree_of_args hX hXa hX' hX'a hx₀ hsol hsol' hρS
        (fun ω ↦ (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
        (fun ω ↦ (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
        (fun ω ↦ (min_le_left _ _).trans (min_le_right _ _)) (by
          filter_upwards [ih] with ω hω hωA
          exact Eventually.of_forall fun s hs0 hsρ x ↦
            args_agree_of_stages hX hXa hX' hX'a (hω hωA) hs0 (hsρ.trans (min_le_left _ _))
              (hsρ.trans ((min_le_right _ _).trans (min_le_left _ _)))
              (hsρ.trans ((min_le_right _ _).trans (min_le_right _ _))) x)
      filter_upwards [ih, hagree] with ω hω hag hωA
      exact stagesAgree_succ hX hXa hX' hX'a (hω hωA) (hag hωA)
  have hK : M.stages - 1 + 1 = M.stages := by simp [stages]
  have hfin := agree_of_args hX hXa hX' hX'a hx₀ hsol hsol' hσS
    (fun ω ↦ (min_le_left _ _).trans (min_le_left _ _))
    (fun ω ↦ (min_le_left _ _).trans (min_le_right _ _)) (fun ω ↦ min_le_right _ _) (by
      filter_upwards [hall (M.stages - 1)] with ω hω hωA
      refine Eventually.of_forall fun s hs0 hsσ x ↦
        args_agree_of_stages hX hXa hX' hX'a (hω hωA) hs0 hsσ ?_ ?_ x
      · rw [hK, candStage_top hX hXa ω]
        exact le_top
      · rw [hK, candStage_top hX' hX'a ω]
        exact le_top)
  filter_upwards [hfin] with ω hω hωA t htH ht
  exact hω hωA t (le_min ht (WithTop.coe_le_coe.mpr htH))

end
end MindFormal.A771GlobalWellPosed
