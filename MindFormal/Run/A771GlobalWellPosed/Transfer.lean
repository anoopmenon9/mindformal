import MindFormal.Run.A771GlobalWellPosed.Bridge
import MindFormal.Tools.A771GlobalWellPosed.Horizon
set_option linter.style.header false

/-!
02.12, G01: **moving a solution of the mind's equation between paths and bridges.** The equation a
process solves at a bridge reads the process only along its own path up to the bridge's horizon:
its records, its own coefficients, its exit and its clamped class. So a process that agrees with a
solution on the paths of a set, up to the horizon, solves there too, from any start agreeing on
those paths (`solvesOwn_on`); and solving on each set of a cover is solving (`solvesOwn_of_cover`).
A bridge at a longer horizon, a larger radius and a wider clamp reads, up to the smaller one's exit
and horizon, the same coefficients along the process, the same strict past and pulse, and the same
integrals (`itoVecCont_horizon`, `reflectPath_floor_horizon`); so a solution there is a solution
at the smaller bridge (`solvesOwn_of_withLevel`).
-/

namespace MindFormal.A771GlobalWellPosed
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)
open MindFormal.StateMindData MindFormal.ItoFiltration MindFormal.GroupsWorld

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T]
  [Fintype Λ] [Fintype J] {M : StateMindData Ω N n T Λ J}
  {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ} (hX : ∀ ω, Continuous fun t ↦ X t ω)
  (hXa : StronglyAdapted M.filtration X)

omit mΩ [Fintype T] [Fintype Λ] [Fintype J] in
/-- Paths agreeing up to `t` have exits beyond `t` alike. -/
theorem le_exitTime_congr {I : Type*} [Fintype I] {Z Z' : ℝ≥0 → Ω → I → ℝ} {R : ℝ≥0} {ω : Ω}
    (hZ : Continuous fun t ↦ Z t ω) (hZ' : Continuous fun t ↦ Z' t ω) {t : ℝ≥0}
    (h : ∀ s ≤ t, Z s ω = Z' s ω) (hle : (t : WithTop ℝ≥0) ≤ exitTime Z R ω) :
    (t : WithTop ℝ≥0) ≤ exitTime Z' R ω := by
  by_contra hlt
  have hne : exitTime Z' R ω ≠ ⊤ := ne_top_of_lt (not_le.mp hlt)
  obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp hne
  have hlt' : e < t := by
    have := not_le.mp hlt
    rw [← he] at this
    exact WithTop.coe_lt_coe.mp this
  obtain ⟨s, hs, hR⟩ := (exitTime_le_iff hZ' e).mp (le_of_eq he.symm)
  have hX : exitTime Z R ω ≤ s :=
    (exitTime_le_iff hZ s).mpr ⟨s, le_rfl, by rw [h s (hs.trans hlt'.le)]; exact hR⟩
  exact absurd (hle.trans hX) (not_le.mpr (WithTop.coe_lt_coe.mpr (hs.trans_lt hlt')))

variable {Y : ℝ≥0 → Ω → MindState (Fin N) n T Λ} (hY : ∀ ω, Continuous fun t ↦ Y t ω)
  (hYa : StronglyAdapted M.filtration Y)

/-- Paths agreeing up to the horizon have the same records. -/
theorem ownRecs_congr {ω : Ω} (h : ∀ t ≤ M.horizon, X t ω = Y t ω) :
    ownRecs M hX ω = ownRecs M hY ω := by
  have hp : processPath hX M.horizon ω = processPath hY M.horizon ω := by
    ext u
    change X (Real.toNNReal u) ω _ = Y (Real.toNNReal u) ω _
    rw [h _ (Real.toNNReal_le_iff_le_coe.mpr u.property.2)]
  simp only [ownRecs, procRecords, hp]

/-- Paths agreeing up to the horizon have own exits alike up to the horizon. -/
theorem le_ownExit_congr {ω : Ω} (h : ∀ t ≤ M.horizon, X t ω = Y t ω) {t : ℝ≥0}
    (htH : t ≤ M.horizon) (hle : (t : WithTop ℝ≥0) ≤ ownExit M hX ω) :
    (t : WithTop ℝ≥0) ≤ ownExit M hY ω := by
  refine le_min (le_exitTime_congr (hX ω) (hY ω) (fun s hs ↦ h s (hs.trans htH))
    (hle.trans (min_le_left _ _))) ?_
  have hraw : ∀ s, rawInput M hX s ω = rawInput M hY s ω := fun s ↦ by
    simp only [rawInput]
    rw [← ownRecs_val, ← ownRecs_val, ownRecs_congr hX hY h]
  have hc := (le_clampExit_iff_input M hX).mp (hle.trans (min_le_right _ _))
  refine (le_clampExit_iff_input M hY).mpr ?_
  filter_upwards [hc] with s hs hsI
  rw [← hraw s]
  exact hs hsI

include hXa hYa in
/-- **A process agreeing with a solution on the paths of a set solves there too**, from a start
agreeing on those paths. -/
theorem solvesOwn_on {x₀ y₀ : Ω → MindState (Fin N) n T Λ} {A : Set Ω}
    (hagree : ∀ ω ∈ A, ∀ t ≤ M.horizon, X t ω = Y t ω) (hx : ∀ ω ∈ A, x₀ ω = y₀ ω)
    (hsol : SolvesOwn hY hYa y₀) :
    ∀ᵐ ω ∂M.μ, ω ∈ A → X 0 ω = x₀ ω ∧ ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ownExit M hX ω →
      t ≤ M.horizon → X t ω = ((ownCoeff M hX hXa).truncate M.radius).solPath M.sources
        M.ranges.pathReflection x₀ (clampLp hX hXa) t ω := by
  have hc : ∀ ω ∈ A, ∀ s x,
      ((ownCoeff M hX hXa).truncate M.radius).drift (s, ω) x =
          ((ownCoeff M hY hYa).truncate M.radius).drift (s, ω) x ∧
        ((ownCoeff M hX hXa).truncate M.radius).amp (s, ω) x =
          ((ownCoeff M hY hYa).truncate M.radius).amp (s, ω) x := by
    intro ω hω s x
    have hp := pieceArgs_congr (M := M) (θ := fun _ ↦ (0 : WithTop ℝ≥0))
      (θ' := fun _ ↦ (0 : WithTop ℝ≥0)) rfl (ownRecs_congr hX hY (hagree ω hω)) s
      (clampBox M.radius x)
    exact ⟨congrArg M.driftMap hp, congrArg M.amp hp⟩
  have hcl : ∀ᵐ ω ∂M.μ, ω ∈ A → ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 M.horizon)),
      (clampLp hX hXa) (s, ω) = (clampLp hY hYa) (s, ω) := by
    have h1 := ae_section_eq_of_ae_eq (μ := M.μ) (T := M.horizon) (Lp.stronglyMeasurable _)
      (StronglyAdapted.isStronglyPredictable_of_leftContinuous (adapted_clampCandidate M.radius hXa)
        (fun ω _ ↦ (continuous_clampCandidate M.radius hX ω).continuousWithinAt))
      (memLp_clampCandidate (μ := M.μ) (T := M.horizon) M.radius hX hXa).coeFn_toLp
    have h2 := ae_section_eq_of_ae_eq (μ := M.μ) (T := M.horizon) (Lp.stronglyMeasurable _)
      (StronglyAdapted.isStronglyPredictable_of_leftContinuous (adapted_clampCandidate M.radius hYa)
        (fun ω _ ↦ (continuous_clampCandidate M.radius hY ω).continuousWithinAt))
      (memLp_clampCandidate (μ := M.μ) (T := M.horizon) M.radius hY hYa).coeFn_toLp
    filter_upwards [h1, h2] with ω h1 h2 hωA
    filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioc] with s hs1 hs2 hsI
    rw [clampLp, clampLp, hs1, hs2]
    change clampBox M.radius (X s ω) = clampBox M.radius (Y s ω)
    rw [hagree ω hωA s hsI.2]
  have hcong := solPath_congr_on₂ (A := A) M.brownian _ _ M.ranges.pathReflection hc hx hcl
  filter_upwards [hsol.1, hsol.2, hcong] with ω h0 heq hcg hωA
  refine ⟨by rw [hagree ω hωA 0 zero_le, h0, hx ω hωA], fun t ht htH ↦ ?_⟩
  rw [hagree ω hωA t htH, heq t (le_ownExit_congr hX hY (hagree ω hωA) htH ht) htH,
    hcg hωA t]

include hXa in
/-- **Solving on each set of a cover is solving.** -/
theorem solvesOwn_of_cover {x₀ : Ω → MindState (Fin N) n T Λ} {A : ℕ → Set Ω}
    (hcov : ∀ᵐ ω ∂M.μ, ∃ m, ω ∈ A m)
    (h : ∀ m, ∀ᵐ ω ∂M.μ, ω ∈ A m → X 0 ω = x₀ ω ∧ ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ ownExit M hX ω → t ≤ M.horizon →
        X t ω = ((ownCoeff M hX hXa).truncate M.radius).solPath M.sources
          M.ranges.pathReflection x₀ (clampLp hX hXa) t ω) :
    SolvesOwn hX hXa x₀ := by
  have hall := ae_all_iff.mpr h
  refine ⟨?_, ?_⟩
  · filter_upwards [hcov, hall] with ω ⟨m, hm⟩ hω using (hω m hm).1
  · filter_upwards [hcov, hall] with ω ⟨m, hm⟩ hω using (hω m hm).2

variable (M) in
/-- 02.12: the same bridge data at another start, horizon, radius and clamp. -/
def withLevel (s : Ω → PhysicalState N n T Λ) (hs : Measurable[M.filtration 0] fun ω ↦ (s ω).val)
    (hs2 : MemLp (fun ω ↦ (s ω).val) 2 M.μ) (H R U : ℝ≥0) (hR : 0 < R) :
    StateMindData Ω N n T Λ J :=
  { M with
    start := s
    start_measurable := hs
    start_sq := hs2
    horizon := H
    radius := R
    radius_pos := hR
    inputBound := U }

omit mΩ [Fintype T] [Fintype Λ] [Fintype J] in
/-- A larger radius is reached no earlier. -/
theorem le_exitTime_mono {I : Type*} [Fintype I] {Z : ℝ≥0 → Ω → I → ℝ} {R R' : ℝ≥0} {ω : Ω}
    (hZ : Continuous fun t ↦ Z t ω) (hRR : R ≤ R') {t : ℝ≥0}
    (hle : (t : WithTop ℝ≥0) ≤ exitTime Z R ω) : (t : WithTop ℝ≥0) ≤ exitTime Z R' ω := by
  by_contra hlt
  have hne : exitTime Z R' ω ≠ ⊤ := ne_top_of_lt (not_le.mp hlt)
  obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp hne
  have hlt' : e < t := by
    have := not_le.mp hlt
    rw [← he] at this
    exact WithTop.coe_lt_coe.mp this
  obtain ⟨s, hs, hR⟩ := (exitTime_le_iff hZ e).mp (le_of_eq he.symm)
  have hX : exitTime Z R ω ≤ s :=
    (exitTime_le_iff hZ s).mpr ⟨s, le_rfl, (NNReal.coe_le_coe.mpr hRR).trans hR⟩
  exact absurd (hle.trans hX) (not_le.mpr (WithTop.coe_lt_coe.mpr (hs.trans_lt hlt')))

/-- **Up to the clamp's exit, the raw input stays within the clamp at almost every time.** -/
theorem ae_rawInput_le_of_le_clampExit (ω : Ω) : ∀ᵐ s : ℝ≥0 ∂timeMeasure,
    (s : WithTop ℝ≥0) ≤ clampExit M hX ω → ‖rawInput M hX s ω‖ ≤ M.inputBound := by
  have hz : ∀ᵐ s : ℝ≥0 ∂timeMeasure, s ≠ 0 := by
    refine ae_iff.mpr ?_
    simpa using MathFin.ItoIntegralL2.timeMeasure_singleton 0
  rcases eq_or_ne (clampExit M hX ω) ⊤ with htop | hne
  · have h : ∀ n : ℕ, ∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 (n : ℝ≥0) →
        ‖rawInput M hX s ω‖ ≤ M.inputBound :=
      fun n ↦ (le_clampExit_iff_input M hX).mp (by rw [htop]; exact le_top)
    filter_upwards [hz, ae_all_iff.mpr h] with s hs0 hs _
    obtain ⟨n, hn⟩ := exists_nat_ge s
    exact hs n ⟨pos_iff_ne_zero.mpr hs0, hn⟩
  · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hne
    filter_upwards [hz, (le_clampExit_iff_input M hX).mp (le_of_eq ha)] with s hs0 hs hsσ
    rw [← ha] at hsσ
    exact hs ⟨pos_iff_ne_zero.mpr hs0, WithTop.coe_le_coe.mp hsσ⟩

include hXa in
/-- **A solution at a longer horizon, a larger radius and a wider clamp is a solution at the
smaller bridge**, at the activity floor. -/
theorem solvesOwn_of_withLevel (hM : M.ranges = floorRanges) {s : Ω → PhysicalState N n T Λ}
    {hs : Measurable[M.filtration 0] fun ω ↦ (s ω).val} {hs2 : MemLp (fun ω ↦ (s ω).val) 2 M.μ}
    {H R U : ℝ≥0} {hR : 0 < R} (hH : M.horizon ≤ H) (hRR : M.radius ≤ R) (hU : M.inputBound ≤ U)
    {x₀ : Ω → MindState (Fin N) n T Λ}
    (hsol : SolvesOwn (M := withLevel M s hs hs2 H R U hR) hX hXa x₀) :
    SolvesOwn (M := M) hX hXa x₀ := by
  classical
  set M' := withLevel M s hs hs2 H R U hR
  refine ⟨hsol.1, ?_⟩
  set c := (ownCoeff M hX hXa).truncate M.radius
  set c' := (ownCoeff M' hX hXa).truncate R
  set Y := clampLp (M := M) hX hXa
  set Y' := clampLp (M := M') hX hXa
  -- the records on the two horizons read alike up to the smaller
  have hrec : ∀ ω (r : ℝ≥0), r ≤ M.horizon →
      actionPast r (procRecord M.reads M.pause M.pause_pos hX H ω false) =
        actionPast r (procRecord M.reads M.pause M.pause_pos hX M.horizon ω false) ∧
      historyPulse (M.pause true) (procRecord M.reads M.pause M.pause_pos hX H ω true) r =
        historyPulse (M.pause true) (procRecord M.reads M.pause M.pause_pos hX M.horizon ω true)
          r := by
    intro ω r hr
    rw [procRecord_le M.reads M.pause M.pause_pos hX hH ω false,
      procRecord_le M.reads M.pause M.pause_pos hX hH ω true]
    have hr' : (r : WithTop ℝ≥0) ≤ M.horizon := WithTop.coe_le_coe.mpr hr
    exact ⟨(actionPast_censorHistory (pathRecord_chronological _ _ _ _ _ _) hr').symm,
      (historyPulse_censorHistory _ _ hr' (pathRecord_chronological _ _ _ _ _ _)).symm⟩
  -- the two coefficients read the same arguments along the process, inside the smaller box
  have hargs : ∀ ω, ∀ᵐ r ∂timeMeasure, r ∈ Ioc 0 M.horizon →
      (r : WithTop ℝ≥0) ≤ ownExit M hX ω → ∀ x : MindState (Fin N) n T Λ, ‖x‖ ≤ M.radius →
        M'.pieceArgs (fun _ ↦ 0) (ownRecs M' hX) (r, ω) x =
          M.pieceArgs (fun _ ↦ 0) (ownRecs M hX) (r, ω) x := by
    intro ω
    filter_upwards [ae_predVersion_eq (norm_pieceInput_le _ _ _ _)
        (measurable_pieceInput_time M'.causal _ _ (ownRecs M' hX)) ω,
      ae_predVersion_eq (norm_pieceInput_le _ _ _ _)
        (measurable_pieceInput_time M.causal _ _ (ownRecs M hX)) ω,
      ae_rawInput_le_of_le_clampExit (M := M) hX ω] with r hu' hu hraw hrI hrex x hx
    have hr0 : ((fun _ : Ω ↦ (0 : WithTop ℝ≥0)) ω) < (r : WithTop ℝ≥0) :=
      WithTop.coe_lt_coe.mpr hrI.1
    have hb := hraw (hrex.trans (min_le_right _ _))
    have hq : ∀ r' ≤ r, piecePulse (M'.pause true) (fun _ ↦ 0) (ownRecs M' hX) r' ω =
        piecePulse (M.pause true) (fun _ ↦ 0) (ownRecs M hX) r' ω := by
      intro r' hr'
      simp only [piecePulse]
      split_ifs
      · exact (hrec ω r' (hr'.trans hrI.2)).2
      · rfl
    simp only [pieceArgs]
    rw [hu', hu, predVersion_congr hq le_rfl]
    simp only [pieceInput, ite_eq_left hr0]
    have hin : strictPastInput M.world r ((ownRecs M' hX ω) false).val ω = rawInput M hX r ω := by
      simp only [strictPastInput, rawInput, ownRecs_val]
      exact congrArg (fun h ↦ M.world r h ω) (hrec ω r hrI.2).1
    change (clampBox U (clampBox U (strictPastInput M.world r ((ownRecs M' hX ω) false).val ω)),
        _, clampBox R x) = (clampBox M.inputBound (clampBox M.inputBound
          (strictPastInput M.world r ((ownRecs M hX ω) false).val ω)), _, clampBox M.radius x)
    rw [hin]
    change (clampBox U (clampBox U (rawInput M hX r ω)), _, clampBox R x) =
      (clampBox M.inputBound (clampBox M.inputBound (rawInput M hX r ω)), _, clampBox M.radius x)
    have hbU : rawInput M hX r ω ∈ Metric.closedBall 0 (U : ℝ) :=
      mem_closedBall_zero_iff.mpr (hb.trans (NNReal.coe_le_coe.mpr hU))
    have hbM : rawInput M hX r ω ∈ Metric.closedBall 0 (M.inputBound : ℝ) :=
      mem_closedBall_zero_iff.mpr hb
    rw [clampBox_of_mem hbU, clampBox_of_mem hbU, clampBox_of_mem hbM, clampBox_of_mem hbM,
      clampBox_of_mem (mem_closedBall_zero_iff.mpr (hx.trans (NNReal.coe_le_coe.mpr hRR))),
      clampBox_of_mem (mem_closedBall_zero_iff.mpr hx)]
  -- so the two coefficients agree along the clamped classes, inside the smaller box
  have hY' := ae_section_eq_of_ae_eq (μ := M.μ) (T := H) (Lp.stronglyMeasurable Y')
    (StronglyAdapted.isStronglyPredictable_of_leftContinuous (adapted_clampCandidate R hXa)
      (fun ω _ ↦ (continuous_clampCandidate R hX ω).continuousWithinAt))
    (memLp_clampCandidate (μ := M.μ) (T := H) R hX hXa).coeFn_toLp
  have hY := ae_section_eq_of_ae_eq (μ := M.μ) (T := M.horizon) (Lp.stronglyMeasurable Y)
    (StronglyAdapted.isStronglyPredictable_of_leftContinuous (adapted_clampCandidate M.radius hXa)
      (fun ω _ ↦ (continuous_clampCandidate M.radius hX ω).continuousWithinAt))
    (memLp_clampCandidate (μ := M.μ) (T := M.horizon) M.radius hX hXa).coeFn_toLp
  have hKF : ∀ᵐ ω ∂M.μ, ∀ᵐ r ∂timeMeasure, r ∈ Ioc 0 M.horizon →
      (r : WithTop ℝ≥0) ≤ ownExit M hX ω →
        c'.drift (r, ω) (Y' (r, ω)) = c.drift (r, ω) (Y (r, ω)) ∧
          c'.amp (r, ω) (Y' (r, ω)) = c.amp (r, ω) (Y (r, ω)) := by
    filter_upwards [hY', hY] with ω h1 h2
    have h1' := (ae_restrict_iff' measurableSet_Ioc).mp h1
    have h2' := (ae_restrict_iff' measurableSet_Ioc).mp h2
    filter_upwards [h1', h2', hargs ω] with r hr1 hr2 ha hrI hrex
    have hxr : ‖X r ω‖ ≤ M.radius := norm_le_of_le_exitTime (hX ω) hrI.1
      (hrex.trans (min_le_left _ _))
    have hcl : clampBox R (X r ω) = X r ω :=
      clampBox_of_mem (mem_closedBall_zero_iff.mpr (hxr.trans (NNReal.coe_le_coe.mpr hRR)))
    have hclM : clampBox M.radius (X r ω) = X r ω :=
      clampBox_of_mem (mem_closedBall_zero_iff.mpr hxr)
    have e1 : Y' (r, ω) = X r ω := by
      rw [hr1 ⟨hrI.1, hrI.2.trans hH⟩]
      exact hcl
    have e2 : Y (r, ω) = X r ω := by
      rw [hr2 hrI]
      exact hclM
    have hp := ha hrI hrex (X r ω) hxr
    refine ⟨?_, ?_⟩
    · change M.driftMap (M'.pieceArgs _ _ (r, ω) (clampBox R (Y' (r, ω)))) =
        M.driftMap (M.pieceArgs _ _ (r, ω) (clampBox M.radius (Y (r, ω))))
      rw [e1, e2, hcl, hclM, hp]
    · change M.amp (M'.pieceArgs _ _ (r, ω) (clampBox R (Y' (r, ω)))) =
        M.amp (M.pieceArgs _ _ (r, ω) (clampBox M.radius (Y (r, ω))))
      rw [e1, e2, hcl, hclM, hp]
  -- the integrals' representatives
  have hrepc : ∀ i k, ∀ᵐ ω ∂M.μ, ∀ᵐ r ∂(timeMeasure.restrict (Ioc 0 M.horizon)),
      c.ampLp Y i k (r, ω) = c.amp (r, ω) (Y (r, ω)) i k := fun i k ↦
    ae_section_eq_of_ae_eq (Lp.stronglyMeasurable _)
      (c.stronglyMeasurable_amp (Lp.stronglyMeasurable Y).measurable i k) (c.coeFn_ampLp Y i k)
  have hrepc' : ∀ i k, ∀ᵐ ω ∂M.μ, ∀ᵐ r ∂(timeMeasure.restrict (Ioc 0 M.horizon)),
      horizonRestrict hH (c'.ampLp Y' i k) (r, ω) = c'.amp (r, ω) (Y' (r, ω)) i k := by
    intro i k
    have h1 := ae_section_eq_of_ae_eq (μ := M.μ) (T := M.horizon) (Lp.stronglyMeasurable _)
      (Lp.stronglyMeasurable _) (horizonRestrict_ae hH (c'.ampLp Y' i k))
    have h2 := ae_section_eq_of_ae_eq (μ := M.μ) (T := H) (Lp.stronglyMeasurable _)
      (c'.stronglyMeasurable_amp (Lp.stronglyMeasurable Y').measurable i k)
      (c'.coeFn_ampLp Y' i k)
    filter_upwards [h1, h2] with ω h1 h2
    have h2' := (ae_restrict_iff' measurableSet_Ioc).mp h2
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp h1, h2'] with r hr1 hr2 hrI
    exact (hr1 hrI).trans (hr2 ⟨hrI.1, hrI.2.trans hH⟩)
  have hhor : ∀ i, ∀ᵐ ω ∂M.μ, ∀ t ≤ M.horizon,
      itoVecCont M.sources M.horizon (fun k ↦ horizonRestrict hH (c'.ampLp Y' i k)) t ω =
        itoVecCont M.sources H (c'.ampLp Y' i) t ω := fun i ↦
    itoVecCont_horizon M.brownian hH (c'.ampLp Y' i)
  have hloc : ∀ i, ∀ᵐ ω ∂M.μ, ∀ t ≤ M.horizon, (∀ᵐ r ∂timeMeasure, r ∈ Ioc 0 t →
      ∀ k, horizonRestrict hH (c'.ampLp Y' i k) (r, ω) = c.ampLp Y i k (r, ω)) →
        ∀ s ≤ t, itoVecCont M.sources M.horizon
          (fun k ↦ horizonRestrict hH (c'.ampLp Y' i k)) s ω =
            itoVecCont M.sources M.horizon (c.ampLp Y i) s ω := fun i ↦
    itoVecCont_eq_of_ae_eq M.brownian _ _
  filter_upwards [hsol.2, hKF, ae_all_iff.mpr hhor, ae_all_iff.mpr hloc,
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ hrepc i k,
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ hrepc' i k,
    c'.continuous_freePath (μ := M.μ) (T := H) M.brownian x₀ Y',
    c.continuous_freePath (μ := M.μ) (T := M.horizon) M.brownian x₀ Y]
    with ω heq hkf hho hlo hrc hrc' hf' hf t ht htH
  have hkf' := (ae_restrict_iff' measurableSet_Ioc).mpr hkf
  -- the time is within the larger bridge's exit and horizon
  have ht' : (t : WithTop ℝ≥0) ≤ ownExit M' hX ω := by
    refine le_min (le_exitTime_mono (hX ω) hRR (ht.trans (min_le_left _ _))) ?_
    have hc := (le_clampExit_iff_input M hX).mp (ht.trans (min_le_right _ _))
    refine (le_clampExit_iff_input M' hX).mpr ?_
    filter_upwards [hc] with r hr hrI
    have he : rawInput M' hX r ω = rawInput M hX r ω := by
      simp only [rawInput, strictPastInput]
      exact congrArg (fun h ↦ M.world r h ω) (hrec ω r (hrI.2.trans htH)).1
    rw [he]
    exact (hr hrI).trans (NNReal.coe_le_coe.mpr hU)
  rw [heq t ht' (htH.trans hH)]
  -- the free paths agree up to `t`
  have hfree : ∀ r ≤ t, c'.freePath M.sources x₀ Y' r ω = c.freePath M.sources x₀ Y r ω := by
    intro r hr
    have hdrift : driftPath (fun z ↦ c'.drift z (Y' z)) H r ω =
        driftPath (fun z ↦ c.drift z (Y z)) M.horizon r ω := by
      unfold driftPath
      rw [min_eq_left ((hr.trans htH).trans hH), min_eq_left (hr.trans htH)]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [hkf] with u hu huI
      exact (hu ⟨huI.1, huI.2.trans (hr.trans htH)⟩
        ((WithTop.coe_le_coe.mpr (huI.2.trans hr)).trans ht)).1
    have hito : ∀ i, itoVecCont M.sources H (c'.ampLp Y' i) r ω =
        itoVecCont M.sources M.horizon (c.ampLp Y i) r ω := by
      intro i
      rw [← hho i r (hr.trans htH)]
      refine hlo i t htH ?_ r hr
      have hrc1 := ae_all_iff.mpr fun k ↦ (ae_restrict_iff' measurableSet_Ioc).mp (hrc i k)
      have hrc2 := ae_all_iff.mpr fun k ↦ (ae_restrict_iff' measurableSet_Ioc).mp (hrc' i k)
      filter_upwards [hkf, hrc1, hrc2] with u hu h1 h2 huI k
      have huH : u ∈ Ioc 0 M.horizon := ⟨huI.1, huI.2.trans htH⟩
      rw [h2 k huH, h1 k huH, (hu huH ((WithTop.coe_le_coe.mpr huI.2).trans ht)).2]
    change x₀ ω + driftPath (fun z ↦ c'.drift z (Y' z)) H r ω +
        (fun i ↦ itoVecCont M.sources H (c'.ampLp Y' i) r ω) =
      x₀ ω + driftPath (fun z ↦ c.drift z (Y z)) M.horizon r ω +
        fun i ↦ itoVecCont M.sources M.horizon (c.ampLp Y i) r ω
    rw [hdrift]
    congr 1
    funext i
    exact hito i
  have hR' : M'.ranges = floorRanges := hM
  change reflectPath M'.ranges.pathReflection H (fun r ↦ c'.freePath M.sources x₀ Y' r ω) t =
    reflectPath M.ranges.pathReflection M.horizon (fun r ↦ c.freePath M.sources x₀ Y r ω) t
  rw [hR', hM, floorRanges_pathReflection]
  exact (reflectPath_floor_horizon mindFloor hH hf' htH).trans
    (reflectPath_eq_of_eqOn _ _ hf' hf hfree)

end
end MindFormal.A771GlobalWellPosed
