/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1553NativeStopping.ReplayClock
import MindFormal.Run.A1626RecallRestart.Cut

set_option linter.style.header false

namespace MindFormal.A1626RecallRestart.Fixed
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
  A699Shared A914PrimitiveLaw A1067NativeFlowKernel A1553NativeStopping ContinuousMap
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal Topology

variable {N n p q m : ℕ}

/-- A prescribed nonnegative vector of sensed receipts. Its support is checked on the run. -/
abbrev Receipt (N : ℕ) := {u : Fin N → ℝ // 0 ≤ u}

def constantFamily (u : Receipt N) : InputFamily N where
  u _ _ := u.val
  meas _ := measurable_const
  bound := ‖u.val‖₊
  le_bound _ _ := le_rfl
  nonneg _ _ := u.property
  lip := 0
  lipschitz _ _ _ := by simp

private def phaseParameter (H : ℝ≥0) (l : Option (Fin N)) (x : St N n p q) :
    Par N n p q 1 :=
  mkPar x 0 (fun _ ↦ if l.isSome then 0 else H)

private theorem measurable_phaseParameter (H : ℝ≥0) (l : Option (Fin N))
    {X : Type*} [MeasurableSpace X] {x : X → St N n p q}
    (hx : Measurable x) :
    Measurable (fun ξ ↦ phaseParameter H l (x ξ)) :=
  continuous_mkPar.measurable.comp (hx.prodMk (measurable_const.prodMk measurable_const))

private theorem phase_parameter_match (H : ℝ≥0) (inp : Fin N) (u : Receipt N)
    (l : Option (Fin N)) (x : St N n p q) {t : ℝ≥0}
    (ht : t ∈ Ioc 0 H) {Ω : Type*} (ω : Ω) :
    flowPar (constantFamily u) H (H + 1) (fun _ : Fin 1 ↦ l.getD inp)
        (phaseParameter H l x) (t, ω) = (u.val, phaseMode l) := by
  refine Prod.ext ?_ ?_
  · rfl
  · change schedMode H (H + 1) (fun _ : Fin 1 ↦ l.getD inp)
      (parT (phaseParameter H l x)) t = phaseMode l
    have hle : t ≤ H + 1 := ht.2.trans (le_self_add)
    funext i
    cases l with
    | none =>
      simp [phaseParameter, schedMode, pulse, pulseStart, not_lt.mpr ht.2, phaseMode]
    | some j =>
      have hpos := ht.1
      simp [phaseParameter, schedMode, pulse, pulseStart, hpos, hle, phaseMode]

/-- One Borel Wiener representation for each idle or hot localized physical equation. -/
structure FixedPhase (I : EquationInstance N n (Fin p) (Fin q) (Fin m))
    (hI : HSInstanceAdmission I) (u : Receipt N) (H R : ℝ≥0) where
  code : Fin N → WienerBank m → C(Par N n p q 1, PhasePath H N n p q)
  measurable_code : ∀ i, Measurable (code i)
  solves : ∀ i a, (fun ω : Canon (driverLaw m) ↦ code i (toPrim (driverLaw m) ω).2 a) =ᵐ[
      (driverLaw m).completion]
    pathOn H (flowSol I hI (constantFamily u) H (H + 1) ‖u.val‖₊ R
      (driver_brownian m) (canon_null _) (fun _ : Fin 1 ↦ i) a)
      (flowSol_spec I hI (constantFamily u) H (H + 1) ‖u.val‖₊ R
        (driver_brownian m) (canon_null _) (fun _ : Fin 1 ↦ i) a).1

variable {I : EquationInstance N n (Fin p) (Fin q) (Fin m)}
  {hI : HSInstanceAdmission I} {u : Receipt N} {H R : ℝ≥0}

theorem exists_fixedPhase : Nonempty (FixedPhase I hI u H R) := by
  choose G hm hs using fun i : Fin N ↦
    exists_driverFlow I hI (constantFamily u) H (H + 1) ‖u.val‖₊ R (fun _ : Fin 1 ↦ i)
  exact ⟨⟨G, hm, hs⟩⟩

def FixedPhase.replay (anchor : Fin N) (C : FixedPhase I hI u H R) (l : Option (Fin N))
    (x : St N n p q) (w : WienerBank m) : PhasePath H N n p q :=
  C.code (l.getD anchor) w (phaseParameter H l x)

theorem FixedPhase.measurable_replay (anchor : Fin N) (C : FixedPhase I hI u H R)
    {X : Type*} [MeasurableSpace X] {l : X → Option (Fin N)} {x : X → St N n p q}
    {w : X → WienerBank m} (hl : Measurable l) (hx : Measurable x)
    (hw : Measurable w) :
    Measurable (fun ξ ↦ C.replay anchor (l ξ) (x ξ) (w ξ)) := by
  intro S hS
  have h (i : Option (Fin N)) : Measurable (fun ξ ↦ C.replay anchor i (x ξ) (w ξ)) :=
    continuous_eval.measurable.comp
      (((C.measurable_code (i.getD anchor)).comp hw).prodMk
        (measurable_phaseParameter H i hx))
  have he : (fun ξ ↦ C.replay anchor (l ξ) (x ξ) (w ξ)) ⁻¹' S =
      ⋃ i : Option (Fin N), (l ⁻¹' {i}) ∩ (fun ξ ↦ C.replay anchor i (x ξ) (w ξ)) ⁻¹' S := by
    ext ξ
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun hp ↦ ⟨l ξ, rfl, hp⟩, fun ⟨i, hi, hp⟩ ↦ hi.symm ▸ hp⟩
  rw [he]
  exact MeasurableSet.iUnion fun i ↦ (hl (measurableSet_singleton i)).inter (h i hS)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ F B}
  {τ κ : Ω → ℝ≥0}
  (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0)))

/-- The translated experiment keeps the actual receipt and original Brownian bank at a native
phase boundary. -/
private def phaseCut (E : NExp hB N n p q) (H : ℝ≥0) (hH : ∀ ω, τ ω ≤ H) :
    NExp (cut_brownian_ground hB hτ) N n p q where
  observed := cutObserved E.observed hτ
  admitted := E.admitted
  equations := cutEquations hτ E.equations H hH
  normal := cutNormal hτ E.normal
  receipts := by
    let r := cutObserved E.observed hτ
    refine ⟨fun t _ ω ↦ r.input t ω, fun h ↦ ?_, fun _ _ ↦ rfl⟩
    have hp := (r.input_progressive h).measurable
    let : MeasurableSpace Ω := cutFiltration hτ h
    exact hp.comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

variable [F.IsRightContinuous]

set_option maxHeartbeats 1200000 in
-- The comparison unfolds the native window, cut filtration and random-parameter solution.
/-- The Borel phase code reads the actual retained state, constant receipt and shifted original
source bank. The agreement is simultaneous throughout the closed phase, before localization exit. -/
theorem FixedPhase.agrees (anchor : Fin N) (C : FixedPhase I hI u H R)
    (E : NExp hB N n p q) (hmem : E.observed.member () = I)
    (floor : A674GeneralNoise.FloorOnly E)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    (hτH : ∀ ω, τ ω ≤ H)
    (hin : ∀ t ω, E.observed.input t ω () = u.val)
    (mode : Ω → Option (Fin N)) (hm : Measurable[hτ.measurableSpace] mode)
    (hκ : IsStoppingTime F (fun ω ↦ (κ ω : WithTop ℝ≥0)))
    (hmode : ∀ᵐ ω ∂μ, ∀ᵐ s : ℝ≥0 ∂(timeMeasure.restrict (Ioc 0 H)),
      s ≤ κ ω - τ ω →
        E.observed.rawMode (τ ω + s) ω () = phaseMode (mode ω)) :
    ∀ᵐ ω ∂μ, (∀ s ≤ κ ω - τ ω, ‖E.observed.path () (τ ω + s) ω‖ < R) →
      ∀ t ≤ H, t ≤ κ ω - τ ω →
        C.replay anchor (mode ω) (E.observed.path () (τ ω) ω)
          (phaseDrivers (τ ω) (originalDrivers μ B ω)) (phaseTime H t) =
            E.observed.path () (τ ω + t) ω := by
  let B' := cutBrownian B τ
  let hB' := cut_brownian_ground hB hτ
  let Ec := phaseCut hτ E H hτH
  have hm' : Measurable[cutFiltration hτ 0] mode := by rwa [cutFiltration_zero]
  let input := constantFamily u
  have heq : ∀ t ω, Ec.observed.input t ω () = u.val :=
    fun t ω ↦ hin (τ ω + t) ω
  have hyp (t : ℝ≥0) (ω : Ω) :
      0 ≤ Ec.observed.input t ω () ∧ ‖Ec.observed.input t ω ()‖ ≤ ‖u.val‖₊ := by
    rw [heq]
    exact ⟨u.property, le_rfl⟩
  have each (l : Option (Fin N)) : ∀ᵐ ω ∂μ, mode ω = l →
      (∀ s ≤ κ ω - τ ω, ‖E.observed.path () (τ ω + s) ω‖ < R) →
      ∀ t ≤ H, t ≤ κ ω - τ ω →
        C.replay anchor l (E.observed.path () (τ ω) ω)
          (phaseDrivers (τ ω) (originalDrivers μ B ω)) (phaseTime H t) =
            E.observed.path () (τ ω + t) ω := by
    let θ := fun ω ↦ phaseParameter H l (Ec.observed.path () 0 ω)
    let w : Fin 1 → Fin N := fun _ ↦ l.getD anchor
    have hθ : Measurable[cutFiltration hτ 0] θ := by
      have hx : Measurable[cutFiltration hτ 0] (Ec.observed.path () 0) :=
        (Ec.observed.adapted () 0).measurable
      exact @measurable_phaseParameter N n p q H l Ω (cutFiltration hτ 0) _
        hx
    let S := {ω | mode ω = l}
    have hS : MeasurableSet[cutFiltration hτ 0] S := hm' (measurableSet_singleton l)
    let δ := A914PrimitiveLaw.bandTime S (fun ω ↦ ((κ ω - τ ω : ℝ≥0) : WithTop ℝ≥0))
    have hδ := isStoppingTime_bandTime hS (elapsed_stopping hτ hκ)
    have hn := cut_null hτ hnull
    obtain ⟨W, hW⟩ := exists_initSolution I hI input H (H + 1) ‖u.val‖₊ R w hB' hn hθ
    have hmatch : ∀ᵐ ω ∂μ, ∀ᵐ s : ℝ≥0 ∂(timeMeasure.restrict (Ioc 0 H)),
        (s : WithTop ℝ≥0) ≤ δ ω →
        initParameter input H (H + 1) w θ (s, ω) =
          (Ec.observed.input s ω (), Ec.observed.rawMode s ω ()) := by
      filter_upwards [hmode] with ω hω
      filter_upwards [hω, ae_restrict_mem measurableSet_Ioc] with s hs ht hsd
      have hωS : ω ∈ S := by
        by_contra hc
        simp only [δ, A914PrimitiveLaw.bandTime, hc, ite_false] at hsd
        exact (not_lt_of_ge hsd) (by exact_mod_cast ht.1)
      have hs' : s ≤ κ ω - τ ω := by
        simpa only [δ, A914PrimitiveLaw.bandTime, hωS, ite_true, WithTop.coe_le_coe] using hsd
      have hmode' : Ec.observed.rawMode s ω () = phaseMode l := by
        change (cutObserved E.observed hτ).rawMode s ω () = _
        rw [cut_rawMode]
        rw [hs hs', show mode ω = l from hωS]
      rw [heq, hmode']
      exact phase_parameter_match H anchor u l _ ht ω
    have hcompare := native_phase_eq I hI H ‖u.val‖₊ R Ec hmem
      ⟨floor.activity, floor.upper, floor.links, floor.values⟩ hyp
      _ (measurable_initParameter input H (H + 1) w hθ) hδ hmatch hW hn
    have hreplay := initSolution_replayed hB' hn I hI input H (H + 1) ‖u.val‖₊ R w
      (C.solves (l.getD anchor)) hθ hW
    filter_upwards [hcompare, hreplay, originalDrivers_at_cut hτ (hB := hB)]
      with ω hc hr hb hl hradius t ht htk
    have htr : (t : WithTop ℝ≥0) ≤ exitTime (Ec.observed.path ()) R ω := by
      apply le_of_lt
      rw [lt_iff_not_ge, exitTime_le_iff (Ec.observed.continuous () ω)]
      rintro ⟨s, hs, hb⟩
      exact (not_lt_of_ge hb) (hradius s (hs.trans htk))
    have hωS : ω ∈ S := hl
    have htδ : (t : WithTop ℝ≥0) ≤ δ ω := by
      simpa only [δ, A914PrimitiveLaw.bandTime, hωS, ite_true, WithTop.coe_le_coe] using htk
    have h := hc (by simpa [Ec, phaseCut, cutObserved] using
      (hradius 0 zero_le).le) t ht htδ htr
    have hh := congrArg (fun f : PhasePath H N n p q ↦ f (phaseTime H t)) hr
    change W ((phaseTime H t : HorizonTime (H : ℝ)) : ℝ).toNNReal ω =
      C.code (l.getD anchor) (originalDrivers μ B' ω) (θ ω) (phaseTime H t) at hh
    rw [phaseTime_toNNReal ht, show originalDrivers μ B' ω = _ from hb] at hh
    rw [← h] at hh
    have hstart : Ec.observed.path () 0 ω = E.observed.path () (τ ω) ω := by
      change E.observed.path () (τ ω + 0) ω = _
      rw [add_zero]
    have hθω : θ ω = phaseParameter H l (E.observed.path () (τ ω) ω) :=
      congrArg (fun x ↦ phaseParameter H l x) hstart
    rw [hθω] at hh
    exact hh.symm
  filter_upwards [ae_all_iff.mpr each] with ω hω using hω (mode ω) rfl

end
end MindFormal.A1626RecallRestart.Fixed
