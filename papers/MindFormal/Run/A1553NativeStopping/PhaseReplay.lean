/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1553NativeStopping.InitialReplay
import MindFormal.Run.A1553NativeStopping.NativePhase
import MindFormal.Run.A1553NativeStopping.CutExperiment
import MindFormal.Run.A1067NativeFlowKernel.NativeSched

set_option linter.style.header false

namespace MindFormal.A1553NativeStopping
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
  A699Shared A914PrimitiveLaw A1017BlankCoding A1067NativeFlowKernel ContinuousMap
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal Topology

variable {N n p q m : ℕ}

abbrev PhasePath (H : ℝ≥0) (N n p q : ℕ) := C(HorizonTime (H : ℝ), St N n p q)

/-- Elapsed time, with its closed calendar horizon. -/
def phaseTime (H t : ℝ≥0) : HorizonTime (H : ℝ) :=
  ⟨min (t : ℝ) H, le_min t.coe_nonneg H.coe_nonneg, min_le_right _ _⟩

theorem continuous_phaseTime (H : ℝ≥0) : Continuous (phaseTime H) :=
  (NNReal.continuous_coe.min continuous_const).subtype_mk _

@[simp] theorem phaseTime_toNNReal {H t : ℝ≥0} (ht : t ≤ H) :
    ((phaseTime H t : HorizonTime (H : ℝ)) : ℝ).toNNReal = t := by
  have h : (t : ℝ) ≤ H := ht
  simp [phaseTime, h]

/-- Idle, or attending to one label throughout the phase. -/
def phaseMode (l : Option (Fin N)) : Fin N → ℝ :=
  fun i ↦ if l = some i then 1 else 0

private def phaseParameter (H : ℝ≥0) (l : Option (Fin N)) (x : St N n p q) (z : ℝ) :
    Par N n p q 1 :=
  mkPar x z (fun _ ↦ if l.isSome then 0 else H)

private theorem measurable_phaseParameter (H : ℝ≥0) (l : Option (Fin N))
    {X : Type*} [MeasurableSpace X] {x : X → St N n p q} {z : X → ℝ}
    (hx : Measurable x) (hz : Measurable z) :
    Measurable (fun ξ ↦ phaseParameter H l (x ξ) (z ξ)) :=
  continuous_mkPar.measurable.comp (hx.prodMk (hz.prodMk measurable_const))

private theorem phase_parameter_match (H : ℝ≥0) (inp : Fin N) (sensed : Finset (Fin N))
    (l : Option (Fin N)) (x : St N n p q) (z : unitInterval) {t : ℝ≥0}
    (ht : t ∈ Ioc 0 H) {Ω : Type*} (ω : Ω) :
    flowPar (choiceFamily inp sensed) H (H + 1) (fun _ : Fin 1 ↦ l.getD inp)
        (phaseParameter H l x z) (t, ω) = (choiceInput inp sensed z, phaseMode l) := by
  refine Prod.ext ?_ ?_
  · change choiceInput inp sensed (clamp01 _) = choiceInput inp sensed _
    rw [phaseParameter, parZ_mkPar, clamp01_of_mem z.2]
  · change schedMode H (H + 1) (fun _ : Fin 1 ↦ l.getD inp)
      (parT (phaseParameter H l x z)) t = phaseMode l
    have hle : t ≤ H + 1 := ht.2.trans (le_self_add)
    funext i
    cases l with
    | none =>
      simp [phaseParameter, schedMode, pulse, pulseStart, not_lt.mpr ht.2, phaseMode]
    | some j =>
      have hpos := ht.1
      simp [phaseParameter, schedMode, pulse, pulseStart, hpos, hle, phaseMode]

/-- One Borel Wiener representation for each idle or hot localized physical equation. -/
structure PhaseCode (I : EquationInstance N n (Fin p) (Fin q) (Fin m))
    (hI : HSInstanceAdmission I) (inp : Fin N) (H R : ℝ≥0) where
  code : Fin N → WienerBank m → C(Par N n p q 1, PhasePath H N n p q)
  measurable_code : ∀ i, Measurable (code i)
  solves : ∀ i a, (fun ω : Canon (driverLaw m) ↦ code i (toPrim (driverLaw m) ω).2 a) =ᵐ[
      (driverLaw m).completion]
    pathOn H (flowSol I hI (choiceFamily inp I.sensed) H (H + 1) 1 R
      (driver_brownian m) (canon_null _) (fun _ : Fin 1 ↦ i) a)
      (flowSol_spec I hI (choiceFamily inp I.sensed) H (H + 1) 1 R
        (driver_brownian m) (canon_null _) (fun _ : Fin 1 ↦ i) a).1

variable {I : EquationInstance N n (Fin p) (Fin q) (Fin m)}
  {hI : HSInstanceAdmission I} {inp : Fin N} {H R : ℝ≥0}

theorem exists_phaseCode : Nonempty (PhaseCode I hI inp H R) := by
  choose G hm hs using fun i : Fin N ↦
    exists_driverFlow I hI (choiceFamily inp I.sensed) H (H + 1) 1 R (fun _ : Fin 1 ↦ i)
  exact ⟨⟨G, hm, hs⟩⟩

def PhaseCode.replay (C : PhaseCode I hI inp H R) (l : Option (Fin N))
    (x : St N n p q) (z : ℝ) (w : WienerBank m) : PhasePath H N n p q :=
  C.code (l.getD inp) w (phaseParameter H l x z)

theorem PhaseCode.measurable_replay (C : PhaseCode I hI inp H R)
    {X : Type*} [MeasurableSpace X] {l : X → Option (Fin N)} {x : X → St N n p q}
    {z : X → ℝ} {w : X → WienerBank m} (hl : Measurable l) (hx : Measurable x)
    (hz : Measurable z) (hw : Measurable w) :
    Measurable (fun ξ ↦ C.replay (l ξ) (x ξ) (z ξ) (w ξ)) := by
  intro S hS
  have h (i : Option (Fin N)) : Measurable (fun ξ ↦ C.replay i (x ξ) (z ξ) (w ξ)) :=
    continuous_eval.measurable.comp
      (((C.measurable_code (i.getD inp)).comp hw).prodMk
        (measurable_phaseParameter H i hx hz))
  have he : (fun ξ ↦ C.replay (l ξ) (x ξ) (z ξ) (w ξ)) ⁻¹' S =
      ⋃ i : Option (Fin N), (l ⁻¹' {i}) ∩ (fun ξ ↦ C.replay i (x ξ) (z ξ) (w ξ)) ⁻¹' S := by
    ext ξ
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun hp ↦ ⟨l ξ, rfl, hp⟩, fun ⟨i, hi, hp⟩ ↦ hi.symm ▸ hp⟩
  rw [he]
  exact MeasurableSet.iUnion fun i ↦ (hl (measurableSet_singleton i)).inter (h i hS)

/-- The continuous path bank at a cut consists of the increments of the original bank. -/
def phaseDrivers (t : ℝ≥0) (w : WienerBank m) : WienerBank m :=
  fun i ↦ SourceReplay.shifted t (w i)

theorem measurable_phaseDrivers {X : Type*} [MeasurableSpace X] {t : X → ℝ≥0}
    {w : X → WienerBank m} (ht : Measurable t) (hw : Measurable w) :
    Measurable (fun x ↦ phaseDrivers (t x) (w x)) := by
  exact Measurable.of_eval fun i ↦
    SourceReplay.measurable_shifted.comp (ht.prodMk ((measurable_pi_apply i).comp hw))

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ F B}
  {τ κ : Ω → ℝ≥0}
  (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0)))

theorem elapsed_stopping (hκ : IsStoppingTime F (fun ω ↦ (κ ω : WithTop ℝ≥0))) :
    IsStoppingTime (cutFiltration hτ) (fun ω ↦ ((κ ω - τ ω : ℝ≥0) : WithTop ℝ≥0)) := by
  intro t
  change MeasurableSet[(cut_add_stopping hτ t).measurableSpace]
    {ω | ((κ ω - τ ω : ℝ≥0) : WithTop ℝ≥0) ≤ t}
  convert hκ.measurableSet_stopping_time_le (cut_add_stopping hτ t) using 1
  ext ω
  change ((κ ω - τ ω : ℝ≥0) : WithTop ℝ≥0) ≤ t ↔
    (κ ω : WithTop ℝ≥0) ≤ ((τ ω + t : ℝ≥0) : WithTop ℝ≥0)
  simp only [WithTop.coe_le_coe, tsub_le_iff_right, add_comm]

include hτ hB in
theorem originalDrivers_at_cut :
    originalDrivers μ (cutBrownian B τ) =ᵐ[μ]
      fun ω ↦ phaseDrivers (τ ω) (originalDrivers μ B ω) := by
  filter_upwards [sourceVersion_ae hB, sourceVersion_ae (cut_brownian_ground hB hτ),
    cutBrownian_original hB τ] with ω h0 h1 h2
  funext j
  apply ContinuousMap.ext
  intro t
  change sourceVersion μ (cutBrownian B τ) j t ω =
    sourceVersion μ B j (τ ω + t) ω - sourceVersion μ B j (τ ω) ω
  rw [h1 j t, h0 j (τ ω + t), h0 j (τ ω)]
  exact h2 j t

variable [F.IsRightContinuous]

set_option maxHeartbeats 1200000 in
-- The comparison unfolds the native window, cut filtration and random-parameter solution.
/-- The Borel phase code reads the actual retained state, constant receipt and shifted original
source bank. The agreement is simultaneous throughout the closed phase, before localization exit. -/
theorem PhaseCode.agrees (C : PhaseCode I hI inp H R)
    (E : NExp hB N n p q) (hmem : E.observed.member () = I)
    (floor : A674GeneralNoise.FloorOnly E)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    (hτH : ∀ ω, τ ω ≤ H)
    (command : Ω → unitInterval) (hz : Measurable[F 0] command)
    (hin : ∀ t ω, E.observed.input t ω () = choiceInput inp I.sensed (command ω))
    (mode : Ω → Option (Fin N)) (hm : Measurable[hτ.measurableSpace] mode)
    (hκ : IsStoppingTime F (fun ω ↦ (κ ω : WithTop ℝ≥0)))
    (hmode : ∀ᵐ ω ∂μ, ∀ᵐ s : ℝ≥0 ∂(timeMeasure.restrict (Ioc 0 H)),
      s ≤ κ ω - τ ω →
        E.observed.rawMode (τ ω + s) ω () = phaseMode (mode ω)) :
    ∀ᵐ ω ∂μ, (∀ s ≤ κ ω - τ ω, ‖E.observed.path () (τ ω + s) ω‖ < R) →
      ∀ t ≤ H, t ≤ κ ω - τ ω →
        C.replay (mode ω) (E.observed.path () (τ ω) ω) (command ω)
          (phaseDrivers (τ ω) (originalDrivers μ B ω)) (phaseTime H t) =
            E.observed.path () (τ ω + t) ω := by
  let B' := cutBrownian B τ
  let hB' := cut_brownian_ground hB hτ
  have hin' : ∀ t ω, E.observed.input t ω () =
      choiceInput inp (E.observed.member ()).sensed (command ω) := by simpa [hmem] using hin
  let Ec := cutConstantExperiment hτ E H hτH inp command hz hin'
  have hm' : Measurable[cutFiltration hτ 0] mode := by rwa [cutFiltration_zero]
  have hz' : Measurable[cutFiltration hτ 0] command := by
    rw [cutFiltration_zero]
    have hle := (isStoppingTime_const F (0 : ℝ≥0)).measurableSpace_mono hτ
      (fun ω ↦ WithTop.coe_le_coe.mpr (show 0 ≤ τ ω from zero_le))
    rw [IsStoppingTime.measurableSpace_const] at hle
    exact hz.mono hle le_rfl
  let input := choiceFamily inp I.sensed
  have heq : ∀ t ω, Ec.observed.input t ω () = choiceInput inp I.sensed (command ω) :=
    fun t ω ↦ hin (τ ω + t) ω
  have hyp (t : ℝ≥0) (ω : Ω) :
      0 ≤ Ec.observed.input t ω () ∧ ‖Ec.observed.input t ω ()‖ ≤ ↑(1 : ℝ≥0) := by
    rw [heq]
    have h : input.u (command ω) t = choiceInput inp I.sensed (command ω) :=
      congrArg (choiceInput inp I.sensed) (clamp01_of_mem (command ω).2)
    rw [← h]
    exact ⟨input.nonneg _ _, input.le_bound _ _⟩
  have each (l : Option (Fin N)) : ∀ᵐ ω ∂μ, mode ω = l →
      (∀ s ≤ κ ω - τ ω, ‖E.observed.path () (τ ω + s) ω‖ < R) →
      ∀ t ≤ H, t ≤ κ ω - τ ω →
        C.replay l (E.observed.path () (τ ω) ω) (command ω)
          (phaseDrivers (τ ω) (originalDrivers μ B ω)) (phaseTime H t) =
            E.observed.path () (τ ω + t) ω := by
    let θ := fun ω ↦ phaseParameter H l (Ec.observed.path () 0 ω) (command ω)
    let w : Fin 1 → Fin N := fun _ ↦ l.getD inp
    have hθ : Measurable[cutFiltration hτ 0] θ := by
      have hx : Measurable[cutFiltration hτ 0] (Ec.observed.path () 0) :=
        (Ec.observed.adapted () 0).measurable
      exact @measurable_phaseParameter N n p q H l Ω (cutFiltration hτ 0) _ _
        hx (measurable_subtype_coe.comp hz')
    let S := {ω | mode ω = l}
    have hS : MeasurableSet[cutFiltration hτ 0] S := hm' (measurableSet_singleton l)
    let δ := A914PrimitiveLaw.bandTime S (fun ω ↦ ((κ ω - τ ω : ℝ≥0) : WithTop ℝ≥0))
    have hδ := isStoppingTime_bandTime hS (elapsed_stopping hτ hκ)
    have hn := cut_null hτ hnull
    obtain ⟨W, hW⟩ := exists_initSolution I hI input H (H + 1) 1 R w hB' hn hθ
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
      exact phase_parameter_match H inp I.sensed l _ _ ht ω
    have hcompare := native_phase_eq I hI H 1 R Ec hmem
      (cutConstantExperiment_floor hτ E H hτH inp command hz hin' floor) hyp
      _ (measurable_initParameter input H (H + 1) w hθ) hδ hmatch hW hn
    have hreplay := initSolution_replayed hB' hn I hI input H (H + 1) 1 R w
      (C.solves (l.getD inp)) hθ hW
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
    have h := hc (by simpa [Ec, cutConstantExperiment, cutObserved] using
      (hradius 0 zero_le).le) t ht htδ htr
    have hh := congrArg (fun f : PhasePath H N n p q ↦ f (phaseTime H t)) hr
    change W ((phaseTime H t : HorizonTime (H : ℝ)) : ℝ).toNNReal ω =
      C.code (l.getD inp) (originalDrivers μ B' ω) (θ ω) (phaseTime H t) at hh
    rw [phaseTime_toNNReal ht, show originalDrivers μ B' ω = _ from hb] at hh
    rw [← h] at hh
    have hstart : Ec.observed.path () 0 ω = E.observed.path () (τ ω) ω := by
      change E.observed.path () (τ ω + 0) ω = _
      rw [add_zero]
    have hθω : θ ω = phaseParameter H l (E.observed.path () (τ ω) ω) (command ω) :=
      congrArg (fun x ↦ phaseParameter H l x (command ω)) hstart
    rw [hθω] at hh
    exact hh.symm
  filter_upwards [ae_all_iff.mpr each] with ω hω using hω (mode ω) rfl

end
end MindFormal.A1553NativeStopping
