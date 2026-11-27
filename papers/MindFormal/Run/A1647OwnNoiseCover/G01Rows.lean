/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1647OwnNoiseCover.G01

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1647OwnNoiseCover.G01

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
  A771GlobalWellPosed StateMindData
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
  {G : EquationGround Ω J} {I : EquationInstance N n T Λ J}
  (S : EquationStart G N n T Λ) (A : InstanceAdmission I)
  (hG : CompletedEquationGround G) (U : ConstructedWorld I G)

local instance : IsProbabilityMeasure G.μ := G.probability

abbrev coeff (k : ℕ) := (ownCoeff (level S A hG U k)
  (continuousPath S A hG U) (adaptedPath S A hG U)).truncate (level S A hG U k).radius

abbrev stateClass (k : ℕ) :=
  clampLp (M := level S A hG U k) (continuousPath S A hG U) (adaptedPath S A hG U)

abbrev localDrift (k : ℕ) (z : ℝ≥0 × Ω) :=
  (coeff S A hG U k).drift z (stateClass S A hG U k z)

abbrev wholeRow (k : ℕ) (c : CoordinateIndex (Fin N) n T Λ) :
    OriginalRow G.filtration G.μ k J := by
  let a : J → Lp ℝ 2 (predMeasure G.filtration G.μ k) :=
    (coeff S A hG U k).ampLp (stateClass S A hG U k) c
  exact ⟨a, @Memℓp.all J _ 2 (fun _ ↦ inferInstance) _ a⟩

theorem pulse_binary (s : ℝ≥0) (ω : Ω) (i : Fin N) :
    pulse S A hG U s ω i ∈ ({0, 1} : Set ℝ) :=
  historyPulse_binary _ _ _ _

theorem input_nonnegative (s : ℝ≥0) (ω : Ω) : 0 ≤ input S A hG U s ω :=
  U.nonnegative ω _ (records S A hG U ⌈s⌉₊ ω false).property s s.coe_nonneg

/-- The finite coefficients in the G01 construction are read on their own
path, actual strict-past world input and actual pulse up to the level exit. -/
theorem coefficients_native (k : ℕ) :
    ∀ᵐ ω ∂G.μ, ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 (k : ℝ≥0)),
      s ≤ cutoff S A hG U k ω →
      localDrift S A hG U k (s, ω) =
        assembledDrift I.drift (input S A hG U s ω) (pulse S A hG U s ω)
          (path S A hG U s ω) ∧
      ∀ c j, wholeRow S A hG U k c j (s, ω) =
        I.amplitude (path S A hG U s ω, input S A hG U s ω, pulse S A hG U s ω) c j := by
  let M := level S A hG U k
  let hc := continuousPath S A hG U
  let ha := adaptedPath S A hG U
  let X := stateClass S A hG U k
  let Y := path S A hG U
  let e := ownRecs M hc
  have hX := A699Shared.original_row_sections
    (memLp_clampCandidate (μ := G.μ) (T := (k : ℝ≥0)) M.radius hc ha).coeFn_toLp
  have hrows := A699Shared.original_row_sections
    (ae_all_iff.mpr fun c : CoordinateIndex (Fin N) n T Λ ↦
      ae_all_iff.mpr fun j : J ↦ (coeff S A hG U k).coeFn_ampLp X c j)
  filter_upwards [hX, hrows, globalRun_physical S A hG U] with ω hX hrows hp
  have hh := ae_restrict_of_ae (s := Ioc 0 (k : ℝ≥0))
    (ae_rawInput_le_of_le_clampExit (M := M) hc ω)
  have hu := ae_restrict_of_ae (s := Ioc 0 (k : ℝ≥0))
    (ae_predVersion_eq (norm_pieceInput_le M.world M.inputBound (fun _ ↦ 0) e)
      (measurable_pieceInput_time M.causal M.inputBound (fun _ ↦ 0) e) ω)
  have hq := ae_restrict_of_ae (s := Ioc 0 (k : ℝ≥0))
    (ae_predVersion_eq (norm_piecePulse_le (M.pause true) (fun _ ↦ 0) e)
      (measurable_piecePulse_time (M.pause true) (fun _ ↦ 0) e) ω)
  filter_upwards [hX, hrows, hh, hu, hq, ae_restrict_mem measurableSet_Ioc]
    with s hX hr hh hu hq hs ht
  have he := (WithTop.coe_le_coe.mpr ht).trans (cutoff_exit S A hG U k ω)
  have hXR : ‖Y s ω‖ ≤ M.radius :=
    norm_le_of_le_exitTime (hc ω) hs.1 (he.trans (min_le_left _ _))
  have hcl : clampBox M.radius (Y s ω) = Y s ω :=
    clampBox_of_mem (mem_closedBall_zero_iff.mpr hXR)
  have hxc : X (s, ω) = Y s ω := hX.trans hcl
  have hbound := hh (he.trans (min_le_right _ _))
  have hcu : clampBox M.inputBound (A771GlobalWellPosed.rawInput M hc s ω) =
      A771GlobalWellPosed.rawInput M hc s ω :=
    clampBox_of_mem (mem_closedBall_zero_iff.mpr hbound)
  have h0 : (0 : WithTop ℝ≥0) < (s : WithTop ℝ≥0) := WithTop.coe_lt_coe.mpr hs.1
  have hprefix := native_prefix S A hG U hs.2 ω
  have hπ (i : Fin N) : pulse S A hG U s ω i ∈ ({0, 1} : Set ℝ) :=
    pulse_binary S A hG U s ω i
  have hqnorm : ‖pulse S A hG U s ω‖ ≤ 1 := norm_historyPulse_le _ _ _
  have hcq : clampBox 1 (pulse S A hG U s ω) = pulse S A hG U s ω :=
    clampBox_of_mem (mem_closedBall_zero_iff.mpr hqnorm)
  have hargs : M.pieceArgs (fun _ ↦ 0) e (s, ω) (clampBox M.radius (X (s, ω))) =
      (input S A hG U s ω, pulse S A hG U s ω, Y s ω) := by
    unfold pieceArgs
    rw [hu, hq]
    simp only [pieceInput, piecePulse, ite_eq_left h0]
    change (clampBox M.inputBound (clampBox M.inputBound
      (A771GlobalWellPosed.rawInput M hc s ω)), clampBox 1
      (historyPulse (I.pause true) (records S A hG U k ω true).val s),
      clampBox M.radius (clampBox M.radius (X (s, ω)))) = _
    rw [hcu, hcu, hprefix.2, hcq, hxc, hcl, hcl]
    exact congrArg (fun v ↦ (v, pulse S A hG U s ω, Y s ω)) hprefix.1
  have hin := input_nonnegative S A hG U s ω
  refine ⟨?_, fun c j ↦ (hr c j).trans ?_⟩
  · change M.driftMap (M.pieceArgs _ e (s, ω) (clampBox M.radius (X (s, ω)))) = _
    rw [hargs]
    exact extendMindData_drift_eq I.drift _ _ _ hin hπ (hp s).2
  · change M.amp (M.pieceArgs _ e (s, ω) (clampBox M.radius (X (s, ω)))) c j = _
    rw [hargs]
    exact congrFun (congrFun (extendedAmplitude_eq I (hp s) hin hπ) c) j

variable [G.filtration.IsRightContinuous]

abbrev stoppedSet (k : ℕ) : Set (ℝ≥0 × Ω) :=
  stopSet (fun ω ↦ (cutoff S A hG U k ω : WithTop ℝ≥0))

abbrev stoppedSet_pred (k : ℕ) : MeasurableSet[G.filtration.predictable] (stoppedSet S A hG U k) :=
  measurableSet_stopSet (cutoff_stopping S A hG U k)

def drift (k : ℕ) : ℝ≥0 × Ω → MindState (Fin N) n T Λ :=
  (stoppedSet S A hG U k).indicator (localDrift S A hG U k)

omit [G.filtration.IsRightContinuous] in
theorem localDrift_predictable (k : ℕ) :
    StronglyMeasurable[G.filtration.predictable] (localDrift S A hG U k) :=
  (coeff S A hG U k).stronglyMeasurable_drift (Lp.stronglyMeasurable _).measurable

theorem drift_predictable (k : ℕ) :
    StronglyMeasurable[G.filtration.predictable] (drift S A hG U k) :=
  (localDrift_predictable S A hG U k).indicator (stoppedSet_pred S A hG U k)

theorem drift_square (k : ℕ) : MemLp (drift S A hG U k) 2 (predMeasure G.filtration G.μ k) :=
  ((coeff S A hG U k).memLp_drift (stateClass S A hG U k)).indicator (stoppedSet_pred S A hG U k)

def row (k : ℕ) (c : CoordinateIndex (Fin N) n T Λ) : OriginalRow G.filtration G.μ k J :=
  restrictRow k (stoppedSet S A hG U k) (stoppedSet_pred S A hG U k) (wholeRow S A hG U k c)

theorem stopped_coefficients_native (k : ℕ) :
    ∀ᵐ ω ∂G.μ, ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 (k : ℝ≥0)),
      drift S A hG U k (s, ω) = (if s ≤ cutoff S A hG U k ω then
        assembledDrift I.drift (input S A hG U s ω) (pulse S A hG U s ω)
          (path S A hG U s ω) else 0) ∧
      ∀ c j, row S A hG U k c j (s, ω) =
        if s ≤ cutoff S A hG U k ω then
          I.amplitude (path S A hG U s ω, input S A hG U s ω, pulse S A hG U s ω) c j
        else 0 := by
  have hs := A699Shared.original_row_sections
    (ae_all_iff.mpr fun c : CoordinateIndex (Fin N) n T Λ ↦ ae_all_iff.mpr fun j : J ↦
      ((Lp.memLp (wholeRow S A hG U k c j)).indicator (stoppedSet_pred S A hG U k)).coeFn_toLp)
  filter_upwards [coefficients_native S A hG U k, hs] with ω he hs
  filter_upwards [he, hs] with s he hs
  have hm : (s, ω) ∈ stoppedSet S A hG U k ↔ s ≤ cutoff S A hG U k ω :=
    WithTop.coe_le_coe
  by_cases ht : s ≤ cutoff S A hG U k ω
  · refine ⟨?_, fun c j ↦ (hs c j).trans ?_⟩
    · rw [drift, indicator_of_mem (hm.mpr ht), ite_eq_left ht]
      exact (he ht).1
    · rw [indicator_of_mem (hm.mpr ht), ite_eq_left ht]
      exact (he ht).2 c j
  · exact ⟨by rw [drift, indicator_of_notMem (fun h ↦ ht (hm.mp h)), ite_eq_right ht],
      fun c j ↦ (hs c j).trans (by
        rw [indicator_of_notMem (fun h ↦ ht (hm.mp h)), ite_eq_right ht])⟩

end
end MindFormal.A1647OwnNoiseCover.G01
