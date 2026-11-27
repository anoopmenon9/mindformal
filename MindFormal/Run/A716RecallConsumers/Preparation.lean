/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.Memory
import MindFormal.Run.CalibrationTransfer.Event
import MindFormal.Tools.A716RecallConsumers.ResidualReflection
import MindFormal.Tools.StoppedNeighbourhood

/-! Preparation errors from paid activity residuals and original stopped rows. -/
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open CountableContinuationRepair ItoFiltration
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def referenceWriter (a : A) (u : ℝ → Fin (N a) → ℝ)
    (r : ℝ → MindState (Fin (N a)) (n a) (V a) (Λ a)) (t : ℝ) :
    MemoryIndex (Fin (N a)) (Λ a) → ℝ :=
  assembledDrift (E.observed.member a).drift (u t) 0 (r t) ∘ memoryIndex

/-- The source's verified finite-box data. The reference solves II/D4;
only its explicitly defined activity residual is charged. No actual error,
successful excursion, probability or no-exit conclusion is a field. -/
structure PreparationData (a : A) (H : ℝ≥0) where
  reference : ℝ → MindState (Fin (N a)) (n a) (V a) (Λ a)
  input : ℝ → Fin (N a) → ℝ
  actual_input : ∀ t ≤ H, ∀ ω, E.observed.input t ω a = input t
  attention : ∀ z, (E.observed.member a).reads.attention z = 0
  output : ∀ z, (E.observed.member a).reads.output z = 0
  attentionBar : 0 < (E.observed.member a).reads.attentionBar
  actionBar : 0 < (E.observed.member a).reads.actionBar
  emptyPulse : ∀ ω i, E.observed.pulseRemaining a ω i = 0
  lower : ∀ c, (E.normal.range a).lower c = if mindFloor c then some 0 else none
  upper : ∀ c, (E.normal.range a).upper c = none
  ref_integrable : IntervalIntegrable (referenceWriter E a input reference) volume 0 H
  activity_nonneg : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, 0 ≤ mindActivity (reference t) i
  relation : ∀ t ∈ Icc (0 : ℝ) H, ∀ i j,
    mindRelation (reference t) i j = mindRelation (reference 0) i j +
      ∫ s in (0 : ℝ)..t, referenceWriter E a input reference s (.inl (i,j))
  trace : ∀ t ∈ Icc (0 : ℝ) H, ∀ i l,
    mindTrace (reference t) i l = mindTrace (reference 0) i l +
      ∫ s in (0 : ℝ)..t, referenceWriter E a input reference s (.inr (.inr (i,l)))
  (ε₀ Jprep Lprep : ℝ)
  ε₀_nonneg : 0 ≤ ε₀
  Jprep_nonneg : 0 ≤ Jprep
  Lprep_nonneg : 0 ≤ Lprep
  activity_residual : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
    |mindActivity (reference t) i - mindActivity (reference 0) i -
      ∫ s in (0 : ℝ)..t, referenceWriter E a input reference s (.inr (.inl i))| ≤ Jprep
  initial : ∀ ω, ‖memoryState E a 0 ω - reference 0 ∘ memoryIndex‖ ≤ ε₀
  face : MemoryIndex (Fin (N a)) (Λ a) → ℝ
  face_pos : ∀ c, 0 < face c
  varpi : MemoryIndex (Fin (N a)) (Λ a) → ℝ
  varpi_pos : ∀ c, 0 < varpi c
  cap : MemoryIndex (Fin (N a)) (Λ a) → ℝ
  cap_nonneg : ∀ c, 0 ≤ cap c
  energy : MemoryIndex (Fin (N a)) (Λ a) → ℝ≥0 → ℝ≥0∞
  energy_budget : ∀ c, (∫⁻ t in Ioc 0 H, energy c t
    ∂MathFin.ItoIntegralL2.timeMeasure) ≤ ENNReal.ofReal (cap c)
  clearance : ∀ t ∈ Icc (0 : ℝ) H, ∀ c,
    |reference t (memoryIndex c)| +
      2 * (ε₀ + ‖varpi‖ + Jprep) * Real.exp (2 * Lprep * H) < face c
  lipschitz : ∀ t ∈ Icc (0 : ℝ) H, ∀ s, PhysicalMindState s →
    (∀ c, |s (memoryIndex c)| ≤ face c) →
    ‖assembledDrift (E.observed.member a).drift (input t) 0 s ∘ memoryIndex -
      referenceWriter E a input reference t‖ ≤
        Lprep * ‖s ∘ memoryIndex - reference t ∘ memoryIndex‖
  energy_bound : ∀ t ≤ H, ∀ s, PhysicalMindState s →
    (∀ c, |s (memoryIndex c)| ≤ face c) → ∀ c,
    ∑' j, ‖(E.observed.member a).amplitude (s, input t, 0) (memoryIndex c) j‖ₑ ^ 2 ≤ energy c t

namespace PreparationData
variable {E} {a : A} {H : ℝ≥0} (C : PreparationData E a H)

def δprep : ℝ := 2 * (C.ε₀ + ‖C.varpi‖ + C.Jprep) * Real.exp (2 * C.Lprep * H)
def εprep : ℝ := min 1 (∑ c, CountableScopeRepair.rowPrice (C.varpi c) (C.cap c))
def controller (t : ℝ≥0) (ω : Ω) : MemoryIndex (Fin (N a)) (Λ a) → ℝ :=
  fun c ↦ memoryState E a t ω c / C.face c
def stop : Ω → WithTop ℝ≥0 := exitTime C.controller 1

theorem ε₀_le_δprep : C.ε₀ ≤ C.δprep := by
  have he : 1 ≤ Real.exp (2 * C.Lprep * H) := Real.one_le_exp (by
    exact mul_nonneg (mul_nonneg (by norm_num) C.Lprep_nonneg) H.coe_nonneg)
  have hn := norm_nonneg C.varpi
  have hj := C.Jprep_nonneg
  have hε := C.ε₀_nonneg
  unfold δprep
  nlinarith

include C in
theorem mode_zero (t : ℝ≥0) (ω : Ω) : E.observed.rawMode t ω a = 0 :=
  native_zero_mode E a C.attention C.output C.attentionBar C.actionBar C.emptyPulse t ω

theorem controller_continuous (ω : Ω) : Continuous fun t ↦ C.controller t ω :=
  continuous_pi fun c ↦ (((continuous_apply (memoryIndex c)).comp
    (E.observed.continuous a ω)).div_const (C.face c))

theorem stop_stopping : IsStoppingTime ℱ C.stop := by
  apply isStoppingTime_exitTime
  · intro t
    have hm (c) : Measurable[ℱ t] (fun ω ↦ C.controller t ω c) :=
      (((measurable_pi_apply (memoryIndex c)).comp
        (E.observed.adapted a t).measurable).div_const (C.face c))
    let : MeasurableSpace Ω := ℱ t
    exact (measurable_pi_iff.mpr hm).stronglyMeasurable
  · exact C.controller_continuous

theorem initial_norm (ω : Ω) : ‖C.controller 0 ω‖ < 1 := by
  apply (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr
  intro c
  change |memoryState E a 0 ω c / C.face c| < 1
  rw [abs_div, abs_of_pos (C.face_pos c), div_lt_one (C.face_pos c)]
  have he := (norm_le_pi_norm (memoryState E a 0 ω - C.reference 0 ∘ memoryIndex) c).trans
    (C.initial ω)
  change |memoryState E a 0 ω c - C.reference 0 (memoryIndex c)| ≤ C.ε₀ at he
  have hb := abs_add_le (memoryState E a 0 ω c - C.reference 0 (memoryIndex c))
    (C.reference 0 (memoryIndex c))
  rw [sub_add_cancel] at hb
  have hc := C.clearance 0 ⟨le_rfl, H.coe_nonneg⟩ c
  change |C.reference 0 (memoryIndex c)| + C.δprep < C.face c at hc
  exact hb.trans_lt (by linarith [C.ε₀_le_δprep])

theorem box_before_stop {ω : Ω} {t : ℝ≥0}
    (ht : t ≤ stopTime (C.stop ω) H) :
    ∀ c, |memoryState E a t ω c| ≤ C.face c := by
  have hh := norm_le_before_boundedExit (R := 1) (H := H)
    (C.controller_continuous ω) (C.initial_norm ω).le ht
  intro c
  have hc := (norm_le_pi_norm (C.controller t ω) c).trans hh
  change |memoryState E a t ω c / C.face c| ≤ 1 at hc
  rwa [abs_div, abs_of_pos (C.face_pos c), div_le_one (C.face_pos c)] at hc

theorem residual (t : HorizonTime (H : ℝ)) :
    ‖(C.reference t ∘ memoryIndex) -
      ((C.reference 0 ∘ memoryIndex) +
        ∫ s in (0 : ℝ)..(t : ℝ), referenceWriter E a C.input C.reference s)‖ ≤ C.Jprep := by
  apply (pi_norm_le_iff_of_nonneg C.Jprep_nonneg).mpr
  intro c
  have hi := forcing_prefix_integrable H.coe_nonneg t _ C.ref_integrable
  let P : (MemoryIndex (Fin (N a)) (Λ a) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj c
  have he := P.intervalIntegral_comp_comm hi
  change (∫ s in (0 : ℝ)..(t : ℝ), referenceWriter E a C.input C.reference s c) =
    (∫ s in (0 : ℝ)..(t : ℝ), referenceWriter E a C.input C.reference s) c at he
  simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, Real.norm_eq_abs, ← he]
  cases c with
  | inl ij =>
    change |mindRelation (C.reference t) ij.1 ij.2 -
      (mindRelation (C.reference 0) ij.1 ij.2 + _)| ≤ C.Jprep
    rw [C.relation t t.property ij.1 ij.2]
    simpa using C.Jprep_nonneg
  | inr c => cases c with
    | inl i => simpa only [memoryIndex, mindActivity, sub_add_eq_sub_sub] using
        C.activity_residual t t.property i
    | inr il =>
      change |mindTrace (C.reference t) il.1 il.2 -
        (mindTrace (C.reference 0) il.1 il.2 + _)| ≤ C.Jprep
      rw [C.trace t t.property il.1 il.2]
      simpa using C.Jprep_nonneg

end PreparationData
end
end MindFormal.A716RecallConsumers
