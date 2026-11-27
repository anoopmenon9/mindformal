/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.Preparation

/-! The preparation certificate uses a stopped union bound and strict clearance. -/
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open CountableContinuationRepair ItoFiltration
open scoped NNReal ENNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

namespace PreparationData
variable (C : PreparationData E a H)

theorem time_le_stop {ω : Ω} {t : ℝ≥0} (ht : t ≤ H)
    (hs : (t : WithTop ℝ≥0) ≤ C.stop ω) : t ≤ stopTime (C.stop ω) H := by
  apply WithTop.coe_le_coe.mp
  rw [coe_stopTime]
  exact le_min (WithTop.coe_le_coe.mpr ht) hs

theorem bracket_bound {ω : Ω} (G : MemoryGeometry E a H ω)
    (c : MemoryIndex (Fin (N a)) (Λ a)) :
    CountableScopeRepair.CompleteProjection.stoppedBracket E a (unitProjection (memoryIndex c))
      H C.stop ω ≤ ENNReal.ofReal (C.cap c) := by
  unfold CountableScopeRepair.CompleteProjection.stoppedBracket
    CountableScopeRepair.OriginalWindows.bracket
  apply le_trans _ (C.energy_budget c)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  by_cases hs : (t : WithTop ℝ≥0) ≤ C.stop ω
  · have he : CountableScopeRepair.CompleteProjection.stoppedLoading E a
        (unitProjection (memoryIndex c)) C.stop (t, ω) = fun j ↦
        (E.observed.member a).amplitude
          (E.observed.path a t ω, C.input t, 0) (memoryIndex c) j := by
      funext j
      rw [CountableScopeRepair.CompleteProjection.stoppedLoading,
        indicator_of_mem (show (t, ω) ∈ stopSet C.stop from hs), unit_loading,
        C.actual_input t ht.2 ω, C.mode_zero]
    rw [he]
    exact C.energy_bound t ht.2 _ (G.physical t)
      (C.box_before_stop (C.time_le_stop ht.2 hs)) c
  · have he : CountableScopeRepair.CompleteProjection.stoppedLoading E a
        (unitProjection (memoryIndex c)) C.stop (t, ω) = 0 := by
      funext j
      simp only [CountableScopeRepair.CompleteProjection.stoppedLoading,
        indicator_of_notMem (show (t, ω) ∉ stopSet C.stop from hs), Pi.zero_apply]
    simp only [he, Pi.zero_apply, enorm_zero, zero_pow (by norm_num : 2 ≠ 0), tsum_zero]
    exact bot_le

def NoiseControl (ω : Ω) : Prop := ∀ c (t : ℝ≥0), t ≤ H →
  |CountableScopeRepair.CompleteProjection.stoppedInnovation E a
    (unitProjection (memoryIndex c)) C.stop t ω| < C.varpi c

theorem innovation_event [Countable J] :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - C.εprep ≤ μ.real good ∧
      ∀ ω ∈ good, Nonempty (MemoryGeometry E a H ω) ∧ C.NoiseControl ω := by
  let bad := fun c ↦ {ω | (∃ t ≤ H, C.varpi c ≤
      |CountableScopeRepair.CompleteProjection.stoppedInnovation E a
        (unitProjection (memoryIndex c)) C.stop t ω|) ∧
      CountableScopeRepair.CompleteProjection.stoppedBracket E a
        (unitProjection (memoryIndex c)) H C.stop ω ≤ ENNReal.ofReal (C.cap c)}
  obtain ⟨good, hgm, _, hg, hmass⟩ := finite_certificate_event μ univ MeasurableSet.univ
    (ε := 0) (by simp) bad
    (fun c ↦ CountableScopeRepair.rowPrice (C.varpi c) (C.cap c))
    (fun c ↦ CountableScopeRepair.CompleteProjection.stopped_tail E a
      (unitProjection (memoryIndex c)) H C.stop C.stop_stopping
      (C.cap_nonneg c) (C.varpi_pos c)) (memory_geometry E a H C.lower C.upper)
  refine ⟨good, hgm, ?_, ?_⟩
  · simpa only [εprep, zero_add] using hmass
  · intro ω hω
    refine ⟨(hg ω hω).1, ?_⟩
    intro c t ht
    let G := Classical.choice (hg ω hω).1
    by_contra hn
    exact (hg ω hω).2 c ⟨⟨t, ht, le_of_not_gt hn⟩, C.bracket_bound G c⟩

theorem noise_before_stop {ω : Ω} (G : MemoryGeometry E a H ω) (hn : C.NoiseControl ω)
    (t : HorizonTime (H : ℝ)) (hs : (t.val.toNNReal : WithTop ℝ≥0) ≤ C.stop ω) :
    ‖G.noise t‖ ≤ ‖C.varpi‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg C.varpi)).mpr
  intro c
  have hh := hn c t.val.toNNReal (Real.toNNReal_le_iff_le_coe.mpr t.property.2)
  rw [CountableScopeRepair.CompleteProjection.stoppedInnovation, unit_innovation,
    stopTime_of_le hs] at hh
  have ht : t.val.toNNReal = (⟨t, t.property.1⟩ : ℝ≥0) := by
    apply NNReal.eq
    exact Real.coe_toNNReal _ t.property.1
  rw [G.noise_actual, ← ht]
  exact hh.le.trans ((le_abs_self _).trans (norm_le_pi_norm C.varpi c))

theorem enclosure_before_stop {ω : Ω} (G : MemoryGeometry E a H ω) (hn : C.NoiseControl ω)
    (t : ℝ≥0) (ht : t ≤ H) (hs : (t : WithTop ℝ≥0) ≤ C.stop ω) :
    ‖memoryState E a t ω - C.reference t ∘ memoryIndex‖ ≤ C.δprep := by
  let tH : HorizonTime (H : ℝ) := ⟨t, t.coe_nonneg, ht⟩
  have he := residual_enclosure_prefix H.coe_nonneg memoryFloor
    (memoryWriter E a ω) (referenceWriter E a C.input C.reference)
    G.integrable C.ref_integrable (memoryState E a 0 ω) (C.reference 0 ∘ memoryIndex)
    G.noise (memoryPath E a H ω) (fun s ↦ C.reference s ∘ memoryIndex)
    C.ε₀_nonneg (norm_nonneg C.varpi) C.Jprep_nonneg C.Lprep_nonneg G.equation
    (by
      intro s c hc
      cases c with
      | inl _ => cases hc
      | inr c => cases c with
        | inl i => exact C.activity_nonneg s s.property i
        | inr _ => cases hc)
    C.residual (C.initial ω) tH
    (fun s hst ↦ C.noise_before_stop G hn s
      ((WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hst)).trans hs))
    (by
      intro s hst
      have hsH : s.val.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr s.property.2
      have hst' : s.val.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hst
      have hbox := C.box_before_stop (C.time_le_stop hsH
        ((WithTop.coe_le_coe.mpr hst').trans hs))
      have hsn : s.val.toNNReal = (⟨s, s.property.1⟩ : ℝ≥0) := by
        apply NNReal.eq
        exact Real.coe_toNNReal _ s.property.1
      change ‖assembledDrift (E.observed.member a).drift
        (E.observed.input _ ω a) (E.observed.rawMode _ ω a)
        (E.observed.path a _ ω) ∘ memoryIndex - _‖ ≤ _
      rw [C.actual_input _ hsH ω, C.mode_zero, Real.coe_toNNReal _ s.property.1]
      simpa only [memoryPath, projectPath, onHorizon, nativePath,
        ContinuousMap.coe_mk, Function.comp_def, ← hsn] using
        C.lipschitz s s.property _ (G.physical s.val.toNNReal) hbox)
  exact he

theorem no_exit {ω : Ω} (G : MemoryGeometry E a H ω) (hn : C.NoiseControl ω) :
    (H : WithTop ℝ≥0) < C.stop ω := by
  have hstrict (t : ℝ≥0) (ht : t ≤ H) (hs : (t : WithTop ℝ≥0) ≤ C.stop ω) :
      ‖C.controller t ω‖ < 1 := by
    apply (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr
    intro c
    change |memoryState E a t ω c / C.face c| < 1
    rw [abs_div, abs_of_pos (C.face_pos c), div_lt_one (C.face_pos c)]
    have he := (norm_le_pi_norm (memoryState E a t ω - C.reference t ∘ memoryIndex) c).trans
      (C.enclosure_before_stop G hn t ht hs)
    change |memoryState E a t ω c - C.reference t (memoryIndex c)| ≤ C.δprep at he
    have hb := abs_add_le (memoryState E a t ω c - C.reference t (memoryIndex c))
      (C.reference t (memoryIndex c))
    rw [sub_add_cancel] at hb
    have hc := C.clearance t ⟨t.coe_nonneg, ht⟩ c
    change |C.reference t (memoryIndex c)| + C.δprep < C.face c at hc
    exact hb.trans_lt (by linarith)
  by_contra hh
  have hτH : C.stop ω ≤ (H : WithTop ℝ≥0) := le_of_not_gt hh
  let r := stopTime (C.stop ω) H
  have hr : (r : WithTop ℝ≥0) = C.stop ω := by rw [coe_stopTime, min_eq_right hτH]
  obtain ⟨s, hs, hreach⟩ := (exitTime_le_iff (C.controller_continuous ω) r).mp hr.ge
  have hsτ : (s : WithTop ℝ≥0) ≤ C.stop ω := by rw [← hr]; exact_mod_cast hs
  exact (not_le.mpr (hstrict s (hs.trans (stopTime_le _ _)) hsτ)) hreach

theorem native_event [Countable J] :
    ∃ good : Set Ω, MeasurableSet good ∧ μ.real goodᶜ ≤ C.εprep ∧
      ∀ ω ∈ good, (H : WithTop ℝ≥0) < C.stop ω ∧
        ∀ t ≤ H, ‖memoryState E a t ω - C.reference t ∘ memoryIndex‖ ≤ C.δprep := by
  obtain ⟨good, hgm, hmass, hg⟩ := C.innovation_event
  refine ⟨good, hgm, ?_, ?_⟩
  · rw [measureReal_compl hgm, probReal_univ]
    linarith
  · intro ω hω
    let G := Classical.choice (hg ω hω).1
    have hstop := C.no_exit G (hg ω hω).2
    refine ⟨hstop, ?_⟩
    intro t ht
    exact C.enclosure_before_stop G (hg ω hω).2 t ht
      ((WithTop.coe_le_coe.mpr ht).trans hstop.le)

end PreparationData
end
end MindFormal.A716RecallConsumers
