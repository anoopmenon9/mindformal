/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.ProbeBox
import MindFormal.Run.CalibrationTransfer.Event

/-! One common original-row event and strict exclusion of the artificial exit. -/
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open ItoFiltration
open scoped NNReal BigOperators ENNReal
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

namespace ProbeData
variable (C : ProbeData E a H)

def εenv : ℝ := min 1 (C.εentry + ∑ c, CountableScopeRepair.rowPrice (C.varpi c) (C.cap c))

theorem time_le_stop {ω : Ω} {t : ℝ≥0} (ht : t ≤ H)
    (hs : (t : WithTop ℝ≥0) ≤ C.stop ω) : t ≤ stopTime (C.stop ω) H := by
  apply WithTop.coe_le_coe.mp
  rw [coe_stopTime]
  exact le_min (WithTop.coe_le_coe.mpr ht) hs

theorem bracket_bound {ω : Ω} (hω : ω ∈ C.entry) (G : NativeGeometry E a H ω)
    (c : ProbeIndex (Fin (N a))) :
    CountableScopeRepair.CompleteProjection.stoppedBracket E a (unitProjection (probeIndex c))
      H C.stop ω ≤ ENNReal.ofReal (C.cap c) := by
  unfold CountableScopeRepair.CompleteProjection.stoppedBracket
    CountableScopeRepair.OriginalWindows.bracket
  apply le_trans _ (C.energy_budget c)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  by_cases hs : (t : WithTop ℝ≥0) ≤ C.stop ω
  · have he : CountableScopeRepair.CompleteProjection.stoppedLoading E a
        (unitProjection (probeIndex c)) C.stop (t, ω) = fun j ↦
        (E.observed.member a).amplitude (E.observed.path a t ω, C.drive, 0) (probeIndex c) j := by
      funext j
      rw [CountableScopeRepair.CompleteProjection.stoppedLoading,
        indicator_of_mem (show (t, ω) ∈ stopSet C.stop from hs), unit_loading,
        C.input t ht.2 ω, C.mode_zero]
    rw [he]
    have hb := C.box_before_stop hω G (C.time_le_stop ht.2 hs)
    exact C.energy_bound t ht.2 _ (G.physical t) hb.1 hb.2.1 hb.2.2 c
  · have he : CountableScopeRepair.CompleteProjection.stoppedLoading E a
        (unitProjection (probeIndex c)) C.stop (t, ω) = 0 := by
      funext j
      simp only [CountableScopeRepair.CompleteProjection.stoppedLoading,
        indicator_of_notMem (show (t, ω) ∉ stopSet C.stop from hs), Pi.zero_apply]
    simp only [he, Pi.zero_apply, enorm_zero, zero_pow (by norm_num : 2 ≠ 0), tsum_zero]
    exact bot_le

def NoiseControl (ω : Ω) : Prop := ∀ c (t : ℝ≥0), t ≤ H →
  |CountableScopeRepair.CompleteProjection.stoppedInnovation E a
    (unitProjection (probeIndex c)) C.stop t ω| < C.varpi c

theorem innovation_event [Countable J] :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ C.entry ∧
      1 - C.εenv ≤ μ.real good ∧ ∀ ω ∈ good,
        Nonempty (NativeGeometry E a H ω) ∧ C.NoiseControl ω := by
  let bad := fun c ↦ {ω | (∃ t ≤ H, C.varpi c ≤
      |CountableScopeRepair.CompleteProjection.stoppedInnovation E a
        (unitProjection (probeIndex c)) C.stop t ω|) ∧
      CountableScopeRepair.CompleteProjection.stoppedBracket E a
        (unitProjection (probeIndex c)) H C.stop ω ≤ ENNReal.ofReal (C.cap c)}
  obtain ⟨good, hgm, hgs, hg, hmass⟩ := finite_certificate_event μ C.entry
    C.entry_measurable C.entry_mass bad
    (fun c ↦ CountableScopeRepair.rowPrice (C.varpi c) (C.cap c))
    (fun c ↦ CountableScopeRepair.CompleteProjection.stopped_tail E a
      (unitProjection (probeIndex c)) H C.stop C.stop_stopping
      (C.cap_nonneg c) (C.varpi_pos c)) (native_geometry E a H)
  refine ⟨good, hgm, hgs, hmass, ?_⟩
  intro ω hω
  refine ⟨(hg ω hω).1, ?_⟩
  intro c t ht
  let G := Classical.choice (hg ω hω).1
  by_contra hn
  exact (hg ω hω).2 c ⟨⟨t, ht, le_of_not_gt hn⟩, C.bracket_bound (hgs hω) G c⟩

theorem noise_before_stop {ω : Ω} (G : NativeGeometry E a H ω) (hn : C.NoiseControl ω)
    (c : ProbeIndex (Fin (N a))) (t : HorizonTime (H : ℝ))
    (ht : (t.val.toNNReal : WithTop ℝ≥0) ≤ C.stop ω) :
    |G.noise (probeIndex c) t| ≤ C.varpi c := by
  have hh := hn c t.val.toNNReal (Real.toNNReal_le_iff_le_coe.mpr t.property.2)
  rw [CountableScopeRepair.CompleteProjection.stoppedInnovation, unit_innovation,
    stopTime_of_le ht] at hh
  exact (G.noise_actual _ t ▸ hh).le

theorem strict_before_stop {ω : Ω} (hω : ω ∈ C.entry) (G : NativeGeometry E a H ω)
    (hn : C.NoiseControl ω) (t : ℝ≥0) (ht : t ≤ H)
    (hs : (t : WithTop ℝ≥0) ≤ C.stop ω) : ‖C.controller t ω‖ < 1 := by
  let tH : HorizonTime (H : ℝ) := ⟨t, t.coe_nonneg, ht⟩
  have hw (c) (s : HorizonTime (H : ℝ)) (hst : s ≤ tH) :
      |G.noise (probeIndex c) s| ≤ C.varpi c :=
    C.noise_before_stop G hn c s
      ((WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hst)).trans hs)
  apply (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr
  intro c
  cases c with
  | inr i =>
    have hh := G.activity_upper E i (C.varpi_pos (.inr i)).le tH (hw (.inr i))
    have hi : activity E.observed a 0 ω i ≤ C.xstar i + C.δ₀ := by
      linarith [(abs_le.mp (C.initial_x ω hω i)).2]
    have hm := max_le_max hi (le_refl (1 - (E.observed.member a).activity.g))
    change |activity E.observed a t ω i / C.X| < 1
    have hxt : 0 ≤ activity E.observed a t ω i := (G.physical t).1 i
    rw [abs_div, abs_of_pos C.X_pos, abs_of_nonneg hxt, div_lt_one C.X_pos]
    simp only [tH, Real.toNNReal_coe] at hh
    exact hh.trans_lt (by linarith [C.activity_close i])
  | inl ij =>
    have hf (s : HorizonTime (H : ℝ)) (hst : s ≤ tH) :
        |writer E a ω s.val.toNNReal (.inl ij)| ≤ C.KW := by
      have hsH : s.val.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr s.property.2
      have hsT : s.val.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hst
      change |assembledDrift (E.observed.member a).drift (E.observed.input _ ω a)
        (E.observed.rawMode _ ω a) (E.observed.path a _ ω) (.inl ij)| ≤ _
      rw [C.input _ hsH ω, C.mode_zero]
      exact C.drift_bound _ (G.physical _) (C.box_before_stop hω G
        (C.time_le_stop hsH ((WithTop.coe_le_coe.mpr hsT).trans hs))) ij.1 ij.2
    have hd := normal_displacement H.coe_nonneg (G.dynamics (.inl ij)) C.KW_nonneg
      (C.varpi_pos (.inl ij)).le tH hf (by
        simpa only [G.noise_zero, sub_zero, probeIndex] using hw (.inl ij))
    have hlo : (E.normal.range a).lower (.inl ij) = none := by rw [C.lower]; rfl
    rw [hlo, C.upper] at hd
    simp only [reflectionFactor, and_self, ite_true, one_mul, nativeCoordinate,
      tH, ContinuousMap.coe_mk, Real.toNNReal_coe, Real.toNNReal_zero] at hd
    change |mindRelation (E.observed.path a t ω) ij.1 ij.2 -
      mindRelation (E.observed.path a 0 ω) ij.1 ij.2| ≤
      (t : ℝ) * C.KW + C.varpi (.inl ij) at hd
    have he := norm_sub_le_norm_sub_add_norm_sub
      (mindRelation (E.observed.path a t ω) ij.1 ij.2)
      (mindRelation (E.observed.path a 0 ω) ij.1 ij.2) (C.Wstar ij.1 ij.2)
    simp only [Real.norm_eq_abs] at he
    have hh := C.writer_close ij.1 ij.2
    change C.δ₀ + C.KW * H + C.varpi (.inl ij) < C.RW at hh
    have htime := mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ H from ht) C.KW_nonneg
    change |(mindRelation (E.observed.path a t ω) ij.1 ij.2 - C.Wstar ij.1 ij.2) / C.RW| < 1
    rw [abs_div, abs_of_pos C.RW_pos, div_lt_one C.RW_pos]
    linarith [C.initial_W ω hω ij.1 ij.2]

theorem no_exit {ω : Ω} (hω : ω ∈ C.entry) (G : NativeGeometry E a H ω)
    (hn : C.NoiseControl ω) : (H : WithTop ℝ≥0) < C.stop ω := by
  by_contra hh
  have hτH : C.stop ω ≤ (H : WithTop ℝ≥0) := le_of_not_gt hh
  let r := stopTime (C.stop ω) H
  have hr : (r : WithTop ℝ≥0) = C.stop ω := by rw [coe_stopTime, min_eq_right hτH]
  obtain ⟨s, hs, hreach⟩ := (exitTime_le_iff (C.controller_continuous ω) r).mp hr.ge
  have hsτ : (s : WithTop ℝ≥0) ≤ C.stop ω := by rw [← hr]; exact_mod_cast hs
  exact (not_le.mpr (C.strict_before_stop hω G hn s
    (hs.trans (stopTime_le _ _)) hsτ)) hreach

theorem native_event [Countable J] :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ C.entry ∧
      1 - C.εenv ≤ μ.real good ∧ ∀ ω ∈ good,
        Nonempty (NativeGeometry E a H ω) ∧ (H : WithTop ℝ≥0) < C.stop ω ∧
        ∀ t ≤ H, C.InBox (E.observed.path a t ω) ∧
          ∀ c, |CountableScopeRepair.CompleteProjection.coordinateInnovation E a
            (probeIndex c) t ω| ≤ C.varpi c := by
  obtain ⟨good, hgm, hgs, hmass, hg⟩ := C.innovation_event
  refine ⟨good, hgm, hgs, hmass, ?_⟩
  intro ω hω
  let G := Classical.choice (hg ω hω).1
  have hn := (hg ω hω).2
  have hstop := C.no_exit (hgs hω) G hn
  refine ⟨(hg ω hω).1, hstop, ?_⟩
  intro t ht
  have hτ : (t : WithTop ℝ≥0) ≤ C.stop ω := (WithTop.coe_le_coe.mpr ht).trans hstop.le
  refine ⟨C.box_before_stop (hgs hω) G (C.time_le_stop ht hτ), ?_⟩
  intro c
  have hh := hn c t ht
  rw [CountableScopeRepair.CompleteProjection.stoppedInnovation, unit_innovation,
    stopTime_of_le hτ] at hh
  exact hh.le

end ProbeData
end
end MindFormal.A716RecallConsumers
