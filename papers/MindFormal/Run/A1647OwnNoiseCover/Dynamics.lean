/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1647OwnNoiseCover.NativeRun
import MindFormal.Run.A699Shared.ScalarNative
import MindFormal.Tools.A617Settling.ScalarWindow
import MindFormal.Tools.A699Shared.ScalarElapsed
import MindFormal.Tools.A1624ActivityCover.Comparison
import MindFormal.Run.A1043LongRunAttention.SlopePaths

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1647OwnNoiseCover

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory GroupsWorld A699Shared A1043LongRunAttention
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ}
  {T Λ : Type*} [Fintype T] [Fintype Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : Run hB N n T Λ) {G : Fin N → ℝ} {W : Fin N → ℝ≥0 → Ω → ℝ}

abbrev FloorOnly := A674GeneralNoise.FloorOnly E

/-- Continuous restrictions of the original coordinates, in elapsed real time. -/
def scalarSegment {D : ℝ} (x : ℝ → ℝ) (hx : Continuous x) (a : ℝ) :
    C(HorizonTime D, ℝ) :=
  ⟨fun r ↦ x (a + r), (hx.comp (continuous_const.add continuous_id)).comp
    continuous_subtype_val⟩

/-- The original reflected scalar equation holds on a common event at
every finite elapsed window. This includes windows with random endpoints. -/
theorem activity_dynamics (floor : FloorOnly E) (D : ActivityNoise E G W) :
    ∀ᵐ ω ∂μ, ∀ i (hw : Continuous fun s ↦ G i * W i s ω)
      (a t : ℝ) (_ha : 0 ≤ a) (hat : a ≤ t),
      ScalarDynamics (sub_nonneg.mpr hat)
        (scalarSegment (fun r ↦ act E i r.toNNReal ω)
          ((act_continuous E i ω).comp continuous_real_toNNReal) a)
        (scalarSegment (fun r ↦ G i * W i r.toNNReal ω) (hw.comp continuous_real_toNNReal) a)
        (fun r ↦ actDrift E i (a + r).toNNReal ω) := by
  filter_upwards [own_windows E, A699Shared.native_scalar_dynamics E, D.original]
    with ω ⟨hn, hc⟩ hd hg i hw a t ha hat
  let H : ℝ≥0 := ⟨t, ha.trans hat⟩
  obtain ⟨k, hk⟩ := hc H
  obtain ⟨w, hrow, hscalar, _⟩ := hd k () H hk i (floor.activity () i) (floor.upper () _)
  have hnoise : w = restrictScalar (H : ℝ) (fun s ↦ G i * W i s ω) hw := by
    ext u
    have htH : u.val.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr u.2.2
    have hi := (hn k).2 _ (htH.trans (hk.trans ((E.equations.window k).time_le ω)))
      (.inr (.inl i))
    rw [min_eq_left (htH.trans hk), hg i] at hi
    exact (hrow u).trans hi.symm
  rw [hnoise] at hscalar
  have hw' := A617Settling.scalar_window H.coe_nonneg (sub_nonneg.mpr hat) _ _ _ hscalar a ha
    (by change a + (t - a) ≤ t; linarith)
  apply hw'.congr_forcing
  intro r hr
  have hmem : a + r ∈ Icc 0 (H : ℝ) :=
    ⟨by linarith [hr.1], by change a + r ≤ t; linarith [hr.2]⟩
  simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ hmem]
  rfl

section Comparison

variable {ν K a t : ℝ} {x w T : ℝ → ℝ} {hx : Continuous x} {hw : Continuous w}
  {hat : a ≤ t}

/-- Upper comparison retaining the signed innovation error at the endpoint. -/
theorem activity_upper_signed (hν : 0 < ν)
    (hd : ScalarDynamics (sub_nonneg.mpr hat) (scalarSegment x hx a) (scalarSegment w hw a)
      (fun u ↦ ν * (T (a + u) - x (a + u))))
    (hT : ∀ r ∈ Icc a t, T r ≤ K)
    (y v : ℝ → ℝ) (hy : Continuous y) (hv : Continuous v)
    (hy0 : ∀ u ∈ Icc 0 (t - a), 0 ≤ y u)
    (hreg : ∃ k : C(HorizonTime (t - a), ℝ), Monotone k ∧
      ∀ u : HorizonTime (t - a), y u = y 0 +
        (∫ r in (0 : ℝ)..(u : ℝ), ν * (K - y r)) + (v u - v 0) + k u)
    {δ : ℝ} (hstart : x a - y 0 ≤ δ)
    (hdriver : ∀ r ∈ Icc a t, -δ ≤ (w r - w a) - (v (r - a) - v 0)) :
    x t - y (t - a) ≤ δ + ((w t - w a) - (v (t - a) - v 0)) := by
  let Y : C(HorizonTime (t - a), ℝ) := ⟨fun u ↦ y u, hy.comp continuous_subtype_val⟩
  let V : C(HorizonTime (t - a), ℝ) := ⟨fun u ↦ v u, hv.comp continuous_subtype_val⟩
  let g := fun r ↦ ν * (K - y r)
  let z : HorizonTime (t - a) := ⟨t - a, sub_nonneg.mpr hat, le_rfl⟩
  have hg : Continuous g := continuous_const.mul (continuous_const.sub hy)
  have he := scalar_dissipative_upper_signed (sub_nonneg.mpr hat)
    (scalarSegment x hx a) Y (scalarSegment w hw a) V _ g hd
    (hg.intervalIntegrable _ _) (fun u ↦ hy0 _ u.2) hreg z
    (by simpa only [scalarSegment, ContinuousMap.coe_mk, add_zero, Y] using hstart)
    (by
      intro u _
      have hs := hdriver (a + u) ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
      simpa only [scalarSegment, ContinuousMap.coe_mk, add_zero, V, add_sub_cancel_left] using hs)
    (by
      intro u _ hu
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub (hT _ ⟨by linarith [u.2.1], by linarith [u.2.2]⟩) hu) hν.le)
  have hsum : a + (t - a) = t := by ring
  simpa only [scalarSegment, ContinuousMap.coe_mk, Y, V, z, hsum, add_zero] using he

/-- Nonnegative slope comparison from below, with the existing reflected
comparison and exact twice-the-window-error allowance. -/
theorem activity_slope_lower (hν : 0 < ν)
    (hd : ScalarDynamics (sub_nonneg.mpr hat) (scalarSegment x hx a) (scalarSegment w hw a)
      (fun u ↦ ν * (T (a + u) - x (a + u))))
    (hT : ∀ r ∈ Icc a t, 0 ≤ T r) {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hnoise : ∀ r ∈ Icc a t, |w r - w a - c * (r - a)| ≤ δ) :
    referenceActivity ν (c / ν) (x a) (t - a) - 2 * δ ≤ x t := by
  let o : HorizonTime (t - a) := ⟨0, le_rfl, sub_nonneg.mpr hat⟩
  let z : HorizonTime (t - a) := ⟨t - a, sub_nonneg.mpr hat, le_rfl⟩
  have hx0 : 0 ≤ x a := by simpa [scalarSegment, o] using hd.nonnegative o
  have hlow := lower_dynamics (ν := ν) (sub_nonneg.mpr hat) hν hc hx0
  have he := scalar_dissipative_comparison (sub_nonneg.mpr hat) (refPath ν (c / ν) (x a))
    (scalarSegment x hx a) (linePath c) (scalarSegment w hw a) _ _ hlow hd z hδ
    (by simpa [refPath, referenceActivity_zero, scalarSegment] using hδ)
    (by
      intro u _
      have hs := hnoise (a + u) ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
      rw [add_sub_cancel_left] at hs
      have hv : linePath (H := t - a) c u - linePath c o = c * (u : ℝ) := by
        simp [linePath, o]
      change |(linePath c u - linePath c o) -
        (scalarSegment w hw a u - scalarSegment w hw a o)| ≤ δ
      rw [hv, abs_sub_comm]
      simpa only [scalarSegment, ContinuousMap.coe_mk, o, add_zero] using hs)
    (by
      intro u _ hu
      have hTu := hT (a + u) ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
      change -ν * referenceActivity ν (c / ν) (x a) u ≤ ν * (T (a + u) - x (a + u))
      change x (a + u) ≤ referenceActivity ν (c / ν) (x a) u at hu
      have hsub : -referenceActivity ν (c / ν) (x a) u ≤ T (a + u) - x (a + u) := by
        linarith
      simpa only [mul_neg, neg_mul] using mul_le_mul_of_nonneg_left hsub hν.le)
  have hsum : a + (t - a) = t := by ring
  simp only [refPath, scalarSegment, ContinuousMap.coe_mk, z, hsum] at he
  linarith

end Comparison
end
end MindFormal.A1647OwnNoiseCover
