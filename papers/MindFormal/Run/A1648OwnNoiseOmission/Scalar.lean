/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1648OwnNoiseOmission.Activity
import MindFormal.Tools.DeterministicBrownianShift.TubePrice
import MindFormal.Run.A699Shared.ScalarNative
import MindFormal.Run.A1043LongRunAttention.SlopePaths
import MindFormal.Tools.A699Shared.ScalarRestriction
import MindFormal.Tools.ScalarRestart

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A1648OwnNoiseOmission
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration A699Shared
open A1043LongRunAttention DeterministicBrownianShift.Joint
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : NativeRun (N := N) (n := n) (T := T) (Λ := Λ) hB} {G : Fin N → ℝ}

def scalarDriver (C : ActivityNoise E G) (i : Fin N) (ω : Ω) (H : ℝ≥0) :
    C(HorizonTime (H : ℝ), ℝ) :=
  restrictScalar H (fun t ↦ G i * continuousSource C.brownian i t ω)
    ((continuousSource_continuous C.brownian i ω).const_mul _)

/-- The existing native scalar equation, on all horizons of this complete
run, with the continuous version of the normalized actual innovation. -/
theorem scalar_dynamics (C : ActivityNoise E G) (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ i (H : ℝ≥0), ScalarDynamics H.coe_nonneg
      (nativeActivityPath E () i H ω) (scalarDriver C i ω H)
      (fun t ↦ actDrift E i t.toNNReal ω) := by
  filter_upwards [native_scalar_dynamics E, original_innovations E,
    common_source_version C.brownian] with ω hd he hw i H
  obtain ⟨k, hk, hi, _⟩ := he H
  obtain ⟨w, hrow, hx, _⟩ := hd k () H hk i (floor.activity () i) (floor.upper () _)
  have hdriver : w = scalarDriver C i ω H := by
    ext t
    rw [hrow]
    have ht : (t : ℝ).toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr t.property.2
    rw [show GivenCompleteHistory.innovation E k () (.inr (.inl i)) ω t =
      rowCont hB k ((E.equations.window k).rows () (.inr (.inl i))) (t : ℝ).toNNReal ω from rfl]
    rw [← hi _ ht]
    change _ = G i * continuousSource C.brownian i (t : ℝ).toNNReal ω
    rw [hw]
    unfold activityDriver
    exact (mul_div_cancel₀ _ (C.positive i).ne').symm
  rw [hdriver] at hx
  apply hx.congr_forcing
  intro t ht
  dsimp only
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ⟨ht.1.le, ht.2.le⟩]
  rfl

/-- The sloped-window comparison with the same reference paths and the
same error through the endpoints. The scalar equation stays on the
original complete path when shifted to the actual cut. -/
theorem slope_window (C : ActivityNoise E G) :
    ∀ᵐ ω ∂μ, (∀ i (H : ℝ≥0), ScalarDynamics H.coe_nonneg
      (nativeActivityPath E () i H ω) (scalarDriver C i ω H)
      (fun t ↦ actDrift E i t.toNNReal ω)) →
    ∀ i (a t : ℝ≥0) (c δ : ℝ), a ≤ t → 0 ≤ δ →
    (∀ r ∈ Icc (a : ℝ) (t : ℝ),
      |G i * (activityDriver E G i r.toNNReal ω - activityDriver E G i a ω) -
        c * (r - a)| ≤ δ) →
    let ν := (member E).drift.activity.ν
    let Tp := 1 - (member E).drift.activity.g
    (0 ≤ c → referenceActivity ν (c / ν) (act E i a ω) ((t : ℝ) - a) - 2 * δ ≤ act E i t ω) ∧
    act E i t ω ≤ max (referenceActivity ν (Tp + c / ν)
      (act E i a ω) ((t : ℝ) - a)) 0 + 2 * δ := by
  filter_upwards [common_source_version C.brownian] with ω hw hd i a t c δ hat hδ hξ
  let ν := (member E).drift.activity.ν
  let Tp := 1 - (member E).drift.activity.g
  have hν : 0 < ν := (member E).drift.activity.ν_pos
  let a₀ : HorizonTime (t : ℝ) := ⟨a, a.coe_nonneg, hat⟩
  let hD : 0 ≤ (t : ℝ) - a := sub_nonneg.mpr hat
  let x := shiftPath a₀ (nativeActivityPath E () i t ω)
  let w := shiftPath a₀ (scalarDriver C i ω t)
  let e : HorizonTime ((t : ℝ) - a) := ⟨(t : ℝ) - a, hD, le_rfl⟩
  let o : HorizonTime ((t : ℝ) - a) := ⟨0, le_rfl, hD⟩
  have hx (r : HorizonTime ((t : ℝ) - a)) : x r = act E i ((a : ℝ) + r).toNNReal ω := rfl
  have hxo : x o = act E i a ω := by rw [hx]; simp [o]
  have hxe : x e = act E i t ω := by
    rw [hx, show (a : ℝ) + (e : ℝ) = t from by dsimp [e]; ring, Real.toNNReal_coe]
  have hbase : ScalarDynamics hD x w (fun r ↦ actDrift E i ((a : ℝ) + r).toNNReal ω) :=
    (hd i t).shift a₀
  have hx0 := hbase.nonnegative o
  have hwval (r : HorizonTime ((t : ℝ) - a)) :
      w r = G i * activityDriver E G i ((a : ℝ) + r).toNNReal ω := by
    change G i * continuousSource C.brownian i ((a : ℝ) + r).toNNReal ω = _
    rw [hw]
  have hnoise (r : HorizonTime ((t : ℝ) - a)) :
      |(w r - w o) - c * (r : ℝ)| ≤ δ := by
    have hr := hξ ((a : ℝ) + r) ⟨by linarith [r.property.1], by linarith [r.property.2]⟩
    rw [hwval, hwval]
    rw [show (o : ℝ) = 0 from rfl, add_zero, Real.toNNReal_coe, ← mul_sub]
    rwa [show ((a : ℝ) + r) - a = r by ring] at hr
  have hline (r : HorizonTime ((t : ℝ) - a)) :
      linePath (H := (t : ℝ) - a) c r - linePath c o = c * (r : ℝ) := by
    simp [linePath, o]
  change (0 ≤ c → _) ∧ _
  refine ⟨fun hc ↦ ?_, ?_⟩
  · have hlow := lower_dynamics (ν := ν) hD hν hc hx0
    have hcmp := scalar_dissipative_comparison hD (refPath ν (c / ν) (x o)) x (linePath c) w
      _ _ hlow hbase e hδ (by
        change referenceActivity ν (c / ν) (x o) 0 - x o ≤ δ
        rw [referenceActivity_zero]; linarith) (by
        intro r _
        rw [hline, abs_sub_comm]
        exact hnoise r) (by
        intro r _ hle
        change x r ≤ referenceActivity ν (c / ν) (x o) r at hle
        have hT := (actTarget_bounds E i ((a : ℝ) + r).toNNReal ω).1
        change -ν * referenceActivity ν (c / ν) (x o) r ≤
          ν * (actTarget E i ((a : ℝ) + r).toNNReal ω - act E i ((a : ℝ) + r).toNNReal ω)
        rw [← hx r]
        nlinarith)
    change referenceActivity ν (c / ν) (x o) ((t : ℝ) - a) - x e ≤ 2 * δ at hcmp
    rw [hxo, hxe] at hcmp
    linarith
  · obtain ⟨k, hk, heq⟩ := cap_upper (H := (t : ℝ) - a) (c := c) (Tp := Tp) hD hν hx0
    have hcmp := scalar_dissipative_upper_comparison hD x (capPath ν (Tp + c / ν) (x o))
      w (linePath c) _ (fun r ↦ ν * (Tp - max (referenceActivity ν (Tp + c / ν) (x o) r) 0))
      hbase ((continuous_const.mul (continuous_const.sub
        ((reference_continuous _ _ _).max continuous_const))).intervalIntegrable _ _)
      (fun _ ↦ le_max_right _ _) ⟨k, hk, heq⟩ e hδ (by
        change x o - max (referenceActivity ν _ (x o) 0) 0 ≤ δ
        rw [referenceActivity_zero, max_eq_left hx0]; linarith) (by
        intro r _
        rw [hline]
        exact hnoise r) (by
        intro r _ hle
        change max (referenceActivity ν _ (x o) r) 0 ≤ x r at hle
        have hT : actTarget E i ((a : ℝ) + r).toNNReal ω < Tp :=
          (actTarget_bounds E i ((a : ℝ) + r).toNNReal ω).2
        change ν * (actTarget E i ((a : ℝ) + r).toNNReal ω - act E i ((a : ℝ) + r).toNNReal ω) ≤
          ν * (Tp - max (referenceActivity ν _ (x o) r) 0)
        rw [← hx r]
        nlinarith)
    change x e - max (referenceActivity ν _ (x o) ((t : ℝ) - a)) 0 ≤ 2 * δ at hcmp
    rw [hxo, hxe] at hcmp
    linarith

end
end MindFormal.A1648OwnNoiseOmission
