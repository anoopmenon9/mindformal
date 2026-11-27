/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.GivenHistoryDynamics.Equations
import MindFormal.Run.A674GeneralNoise.Geometry
import MindFormal.Tools.CompanionAttention.SignedWrite

/-! Signed relation budgets on the literal native histories. The world,
both clocks and every changing writer remain those of the complete experiment.
Only activity has a zero floor; the original relation innovation is charged once. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def nativePresence (a : A) (ω : Ω) (j : Fin (N a)) (t : ℝ≥0) : ℝ :=
  (E.observed.member a).presence (mindTrace (E.observed.path a t ω) j)

def nativeGain (a : A) (ω : Ω) (t : ℝ≥0) : ℝ :=
  (E.observed.member a).gain
    (fun v b ↦ |assembledResidual (E.observed.member a).drift (E.observed.input t ω a)
      (E.observed.path a t ω) v b|)

def nativePrediction (a : A) (ω : Ω) (i : Fin (N a)) (t : ℝ≥0) : ℝ :=
  ∑ l, mindRelation (E.observed.path a t ω) i l * mindActivity (E.observed.path a t ω) l

def nativeDrive (a : A) (ω : Ω) (i : Fin (N a)) (t : ℝ≥0) : ℝ :=
  (E.observed.member a).drive (E.observed.input t ω a i) (E.observed.rawMode t ω a i)
    (mindValue (E.observed.path a t ω) i)

theorem native_relation_writer (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ≥0) :
    writer E a ω t (.inl (i, j)) =
      signedWrite (E.observed.member a).β (nativePresence E a ω j t)
        (mindActivity (E.observed.path a t ω) i) (mindRelation (E.observed.path a t ω) i j)
        (nativeDrive E a ω i t - nativePrediction E a ω i t) (nativeGain E a ω t) := rfl

theorem native_relation_interval (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ k a (H : ℝ≥0), H ≤ (E.equations.window k).time ω →
      ∀ (i j : Fin (N a)) (s t : ℝ≥0), s ≤ t → t ≤ H →
      IntervalIntegrable (fun u : ℝ ↦ writer E a ω u.toNNReal (.inl (i, j))) volume s t ∧
      mindRelation (E.observed.path a t ω) i j - mindRelation (E.observed.path a s ω) i j =
        (∫ u in (s : ℝ)..(t : ℝ), writer E a ω u.toNNReal (.inl (i, j))) +
        (innovation E k a (.inl (i, j)) ω t - innovation E k a (.inl (i, j)) ω s) := by
  filter_upwards [GivenHistoryDynamics.coordinate_increment E, coordinate_dynamics E,
    A674GeneralNoise.floor_only_push E floor] with ω hi hd hp k a H hH i j s t hst ht
  refine ⟨(hd k a H hH (.inl (i, j))).1.mono_set ?_, ?_⟩
  · rw [uIcc_of_le (show (s : ℝ) ≤ t from hst), uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc s.coe_nonneg ht
  · have he := hi k a H hH (.inl (i, j)) s t hst ht
    simpa only [mindRelation, (hp a t).1 i j, (hp a s).1 i j, sub_self, add_zero] using he

theorem native_relation_lower (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ k a (H : ℝ≥0), H ≤ (E.equations.window k).time ω →
      ∀ (i j : Fin (N a)) (s t : ℝ≥0), s ≤ t → t ≤ H → ∀ δ b : ℝ,
      (∀ u ∈ Icc (s : ℝ) t, δ ≤ writer E a ω u.toNNReal (.inl (i, j))) →
      |innovation E k a (.inl (i, j)) ω t - innovation E k a (.inl (i, j)) ω s| ≤ b →
      δ * ((t : ℝ) - s) - b ≤
        mindRelation (E.observed.path a t ω) i j - mindRelation (E.observed.path a s ω) i j := by
  filter_upwards [native_relation_interval E floor] with ω he k a H hH i j s t hst ht δ b hd hn
  obtain ⟨hint, hinc⟩ := he k a H hH i j s t hst ht
  have hbound := intervalIntegral.integral_mono_on (show (s : ℝ) ≤ t from hst)
    (intervalIntegrable_const (c := δ)) hint hd
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hbound
  linarith [(abs_le.mp hn).1]

theorem native_relation_upper (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ k a (H : ℝ≥0), H ≤ (E.equations.window k).time ω →
      ∀ (i j : Fin (N a)) (s t : ℝ≥0), s ≤ t → t ≤ H → ∀ δ b : ℝ,
      (∀ u ∈ Icc (s : ℝ) t, writer E a ω u.toNNReal (.inl (i, j)) ≤ δ) →
      |innovation E k a (.inl (i, j)) ω t - innovation E k a (.inl (i, j)) ω s| ≤ b →
      mindRelation (E.observed.path a t ω) i j - mindRelation (E.observed.path a s ω) i j ≤
        δ * ((t : ℝ) - s) + b := by
  filter_upwards [native_relation_interval E floor] with ω he k a H hH i j s t hst ht δ b hd hn
  obtain ⟨hint, hinc⟩ := he k a H hH i j s t hst ht
  have hbound := intervalIntegral.integral_mono_on (show (s : ℝ) ≤ t from hst)
    hint (intervalIntegrable_const (c := δ)) hd
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hbound
  linarith [(abs_le.mp hn).2]

end
end MindFormal.CompanionAttention
