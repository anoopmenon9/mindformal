/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionAttention.NativeClock
import MindFormal.Run.CompanionAttention.Tracking
import MindFormal.Equations.CompanionAttention.FirstSearchBounds

/-! Detection intervals are proved for the literal native V search.
Changing writers and the native IV pulse remain inside the full target. -/
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def nativeOutput (a : A) (ω : Ω) (i : Fin (N a)) (t : ℝ≥0) : ℝ :=
  (E.observed.member a).reads.output
    (physicalReadState i (physicalRetract (E.observed.path a t ω)))

def nativeActionGuard (a : A) (ω : Ω) (i : Fin (N a)) (t : ℝ≥0) : ℝ :=
  (E.observed.member a).reads.guards false (physicalRetract (E.observed.path a t ω)) i

theorem native_action_guard (a : A) (ω : Ω) (i : Fin (N a)) (t : ℝ≥0) :
    nativeActionGuard E a ω i t = if (E.observed.member a).reads.outputs i then
      nativeOutput E a ω i t - (E.observed.member a).reads.actionBar else -1 := rfl

theorem native_action_clock_guard (a : A) (H : ℝ≥0) (ω : Ω) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) H) (i : Fin (N a)) :
    residualGuard (E.observed.release a ω false)
        (fun u ↦ (E.observed.member a).reads.guards false
          ((retractPath (processPath (E.observed.continuous a) H ω)).IccExtend
            H.coe_nonneg u)) t i =
      min (nativeActionGuard E a ω i t.toNNReal) (t - E.observed.release a ω false) := by
  unfold residualGuard
  dsimp only
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem H.coe_nonneg _ ht]
  rfl

structure DetectionBudget (a : A) (H : ℝ≥0) (ω : Ω) (i : Fin (N a))
    (K z e₀ dT b : ℝ) : Prop where
  free : E.observed.release a ω false = 0
  enabled : (E.observed.member a).reads.outputs i = true
  target_nonnegative : 0 ≤ K
  initial_error_nonnegative : 0 ≤ e₀
  target_error_nonnegative : 0 ≤ dT
  noise_nonnegative : 0 ≤ b
  start : |mindActivity (E.observed.path a 0 ω) i - z| ≤ e₀
  targets : ∀ t ∈ Icc (0 : ℝ) H,
    |GivenCompleteHistory.target E.observed a t.toNNReal ω i - K| ≤ dT
  noise : ∀ t ∈ Icc (0 : ℝ) H,
    |CountableScopeRepair.CompleteProjection.coordinateInnovation E a
      (.inr (.inl i)) t.toNNReal ω| ≤ b
  output : ∀ t ∈ Icc (0 : ℝ) H,
    nativeOutput E a ω i t.toNNReal = mindActivity (E.observed.path a t.toNNReal ω) i
  below : z < (E.observed.member a).reads.actionBar - (e₀ + 4 * b + dT)
  above : (E.observed.member a).reads.actionBar + (e₀ + 4 * b + dT) < K
  horizon : referenceLatency (E.observed.member a).activity.ν K z
    ((E.observed.member a).reads.actionBar + (e₀ + 4 * b + dT)) ≤ H
  rivals : ∀ t ∈ Icc (0 : ℝ)
    (referenceLatency (E.observed.member a).activity.ν K z
      ((E.observed.member a).reads.actionBar + (e₀ + 4 * b + dT))),
    ∀ j, j ≠ i → nativeActionGuard E a ω j t.toNNReal < 0

theorem native_detection_interval (a : A) (H : ℝ≥0) (i : Fin (N a))
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∀ K z e₀ dT b, DetectionBudget E a H ω i K z e₀ dT b →
      ∃ t ∈ Icc
        (referenceLatency (E.observed.member a).activity.ν K z
          ((E.observed.member a).reads.actionBar - (e₀ + 4 * b + dT)))
        (referenceLatency (E.observed.member a).activity.ν K z
          ((E.observed.member a).reads.actionBar + (e₀ + 4 * b + dT))),
        ((nativeClock E a H ω false).search 0).event = some (t, i) := by
  filter_upwards [native_reference_error E a i H hlo hup]
    with ω herr K z e₀ dT b C
  let err := e₀ + 4 * b + dT
  let w := (E.observed.member a).reads.actionBar
  let ν := (E.observed.member a).activity.ν
  let lo := referenceLatency ν K z (w - err)
  let hi := referenceLatency ν K z (w + err)
  have he0 : 0 ≤ err := by
    dsimp [err]
    linarith [C.initial_error_nonnegative, C.target_error_nonnegative, C.noise_nonnegative]
  have hν := (E.observed.member a).activity.ν_pos
  have hz : z < w + err := by linarith [C.below]
  have hhi : 0 < hi := reference_hit_pos hν hz C.above
  have hlowK : w - err < K := by linarith [C.above]
  have herror := herr K z e₀ dT b C.target_nonnegative C.initial_error_nonnegative
    C.target_error_nonnegative C.noise_nonnegative C.start C.targets C.noise
  let S := nativeClock E a H ω false
  have hr : S.release 0 = 0 := S.initial_release
  have hhigh : 0 ≤ residualGuard (E.observed.release a ω false)
      (fun u ↦ (E.observed.member a).reads.guards false
        ((retractPath (processPath (E.observed.continuous a) H ω)).IccExtend
          H.coe_nonneg u)) hi i := by
    rw [native_action_clock_guard E a H ω hi ⟨hhi.le, C.horizon⟩,
      native_action_guard, C.enabled, ite_eq_left rfl, C.output hi ⟨hhi.le, C.horizon⟩, C.free]
    have hx := (abs_le.mp (herror hi ⟨hhi.le, C.horizon⟩)).1
    have hh := reference_hit_level hν hz C.above
    change referenceActivity ν K z hi = w + err at hh
    rw [hh] at hx
    exact le_min (by linarith) (by simpa using hhi.le)
  obtain ⟨t, ht, he⟩ := search_selects_by (S.search 0) i
    (by rw [hr]; exact hhi.le) C.horizon hhigh (by
      intro t ht j hj
      have ht' : t ∈ Icc (0 : ℝ) hi := by simpa only [hr] using ht
      rw [native_action_clock_guard E a H ω t ⟨ht'.1, ht'.2.trans C.horizon⟩]
      exact (min_le_left _ _).trans_lt (C.rivals t ht' j hj))
  have ht0 : 0 ≤ t := by simpa only [hr] using ht.1
  have htH : t ≤ H := ht.2.trans C.horizon
  have htl : lo ≤ t := by
    by_contra! h
    have hx := (abs_le.mp (herror t ⟨ht0, htH⟩)).2
    have hb := reference_before_hit hν C.below hlowK h
    have hq := ((S.search 0).attained t i he).2.2
    rw [native_action_clock_guard E a H ω t ⟨ht0, htH⟩,
      native_action_guard, C.enabled, ite_eq_left rfl, C.output t ⟨ht0, htH⟩] at hq
    have hq' := (le_min_iff.mp hq).1
    change mindActivity (E.observed.path a t.toNNReal ω) i - w ≥ 0 at hq'
    linarith
  exact ⟨t, ⟨htl, ht.2⟩, he⟩

/-- A measured latency is the time of the first literal native V act.
The second-moment premise in the statistical consumer controls its tail. -/
def NativeLatencyRead (a : A) (RT : Ω → ℝ) : Prop :=
  ∀ H ω t i, ((nativeClock E a H ω false).search 0).event = some (t, i) → RT ω = t

end
end MindFormal.CompanionAttention
