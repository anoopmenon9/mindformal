/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1029AttentionTiming.Pool
set_option linter.style.header false

/-! Paper 2, attention timing, §4's second corner, pathwise: two contents with ordered targets,
ordered entering activities and identical activity innovation increments keep their activity
order; with equal targets, equal entering activities and a common innovation the two reflected
activity paths coincide. -/

namespace MindFormal.A1029AttentionTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The activity order is kept under ordered targets and identical innovation increments. -/
theorem no_overtake_target (G : PhysicalGlobalData N n T Λ) {i j : Fin N} {a t₁ : ℝ} (ha : 0 ≤ a)
    (hT : ∀ s ∈ Icc a t₁, G.target j s ≤ G.target i s)
    (hx : mindActivity (G.state a) j ≤ mindActivity (G.state a) i)
    (hξ : ∀ s ∈ Icc a t₁,
      G.driver s.toNNReal (.inr (.inl j)) - G.driver a.toNNReal (.inr (.inl j)) =
        G.driver s.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))) :
    ∀ s ∈ Icc a t₁, mindActivity (G.state s) j ≤ mindActivity (G.state s) i := by
  intro s hs
  set ν := G.data.activity.ν
  have hν : 0 < ν := G.data.activity.ν_pos
  set x : Fin N → ℝ → ℝ := fun k r ↦ mindActivity (G.state r) k
  have hxc (k : Fin N) : Continuous (x k) := (continuous_apply _).comp G.state.continuous
  have hxnn (k : Fin N) (r : ℝ) : 0 ≤ x k r := (G.realPath r).property.1 k
  let w : ℝ → ℝ := fun r ↦ x j r - x i r
  let D : ℝ → ℝ := fun r ↦ ν * (G.target j r - G.target i r - w r)
  have hTi (k : Fin N) (p q : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) :
      IntervalIntegrable (G.target k) volume p q :=
    (G.target_integrable k (hp.trans hpq)).mono_set (by
      rw [uIcc_of_le hpq, uIcc_of_le (hp.trans hpq)]; exact Icc_subset_Icc hp le_rfl)
  have hDint (p q : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) : IntervalIntegrable D volume p q :=
    (((hTi j p q hp hpq).sub (hTi i p q hp hpq)).sub
      (((hxc j).sub (hxc i)).intervalIntegrable p q)).const_mul ν
  have hw := barrier_upper_le (b := 0) hs.1 w D (fun _ ↦ 0) (fun _ ↦ 0)
    (((hxc j).sub (hxc i)).continuousOn) (hDint a s ha hs.1) intervalIntegrable_const
    (fun _ _ ↦ le_refl (0 : ℝ)) (fun _ _ ↦ by simp)
    (fun a' ha' hpos ↦ by
      have ha0 : 0 ≤ a' := ha.trans ha'.1
      have hj := G.activity_increment j ha0 ha'.2
      have hi := G.activity_increment i ha0 ha'.2
      have hflat : G.realPush a' j = G.realPush s j :=
        push_flat G j ha0 ha'.2 fun r hr ↦ by
          have := hpos r hr; have := hxnn i r; simp only [w] at *; linarith
      have hmono : G.realPush a' i ≤ G.realPush s i :=
        (physicalGlobal_reflection_field G i).2.2.1 (mem_Ici.mpr ha0)
          (mem_Ici.mpr (ha0.trans ha'.2)) ha'.2
      have hnoise : G.driver s.toNNReal (.inr (.inl j)) - G.driver a'.toNNReal (.inr (.inl j)) =
          G.driver s.toNNReal (.inr (.inl i)) - G.driver a'.toNNReal (.inr (.inl i)) := by
        have h1 := hξ s hs
        have h2 := hξ a' ⟨ha'.1, ha'.2.trans hs.2⟩
        linarith
      have hint : (∫ r in a'..s, D r) = (∫ r in a'..s, ν * (G.target j r - x j r)) -
          ∫ r in a'..s, ν * (G.target i r - x i r) := by
        rw [← intervalIntegral.integral_sub]
        · congr 1; funext r; simp only [D, w]; ring
        · exact ((hTi j a' s ha0 ha'.2).sub ((hxc j).intervalIntegrable _ _)).const_mul ν
        · exact ((hTi i a' s ha0 ha'.2).sub ((hxc i).intervalIntegrable _ _)).const_mul ν
      change x j s - x i s - (x j a' - x i a') ≤ (∫ r in a'..s, D r) + (0 - 0)
      change x j s - x j a' = _ at hj
      change x i s - x i a' = _ at hi
      rw [hint]
      linarith)
    (fun r hr hpos ↦ by
      have hT := hT r ⟨hr.1, hr.2.trans hs.2⟩
      simp only [D]
      nlinarith)
    (by simp only [w]; linarith)
  simp only [intervalIntegral.integral_zero, mul_zero, add_zero] at hw
  simp only [w] at hw
  linarith

/-- Equal targets, equal entering activities and identical innovation increments give identical
activity paths. -/
theorem equal_paths (G : PhysicalGlobalData N n T Λ) {i j : Fin N} {t₁ : ℝ}
    (hT : ∀ s ∈ Icc 0 t₁, G.target j s = G.target i s)
    (hx : mindActivity (G.state 0) j = mindActivity (G.state 0) i)
    (hξ : ∀ s ∈ Icc 0 t₁, G.driver s.toNNReal (.inr (.inl j)) =
      G.driver s.toNNReal (.inr (.inl i))) :
    ∀ s ∈ Icc 0 t₁, mindActivity (G.state s) j = mindActivity (G.state s) i := by
  have hξ' : ∀ s ∈ Icc 0 t₁, G.driver s.toNNReal (.inr (.inl j)) -
      G.driver (0 : ℝ).toNNReal (.inr (.inl j)) =
        G.driver s.toNNReal (.inr (.inl i)) - G.driver (0 : ℝ).toNNReal (.inr (.inl i)) := by
    intro s hs
    rw [hξ s hs, Real.toNNReal_zero, G.driver_zero]
    rfl
  intro s hs
  exact le_antisymm
    (no_overtake_target G le_rfl (fun r hr ↦ (hT r hr).le) hx.le hξ' s hs)
    (no_overtake_target G le_rfl (fun r hr ↦ (hT r hr).ge) hx.ge
      (fun r hr ↦ (hξ' r hr).symm) s hs)

end
end MindFormal.A1029AttentionTiming
