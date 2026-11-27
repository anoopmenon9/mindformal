/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1043LongRunAttention.Slope
set_option linter.style.header false

/-! Paper 2, long-run attention, (8)'s first half: one stage favouring `j`. Over a window from
`a` whose activity innovations stay within `δ` of slope `+νb` for `j` and `−νb` for every other
content, starting with every activity at most `M`: `j`'s activity is at least `b(1 − e^{−νu})
− 2δ`; every other activity is at most `[T⁺ − b + (M − T⁺ + b)e^{−νu}]₊ + 2δ`; and every activity
stays at most `max(M, T⁺ + b) + 2δ`, with `T⁺ = 1 − g`. Values, links, input and the attention
pulse all act inside the actual target; only its bounds `[0, T⁺)` are used. -/

namespace MindFormal.A1043LongRunAttention
noncomputable section
open Set
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The stage's slope sign: `+1` for the favoured content, `−1` for every other. -/
def stageSign {N : ℕ} (j i : Fin N) : ℝ := if i = j then 1 else -1

theorem reference_le_max {ν K x u : ℝ} (hν : 0 ≤ ν) (hu : 0 ≤ u) :
    referenceActivity ν K x u ≤ max x K := by
  unfold referenceActivity
  have he : Real.exp (-ν * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have he0 := Real.exp_pos (-ν * u)
  rcases le_total x K with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

/-- **One stage.** -/
theorem stage_bounds (G : PhysicalGlobalData N n T Λ) {a D b δ M : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hδ : 0 ≤ δ) (j : Fin N) (hM : ∀ i, mindActivity (G.state a) i ≤ M)
    (hξ : ∀ i, ∀ r ∈ Icc a (a + D), |G.driver r.toNNReal (.inr (.inl i)) -
      G.driver a.toNNReal (.inr (.inl i)) - stageSign j i * (G.data.activity.ν * b) * (r - a)| ≤ δ)
    {u : ℝ} (hu : u ∈ Icc 0 D) :
    b * (1 - Real.exp (-G.data.activity.ν * u)) - 2 * δ ≤ mindActivity (G.state (a + u)) j ∧
      (∀ i, i ≠ j → mindActivity (G.state (a + u)) i ≤
        max (1 - G.data.activity.g - b + (M - (1 - G.data.activity.g - b)) *
          Real.exp (-G.data.activity.ν * u)) 0 + 2 * δ) ∧
      ∀ i, mindActivity (G.state (a + u)) i ≤ max M (1 - G.data.activity.g + b) + 2 * δ := by
  set ν := G.data.activity.ν
  set Tp := 1 - G.data.activity.g
  have hν : 0 < ν := G.data.activity.ν_pos
  have hTp : 0 < Tp := (G.target_bounds j 0).1.trans_lt (G.target_bounds j 0).2
  have he0 := Real.exp_pos (-ν * u)
  have he1 : Real.exp (-ν * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
  have hwin (i : Fin N) := slope_window G i (a := a) (t := a + u)
    (c := stageSign j i * (ν * b)) ha (by linarith [hu.1]) hδ (fun r hr ↦ hξ i r
      ⟨hr.1, by linarith [hr.2, hu.2]⟩)
  have hx0 : ∀ i, 0 ≤ mindActivity (G.state a) i := fun i ↦ (G.realPath a).property.1 i
  have hsimp : a + u - a = u := by ring
  refine ⟨?_, fun i hi ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨hlow, -⟩ := hwin j
    have hs : stageSign j j = 1 := by simp [stageSign]
    have hc : stageSign j j * (ν * b) / ν = b := by
      rw [hs, one_mul]; field_simp
    have h := hlow (by rw [hs, one_mul]; exact mul_nonneg hν.le hb)
    rw [hc, hsimp] at h
    unfold referenceActivity at h
    have := mul_nonneg (hx0 j) he0.le
    nlinarith
  · obtain ⟨-, hup⟩ := hwin i
    have hs : stageSign j i = -1 := by simp [stageSign, hi]
    have hc : Tp + stageSign j i * (ν * b) / ν = Tp - b := by
      rw [hs]; field_simp; ring
    rw [hc, hsimp] at hup
    refine hup.trans (add_le_add (max_le_max ?_ le_rfl) le_rfl)
    unfold referenceActivity
    have := mul_le_mul_of_nonneg_right (sub_le_sub_right (hM i) (Tp - b)) he0.le
    linarith
  · obtain ⟨-, hup⟩ := hwin i
    rw [hsimp] at hup
    refine hup.trans (add_le_add (max_le ?_ ?_) le_rfl)
    · refine (reference_le_max hν.le hu.1).trans (max_le_max (hM i) ?_)
      have hνb : ν * b / ν = b := by field_simp
      by_cases h : i = j
      · have hs : stageSign j i = 1 := by simp [stageSign, h]
        rw [hs, one_mul, hνb]
      · have hs : stageSign j i = -1 := by simp [stageSign, h]
        rw [hs, neg_one_mul, neg_div, hνb]
        linarith
    · exact (le_max_right _ _).trans' (by linarith)

end
end MindFormal.A1043LongRunAttention
