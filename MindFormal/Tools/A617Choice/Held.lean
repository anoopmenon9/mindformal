import Mathlib

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open Set

def held (ν T t : ℝ) : ℝ := T * (1 - Real.exp (-ν * t))

theorem held_zero (ν T : ℝ) : held ν T 0 = 0 := by simp [held]

theorem held_continuous (ν T : ℝ) : Continuous (held ν T) := by unfold held; fun_prop

theorem held_monotone {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 ≤ T) : Monotone (held ν T) := by
  intro s t hst
  apply mul_le_mul_of_nonneg_left _ hT
  have he := Real.exp_le_exp.mpr (show - ν * t ≤ -ν * s by nlinarith)
  linarith

theorem held_nonneg {ν T t : ℝ} (hν : 0 ≤ ν) (hT : 0 ≤ T) (ht : 0 ≤ t) :
    0 ≤ held ν T t := by
  simpa only [held_zero] using held_monotone hν hT ht

/-- A raised requirement strictly inside the deadline has a strictly
interior crossing. This is deterministic reference algebra only. -/
theorem held_crossing {ν T b H : ℝ} (hH : 0 ≤ H) (hb : 0 < b)
    (hd : b < held ν T H) : ∃ t ∈ Ioo 0 H, held ν T t = b := by
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hH (held_continuous ν T).continuousOn
    (show b ∈ Icc (held ν T 0) (held ν T H) by simpa only [held_zero] using ⟨hb.le, hd.le⟩)
  refine ⟨t, ⟨?_, ?_⟩, he⟩
  · by_contra hn
    have hz : t = 0 := le_antisymm (le_of_not_gt hn) ht.1
    rw [hz, held_zero] at he
    linarith
  · by_contra hn
    have hz : t = H := le_antisymm ht.2 (le_of_not_gt hn)
    rw [hz] at he
    linarith

theorem held_pair {ν Ti Tj bi bj e t : ℝ} (hi : 0 < Ti)
    (hit : held ν Ti t = bi + e)
    (pair : (bi + e) * Tj < (bj - e) * Ti) : held ν Tj t < bj - e := by
  apply (mul_lt_mul_iff_left₀ hi).mp
  calc
    held ν Tj t * Ti = Tj * held ν Ti t := by unfold held; ring
    _ = Tj * (bi + e) := by rw [hit]
    _ < (bj - e) * Ti := by nlinarith [pair]

theorem held_outer_pair {ν Ti Tj bi bj e t : ℝ} (hi : 0 ≤ Ti) (hj : 0 ≤ Tj)
    (own : bi - e ≤ held ν Ti t) (rival : held ν Tj t ≤ bj + e) :
    (bi - e) * Tj ≤ (bj + e) * Ti := by
  have hw := mul_le_mul_of_nonneg_right own hj
  have hr := mul_le_mul_of_nonneg_right rival hi
  have he : held ν Ti t * Tj = held ν Tj t * Ti := by unfold held; ring
  linarith

end
end MindFormal.A617Choice
