/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Equations.Holding
set_option linter.style.header false

namespace MindFormal.A946ReadAlgebra
noncomputable section

def returnQuota (ν ρ att need : ℝ) : ℝ :=
  Real.log (1 + att / need * (Real.exp (ν * ρ) - 1)) / (ν * ρ)
def waitQuota (ν ρ start need : ℝ) : ℝ := Real.log (start / need) / (ν * ρ)
def refreshBound (ν ρ att start need load : ℝ) : ℝ :=
  min ((1 - load) * returnQuota ν ρ att need) (1 + (1 - load) * waitQuota ν ρ start need)
/-- Natural floor implements max(0, integer floor). At full load no visits
occur; the zero branch is justified by `zero_target_eventually_lost`. -/
def refreshCount (available : ℕ) (ν ρ att start need load : ℝ) : ℕ :=
  if load < 1 then min available ⌊refreshBound ν ρ att start need load⌋₊ else 0

theorem refresh_floor {ν ρ load : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) (hl : load < 1)
    (att start need : ℝ) :
    zeroFloorCount ν ρ (ρ / (1 - load)) att start need =
      ⌊refreshBound ν ρ att start need load⌋₊ := by
  have hd : 1 - load ≠ 0 := ne_of_gt (sub_pos.mpr hl)
  have hν' := ne_of_gt hν
  have hρ' := ne_of_gt hρ
  have he (a : ℝ) : a / (ν * (ρ / (1 - load))) = (1 - load) * (a / (ν * ρ)) := by
    field_simp
  simp only [zeroFloorCount, refreshBound, returnQuota, waitQuota, he]

/-- Corrected count includes both the common-start first wait and every
subsequent periodic trough. The complete zero/att targets and balanced
spacing are reference premises, not a native scheduling conclusion. -/
theorem refresh_count_iff {ν ρ att start need load : ℝ} {N : ℕ}
    (available : ℕ) (hν : 0 < ν) (hρ : 0 < ρ) (hl : load < 1)
    (hN : 0 < N) (hn : 0 < need) (ha : 0 ≤ att) (hs : need ≤ start) :
    N ≤ refreshCount available ν ρ att start need load ↔ N ≤ available ∧
      ∀ k, need ≤ roundActivity (periodicTrough ν ρ ((N : ℝ) * (ρ / (1 - load))) 0 att)
        (initialWait ν (ρ / (1 - load)) 0 start N)
        (1 / Real.exp (ν * ((N : ℝ) * (ρ / (1 - load))))) k := by
  have hΔ := div_pos hρ (sub_pos.mpr hl)
  rw [refreshCount, ite_eq_left hl, le_min_iff, ← refresh_floor hν hρ hl,
    ← supportedCount_zero]
  exact and_congr_right fun _ ↦ supportedCount_iff_all_rounds hν hρ hΔ hN hn ha hs

theorem refresh_caps_iff {ν ρ att start need load : ℝ} {N : ℕ}
    (available : ℕ) (hν : 0 < ν) (hρ : 0 < ρ) (hl : load < 1)
    (hN : 0 < N) (hn : 0 < need) (ha : 0 ≤ att) (hs : need ≤ start) :
    N ≤ refreshCount available ν ρ att start need load ↔ N ≤ available ∧
      need ≤ periodicTrough ν ρ ((N : ℝ) * (ρ / (1 - load))) 0 att ∧
      need ≤ initialWait ν (ρ / (1 - load)) 0 start N := by
  rw [refreshCount, ite_eq_left hl, le_min_iff, ← refresh_floor hν hρ hl,
    ← supportedCount_zero]
  exact and_congr_right fun _ ↦ supportedCount_iff hν hρ
    (div_pos hρ (sub_pos.mpr hl)) hN hn ha hs

theorem return_branch {ν ρ att start need load : ℝ}
    (h : (1 - load) * returnQuota ν ρ att need ≤ 1 + (1 - load) * waitQuota ν ρ start need) :
    refreshBound ν ρ att start need load = (1 - load) * returnQuota ν ρ att need :=
  min_eq_left h

/-- On a floor cell the count is constant: this is the integer staircase. -/
theorem refresh_step {ν ρ att start need load : ℝ} {k : ℕ} (available : ℕ)
    (hl : load < 1) (hlo : (k : ℝ) ≤ refreshBound ν ρ att start need load)
    (hhi : refreshBound ν ρ att start need load < k + 1) :
    refreshCount available ν ρ att start need load = min available k := by
  have hf : ⌊refreshBound ν ρ att start need load⌋₊ = k :=
    (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hlo)).mpr ⟨hlo, hhi⟩
  rw [refreshCount, ite_eq_left hl, hf]

theorem full_load (available : ℕ) (ν ρ att start need : ℝ) :
    refreshCount available ν ρ att start need 1 = 0 := by simp [refreshCount]

/-- Without visits the complete target is zero; finite positive initial
activity eventually falls below any positive requirement. -/
theorem zero_target_eventually_lost {ν start need : ℝ} (hν : 0 < ν)
    (hn : 0 < need) : ∃ t : ℝ, 0 ≤ t ∧ referenceActivity ν 0 start t < need := by
  have hlim : Filter.Tendsto (fun t : ℝ ↦ referenceActivity ν 0 start t)
      Filter.atTop (nhds 0) := by
    simpa [referenceActivity] using
      (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hν))))
  have he := (hlim.eventually (gt_mem_nhds hn)).and (Filter.eventually_ge_atTop 0)
  obtain ⟨t, ht, ht0⟩ := he.exists
  exact ⟨t, ht0, ht⟩

end
end MindFormal.A946ReadAlgebra
