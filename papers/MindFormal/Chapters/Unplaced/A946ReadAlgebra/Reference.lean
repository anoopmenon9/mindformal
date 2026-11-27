/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindTag
import MindFormal.Equations.A946ReadAlgebra.Refresh
import MindFormal.Run.A946ReadAlgebra.Balance
set_option linter.style.header false

namespace MindFormal.A946ReadAlgebra
noncomputable section
open scoped BigOperators

/-- P2.2.1; L947. At every finite state count exactly the normalized targets
meeting a positive requirement, using every nonnegative complete support and
the positive pool floor. Activity is not counted by this theorem. -/
@[clause "P2.2" 1]
theorem result_P2_2_1_L947 {C : Type*} [Fintype C] (σ g need : ℝ) (J : C → ℝ)
    (hσ : 0 < σ) (hJ : ∀ i, 0 ≤ J i) (hn : 0 < need) :
    ((Finset.univ.filter fun i ↦ need ≤ normalizedTarget σ g J i).card : ℝ) *
      (need + g) < 1 := by
  classical
  exact SupportRead.supported_target_budget σ g need J hσ hJ hn _
    (fun i hi ↦ (Finset.mem_filter.mp hi).2)

/-- P2.2.2; L947. Complete corrected reference count, common entering
activity and zero unattended target. The supplied balanced visit spacing
is rho/(1-load). Both caps and every round are tested; the return branch
is affine only when the wait cap does not bind. Floors give a staircase;
at full load no visits and zero-target decay give count zero. Neither
native scheduling nor stochastic perpetual retention is asserted. -/
@[clause "P2.2" 2]
theorem result_P2_2_2_L947 {ν ρ att start need load : ℝ} (available : ℕ)
    (hν : 0 < ν) (hρ : 0 < ρ) (hl : load < 1)
    (hn : 0 < need) (ha : 0 ≤ att) (hs : need ≤ start) :
    refreshCount available ν ρ att start need load =
      min available ⌊min ((1-load)*returnQuota ν ρ att need)
        (1+(1-load)*waitQuota ν ρ start need)⌋₊ ∧
    (∀ N : ℕ, 0 < N → (N ≤ refreshCount available ν ρ att start need load ↔
      N ≤ available ∧ need ≤ periodicTrough ν ρ ((N:ℝ)*(ρ/(1-load))) 0 att ∧
        need ≤ initialWait ν (ρ/(1-load)) 0 start N)) ∧
    (∀ N : ℕ, 0 < N → (N ≤ refreshCount available ν ρ att start need load ↔
      N ≤ available ∧ ∀ k, need ≤ roundActivity
        (periodicTrough ν ρ ((N:ℝ)*(ρ/(1-load))) 0 att)
        (initialWait ν (ρ/(1-load)) 0 start N)
        (1/Real.exp (ν*((N:ℝ)*(ρ/(1-load))))) k)) ∧
    (∀ period pre, 0 < period →
      referenceActivity ν 0 (referenceActivity ν att pre ρ) (period-ρ) =
        periodicTrough ν ρ period 0 att +
          (pre-periodicTrough ν ρ period 0 att)/Real.exp (ν*period)) ∧
    (((1-load)*returnQuota ν ρ att need ≤ 1+(1-load)*waitQuota ν ρ start need) →
      refreshBound ν ρ att start need load = (1-load)*returnQuota ν ρ att need) ∧
    (∀ k : ℕ, (k:ℝ) ≤ refreshBound ν ρ att start need load →
      refreshBound ν ρ att start need load < k+1 →
      refreshCount available ν ρ att start need load = min available k) ∧
    refreshCount available ν ρ att start need 1 = 0 ∧
    ∃ t : ℝ, 0 ≤ t ∧ referenceActivity ν 0 start t < need := by
  refine ⟨?_, fun N hN ↦ refresh_caps_iff available hν hρ hl hN hn ha hs,
    fun N hN ↦ refresh_count_iff available hν hρ hl hN hn ha hs,
    fun period pre hp ↦ return_about_trough hν hp ρ 0 att pre,
    return_branch, fun k hlo hhi ↦ refresh_step available hl hlo hhi,
    full_load available ν ρ att start need, zero_target_eventually_lost hν hn⟩
  simp only [refreshCount, ite_eq_left hl, refreshBound]

end
end MindFormal.A946ReadAlgebra
