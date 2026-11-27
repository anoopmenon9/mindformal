/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Example.A1608PoolSharpness.Primitives
import MindFormal.Run.NativeHeldFocus

set_option linter.style.header false

namespace MindFormal.A1608PoolSharpness
noncomputable section

open Set MeasureTheory

def runData {N : ℕ} (P : PageFamily.Parameters N) (u : Fin N → ℝ) (hu : 0 ≤ u) :=
  (admittedConstantData (mind P) (admission P) (constantNoise P) (ground N)
    (ground_complete N) (constantWorld P u hu) (zeroStart N)).toPhysicalBrownianData

/-- At the physical zero start both native guards are strictly negative.
The entering schedules give no event at onset, so the assembled input uses
the constant world read with zero pulse, residue and incoming relations. -/
theorem initial_snapshot {N : ℕ} {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g) (hg1 : g < 1)
    (u : Fin N → ℝ) (hu : 0 ≤ u) :
    ∀ᵐ ω ∂(ground N).μ,
      let R := (runData (page N σ g hσ hg hg1) u hu).globalData ω
      R.state 0 = 0 ∧ R.input 0 = u ∧
      (∀ c i, R.reads.guards c (R.realPath 0) i < 0) ∧
      (∀ c k, ((R.native 0 c).search k).event = none) ∧ R.pulse 0 = 0 ∧ R.J 0 = u := by
  let P := page N σ g hσ hg hg1
  let S := runData P u hu
  filter_upwards [physicalBrownian_global_identification S] with ω hω
  let R := S.globalData ω
  have hstate : R.state 0 = 0 := physicalGlobal_state_zero R
  have hpath : R.realPath 0 = PageFamily.zeroState := Subtype.ext hstate
  have hguard (c : Bool) (i : Fin N) : R.reads.guards c (R.realPath 0) i < 0 := by
    rw [hpath]
    cases c
    · change PageFamily.score 1 ((0 : ℝ), (0 : PageFamily.Values)) - 1 < 0
      norm_num [PageFamily.score]
    · change min ((0 : ℝ) - 1)
        (PageFamily.score 1 ((0 : ℝ), (0 : PageFamily.Values)) - 1) < 0
      exact (min_le_left _ _).trans_lt (by norm_num)
  have hblank (c : Bool) : ∀ k, ((R.native 0 c).search k).event = none := by
    apply native_schedule_quiet (R.native 0 c)
    intro t ht _ i
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst t
    exact hguard c i
  have hpulse : R.pulse 0 = 0 := by
    change nativeFocusPulse (R.native 0 true) 0 = 0
    rw [native_schedule_quiet_pulse _ (hblank true)]
    funext i
    simp [heldMode]
  have hinput : R.input 0 = u := by
    unfold PhysicalGlobalData.input
    rw [hω.2.1]
    rfl
  refine ⟨hstate, hinput, hguard, hblank, hpulse, ?_⟩
  change R.J 0 = u
  rw [PhysicalGlobalData.J, hinput, hpulse, hstate]
  funext i
  change max (u i + P.a * 0 + P.a * 0 + ∑ _ : Fin N, (0 : ℝ) * 0) 0 = u i
  simp only [mul_zero, add_zero, Finset.sum_const_zero]
  exact max_eq_left (hu i)

/-- Constant sensory support on the chosen set and zero elsewhere. -/
def selectedInput {N : ℕ} (selected : Finset (Fin N)) (amount : ℝ) : Fin N → ℝ :=
  fun i ↦ if i ∈ selected then amount else 0

theorem selectedInput_nonnegative {N : ℕ} (selected : Finset (Fin N)) {amount : ℝ}
    (hamount : 0 ≤ amount) : 0 ≤ selectedInput selected amount := by
  intro i
  by_cases hi : i ∈ selected <;> simp [selectedInput, hi, hamount]

/-- The exact common pool and every settling level for the chosen supports.
The proof sums over the full carrier, including the support of the read coordinate. -/
theorem selected_pool {N nTest : ℕ} (selected : Finset (Fin N)) (hcard : selected.card = nTest)
    {σ g need : ℝ} (hσ : 0 < σ) (hg : 0 < g) (hneed : 0 < need)
    (hbudget : (nTest : ℝ) * (need + g) < 1) :
    let s := need + g
    let u := selectedInput selected (σ * s / (1 - (nTest : ℝ) * s))
    pool σ u = σ / (1 - (nTest : ℝ) * s) ∧
    (∀ i ∈ selected, u i / pool σ u = s) ∧
    (∀ i, normalizedTarget σ g u i = if i ∈ selected then need else 0) ∧
    (Finset.univ.filter fun i ↦ need ≤ normalizedTarget σ g u i) = selected ∧
    (Finset.univ.filter fun i ↦ need ≤ normalizedTarget σ g u i).card = nTest := by
  intro s u
  let deficit : ℝ := 1 - (nTest : ℝ) * s
  have hd : 0 < deficit := sub_pos.mpr hbudget
  have hsum : ∑ i, u i = (nTest : ℝ) * (σ * s / deficit) := by
    change ∑ i : Fin N, (if i ∈ selected then σ * s / deficit else 0) = _
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hcard, nsmul_eq_mul]
  have hpool : pool σ u = σ / deficit := by
    rw [pool, hsum]
    field_simp [hd.ne']
    dsimp [deficit]
    ring
  have hshare (i : Fin N) (hi : i ∈ selected) : u i / pool σ u = s := by
    rw [hpool]
    change (if i ∈ selected then σ * s / deficit else 0) / (σ / deficit) = s
    rw [ite_eq_left hi]
    field_simp [hd.ne', hσ.ne']
  have htarget (i : Fin N) : normalizedTarget σ g u i = if i ∈ selected then need else 0 := by
    unfold normalizedTarget
    by_cases hi : i ∈ selected
    · rw [ite_eq_left hi, hshare i hi]
      have h : s - g = need := add_sub_cancel_right need g
      rw [h, max_eq_left hneed.le]
    · have hz : u i = 0 := ite_eq_right hi
      rw [ite_eq_right hi, hz, zero_div, zero_sub, max_eq_right (neg_nonpos.mpr hg.le)]
  have hfilter : (Finset.univ.filter fun i ↦ need ≤ normalizedTarget σ g u i) = selected := by
    ext i
    by_cases hi : i ∈ selected <;> simp [htarget, hi, hneed.not_ge]
  exact ⟨hpool, hshare, htarget, hfilter, hfilter ▸ hcard⟩

end
end MindFormal.A1608PoolSharpness
