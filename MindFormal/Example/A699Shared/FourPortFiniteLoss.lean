import MindFormal.Example.A699Shared.FourPortPools
set_option linter.style.header false

namespace MindFormal.A699Shared.FourPort
noncomputable section
open AstraCarried Filter Topology
open scoped BigOperators

theorem heldSurplus_continuous_bank {N : ℕ} (U a : Fin N → ℝ) (i : Fin N) :
    Continuous (fun W : RelationBank N ↦ heldSurplus W U a i) := by
  have hp (W : RelationBank N) :
      pool (17/1000) (fun j ↦ max (U j + ∑ k, W (j,k)*a k) 0) ≠ 0 :=
    (pool_pos _ _ (by norm_num) (fun _ ↦ le_max_right _ _)).ne'
  unfold heldSurplus
  apply Continuous.sub _ continuous_const
  apply Continuous.div _ _ hp
  · fun_prop
  · unfold pool
    fun_prop

/-- The loss and parent-read margins occur at a finite positive dose.
Only the exact full-writer limit and continuity are used; no infinite
training episode or limiting bank is installed as the native entrance. -/
theorem finite_coarse_loss (P : Parameters) :
    ∃ t : ℝ, 3 < t ∧ ∀ j : Fin 4,
      0 < heldSurplus (coarseAfterFine P t) (readInput j) (cue j) (parent j) ∧
      ∀ i ∈ labels, i ≠ parent j →
        heldSurplus (coarseAfterFine P t) (readInput j) (cue j) i < 0 := by
  have hlim (j : Fin 4) (i : Fin 10) :
      Tendsto (fun t ↦ heldSurplus (coarseAfterFine P t) (readInput j) (cue j) i)
        atTop (𝓝 (heldSurplus longBank (readInput j) (cue j) i)) :=
    (heldSurplus_continuous_bank (readInput j) (cue j) i).continuousAt.tendsto.comp
      (coarseAfterFine_limit P)
  have hev : ∀ᶠ t in atTop, ∀ j : Fin 4,
      0 < heldSurplus (coarseAfterFine P t) (readInput j) (cue j) (parent j) ∧
      ∀ i ∈ labels, i ≠ parent j →
        heldSurplus (coarseAfterFine P t) (readInput j) (cue j) i < 0 := by
    apply Filter.eventually_all.mpr
    intro j
    have hg := (hlim j (parent j)).eventually (eventually_gt_nhds (show
        0 < heldSurplus longBank (readInput j) (cue j) (parent j) by
      rw [(long_pool_margins j).2.1]
      norm_num))
    have hb : ∀ᶠ t in atTop, ∀ i : Fin 10, i ∈ labels → i ≠ parent j →
        heldSurplus (coarseAfterFine P t) (readInput j) (cue j) i < 0 := by
      apply Filter.eventually_all.mpr
      intro i
      by_cases hi : i ∈ labels ∧ i ≠ parent j
      · have hn : heldSurplus longBank (readInput j) (cue j) i < 0 := by
          by_cases hf : i = fine j
          · rw [hf, (long_pool_margins j).1]
            norm_num
          · rw [(long_pool_margins j).2.2 i hi.1 hf hi.2]
            norm_num
        filter_upwards [(hlim j i).eventually (eventually_lt_nhds hn)] with t ht _ _
        exact ht
      · exact Filter.Eventually.of_forall fun t h₁ h₂ ↦ False.elim (hi ⟨h₁,h₂⟩)
    filter_upwards [hg,hb] with t ht hb
    exact ⟨ht,hb⟩
  obtain ⟨t, ht, hm⟩ := ((eventually_gt_atTop (3 : ℝ)).and hev).exists
  exact ⟨t,ht,hm⟩

end
end MindFormal.A699Shared.FourPort
