import MindFormal.Example.SharedNoiseOptimizer.Invariants
set_option linter.style.header false

namespace MindFormal.SharedNoiseOptimizer
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

/-- 03.19 OC18: every guard is nonpositive at the first attained native
hit from a strictly unqualified preparation. Continuity and the earliest-hit
rule include the winning threshold, all rivals and the terminal endpoint. -/
theorem guard_nonpos_first {N : ℕ} {g v : ℝ → Fin N → ℝ} {H p : ℝ}
    (S : NativeSchedule g v H p) (h₀ : ∀ i, g 0 i < 0) {t : ℝ} {i : Fin N}
    (he : (S.search 0).event = some (t, i)) : ∀ j, g t j ≤ 0 := by
  have ht := (S.search 0).attained t i he
  rw [S.initial_release] at ht
  intro j
  by_contra hn
  have hp : 0 < g t j := lt_of_not_ge hn
  have hc : ContinuousOn (fun s ↦ g s j) (Icc 0 t) := by
    have h := (S.search 0).continuous_guard j
    rw [S.initial_release] at h
    exact h.mono (Icc_subset_Icc le_rfl ht.2.1)
  obtain ⟨s, hs, hsg⟩ := intermediate_value_Icc ht.1 hc
    (show g t j / 2 ∈ Icc (g 0 j) (g t j) from ⟨by linarith [h₀ j], by linarith⟩)
  have hst : s < t := lt_of_le_of_ne hs.2 (by intro h; rw [h] at hsg; linarith)
  have hneg := (S.search 0).earliest t i he s
    (by rw [S.initial_release]; exact hs.1) hst j
  linarith

/-- 03.19 OC18: every event of a native schedule follows its first
event. This uses actual refractory chronology, including a possible endpoint. -/
theorem first_event_le {N : ℕ} {g v : ℝ → Fin N → ℝ} {H p : ℝ}
    (S : NativeSchedule g v H p) {t s : ℝ} {i j : Fin N} {k : ℕ}
    (he : (S.search 0).event = some (t, i)) (hk : (S.search k).event = some (s, j)) :
    t ≤ s := by
  by_cases hz : k = 0
  · subst k
    exact le_of_eq (congrArg Prod.fst (Option.some.inj (he.symm.trans hk)))
  · have hsep := native_event_separated S (Nat.pos_of_ne_zero hz) he hk
    linarith [S.positive_pause]

/-- 03.19 OC18: no native focus occurs up to and including the actual
first action of the constructed family. A focus would give a strictly
positive action guard, contradicting earliest qualification or continuity at
the first hit. No focus schedule or state symmetry is assumed. -/
theorem focus_after_action (P : Parameters) {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (H t : ℝ) (i : Fin 2)
    (he : (((global P G hG ω).native H false).search 0).event = some (t, i)) :
    ∀ k s j, (((global P G hG ω).native H true).search k).event = some (s, j) → t < s := by
  have hnonpos := guard_nonpos_first ((global P G hG ω).native H false)
    (global_initial_guard P G hG ω) he
  intro k s j hf
  have hat := (((global P G hG ω).native H true).search k).attained s j hf
  have hs₀ : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg k)
    ((global P G hG ω).native H true).positive_pause.le).trans
      (native_event_time_lower _ k s j hf)
  have hq := focus_implies_action P ((global P G hG ω).realPath s) j hat.2.2
  by_contra hn
  rcases lt_or_eq_of_le (le_of_not_gt hn) with hst | rfl
  · have hneg := (((global P G hG ω).native H false).search 0).earliest t i he s
      (by rw [((global P G hG ω).native H false).initial_release]; exact hs₀) hst j
    exact (not_lt_of_gt hq) hneg
  · exact (not_lt_of_ge (hnonpos j)) hq

end
end MindFormal.SharedNoiseOptimizer
