import MindFormal.Example.A617PaperConsumers.FormationSmallReadActivity

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem pool_pair_lower (J : Fin 6 → ℝ) (hn : ∀ k, 0 ≤ J k) (i : Fin 2) :
    1 + J (letter i) + J (letter (other i)) ≤ pool 1 J := by
  have hpair := pair_letter_sum J i
  rw [pool_six]
  linarith only [hpair, hn 2, hn 3, hn 4, hn 5]

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

theorem small_unoffered_load (hs : stage ≠ 1) (j : Fin w.1.val) {t : ℝ}
    (ht : t ∈ Icc (aperture j.val) (aperture j.val + 3 / 10)) :
    (G).J t (letter (other (w.2 j))) ≤ 5717 / 50000 := by
  have hab := aperture_bounds w j
  have htq : t ∈ Icc ready (horizon : ℝ) := ⟨hab.1.trans ht.1, ht.2.trans hab.2⟩
  have R := small_complete_query Q hs htq
  have hh := (small_loads Q (by norm_num [ready]) htq.1 htq.2 R
    ⟨htq.1, le_rfl⟩ (letter (other (w.2 j))) (other (w.2 j)).isLt).1
  rw [aperture_input Q j ht, ite_eq_right (other_ne _)] at hh
  linarith only [hh, R.total t ⟨htq.1, le_rfl⟩]

theorem small_unoffered_target_coarse (hs : stage ≠ 1) (j : Fin w.1.val) {t : ℝ}
    (ht : t ∈ Icc (aperture j.val) (aperture j.val + 3 / 10)) :
    (G).target (letter (other (w.2 j))) t ≤ 3 / 1000 := by
  have hJ := small_unoffered_load Q hs j ht
  have hn : ∀ k, 0 ≤ (G).J t k := fun k ↦ (G).data.transform.nonneg _
  have hp : 1 + (G).J t (letter (other (w.2 j))) ≤ pool 1 ((G).J t) := by
    unfold pool
    linarith only [Finset.single_le_sum (fun k _ ↦ hn k)
      (Finset.mem_univ (letter (other (w.2 j))))]
  have hc := physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
  change normalizedTarget (G).data.activity.σ (G).data.activity.g ((G).J t) _ ≤ _
  rw [hc.2.1, hc.2.2.1]
  apply (full_target_le ((G).J t) (by norm_num) hn (by norm_num) _).mpr
  linarith only [hJ, hp]

theorem small_unoffered_coarse (hs : stage ≠ 1) (j : Fin w.1.val) {t : ℝ}
    (ht : t ∈ Icc (aperture j.val) (aperture j.val + 3 / 10)) :
    (G).x t (letter (other (w.2 j))) ≤ 4 / 1000 := by
  have hh := small_aperture_upper Q hs j (other (w.2 j)) ht
    (by norm_num : (0 : ℝ) ≤ 3 / 1000)
    (fun s hs' ↦ small_unoffered_target_coarse Q hs j ⟨hs'.1.le, hs'.2.trans ht.2⟩)
  linarith only [hh]

theorem small_unoffered_target_zero (hs : stage ≠ 1) (j : Fin w.1.val) {t : ℝ}
    (ht : t ∈ Icc (aperture j.val) (aperture j.val + 3 / 10)) :
    (G).target (letter (other (w.2 j))) t = 0 := by
  have hJ := small_unoffered_load Q hs j ht
  have ho := small_offered_load Q hs j ht (small_unoffered_coarse Q hs j ht)
  have hn : ∀ k, 0 ≤ (G).J t k := fun k ↦ (G).data.transform.nonneg _
  have hp := pool_pair_lower ((G).J t) hn (w.2 j)
  have hc := physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
  apply le_antisymm ?_ ((G).target_bounds _ _).1
  change normalizedTarget (G).data.activity.σ (G).data.activity.g ((G).J t) _ ≤ _
  rw [hc.2.1, hc.2.2.1]
  apply (full_target_le ((G).J t) (by norm_num) hn le_rfl _).mpr
  norm_num [innovationAllowance, deliveryAmplitude] at ho
  linarith only [hJ, ho, hp]

theorem small_unoffered_activity (hs : stage ≠ 1) (j : Fin w.1.val) {t : ℝ}
    (ht : t ∈ Icc (aperture j.val) (aperture j.val + 3 / 10)) :
    (G).x t (letter (other (w.2 j))) ≤ 1 / 10 ^ 9 := by
  have hh := small_aperture_upper Q hs j (other (w.2 j)) ht le_rfl
    (fun s hs' ↦ (small_unoffered_target_zero Q hs j ⟨hs'.1.le, hs'.2.trans ht.2⟩).le)
  simpa only [zero_add] using hh

theorem small_unoffered_pulse (hs : stage ≠ 1) (j : Fin w.1.val) {t : ℝ}
    (ht : t ∈ Icc (aperture j.val) (aperture j.val + 3 / 10)) :
    (G).pulse t (letter (other (w.2 j))) = 0 := by
  have hab := aperture_bounds w j
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨(by norm_num [ready] : (0 : ℝ) ≤ ready).trans (hab.1.trans ht.1), ht.2.trans hab.2⟩
  apply actual_focus_recent_excluded G htH
  intro s hsw
  have hpa : (G).pause true = 1 / 5 := by
    change (mind deliveryAmplitude fixedNoise).pause true = _
    norm_num [mind, RationalMind.toInstance, base]
  rw [hpa] at hsw
  have hlow : aperture j.val - 1 / 5 ≤ s := by
    have hh := (le_max_right (0 : ℝ) (t - 1 / 5)).trans hsw.1
    linarith only [hh, ht.1]
  have hα : (G).reads.awarenessBar = (1 / 20 : ℝ) := by
    change (mind deliveryAmplitude fixedNoise).reads.awarenessBar = _
    norm_num [mind, RationalMind.toInstance, base]
  rw [hα]
  by_cases hbefore : s ≤ aperture j.val
  · exact (small_before_aperture Q hs j ⟨hlow, hbefore⟩
      (letter (other (w.2 j))) (other (w.2 j)).isLt).trans_lt (by norm_num)
  · exact (small_unoffered_activity Q hs j
      ⟨(not_le.mp hbefore).le, hsw.2.trans ht.2⟩).trans_lt (by norm_num)

end
end MindFormal.A617PaperConsumers.Formation
