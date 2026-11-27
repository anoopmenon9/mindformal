import MindFormal.Example.A617PaperConsumers.FormationSmallDiagonal
import MindFormal.Run.A617PaperConsumers.RecentFocus

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

theorem small_blank_activity {a t c s : ℝ} (ha : 0 ≤ a)
    (ht : t ≤ horizon) (R : SmallBox G a t c)
    (hu : ∀ r ∈ Ioo a t, ∀ i : Fin 6, i.val < 2 → (G).input r i = 0)
    (hstart : (G).x a 0 + (G).x a 1 ≤ 6 / 10)
    (hs : s ∈ Icc (a + 1) t) (i : Fin 6) (hi : i.val < 2) :
    (G).x s i ≤ 1 / 10 ^ 10 := by
  have has : a ≤ s := by linarith only [hs.1]
  have hh := small_blank_decay Q ha has (hs.2.trans ht) (R.window le_rfl hs.2)
    (fun r hr j hj ↦ hu r ⟨hr.1, hr.2.trans_le hs.2⟩ j hj)
  have he : Real.exp (-32 * (s - a)) ≤ 1 / 10 ^ 12 :=
    (Real.exp_le_exp.mpr (by linarith only [hs.1])).trans exp_neg_thirty.le
  have hentry : 0 ≤ (G).x a 0 + (G).x a 1 + 4 * innovationAllowance := by
    have h0 := (Q.caps a ⟨ha, has.trans (hs.2.trans ht)⟩ 0).1.1
    have h1 := (Q.caps a ⟨ha, has.trans (hs.2.trans ht)⟩ 1).1.1
    have hb := allowance_pos.le
    positivity
  have hp := mul_le_mul_of_nonneg_left he hentry
  have hcap : (G).x a 0 + (G).x a 1 + 4 * innovationAllowance ≤ 1 := by
    norm_num [innovationAllowance, deliveryAmplitude] at hstart ⊢
    linarith only [hstart]
  have hp' := mul_le_mul_of_nonneg_right hcap (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 12)
  have hsum : (G).x s i ≤ (G).x s 0 + (G).x s 1 := by
    have h0 := (Q.caps s ⟨ha.trans has, hs.2.trans ht⟩ 0).1.1
    have h1 := (Q.caps s ⟨ha.trans has, hs.2.trans ht⟩ 1).1.1
    have he : i = 0 ∨ i = 1 := by omega
    rcases he with rfl | rfl <;> linarith only [h0, h1]
  norm_num [innovationAllowance, deliveryAmplitude] at hh hp hp'
  linarith only [hh, hp, hp', hsum]

theorem small_before_aperture (hs : stage ≠ 1) (j : Fin w.1.val)
    {s : ℝ} (hsw : s ∈ Icc (aperture j.val - 1 / 5) (aperture j.val))
    (i : Fin 6) (hi : i.val < 2) : (G).x s i ≤ 1 / 10 ^ 10 := by
  have hab := aperture_bounds w j
  have ha0 := smallStart_nonneg stage
  have har : smallStart stage ≤ ready := by linarith only [smallStart_ready stage]
  by_cases hz : j.val = 0
  · have he : aperture j.val = ready := by simp [hz, aperture]
    rw [he] at hsw
    have R := small_blank_box Q ha0 ⟨har, le_rfl⟩
      (smallStart_preparation stage) (small_preparation_seed Q hs)
    apply small_blank_activity Q ha0 (by norm_num [ready, horizon]) R
      (fun r hr k hk ↦ small_calendar_blank Q ha0 le_rfl
        (smallStart_preparation stage) hr k hk)
      (small_preparation_seed Q hs).total
      ⟨by linarith only [hsw.1, smallStart_ready stage], hsw.2⟩ i hi
  · let k := j.val - 1
    have hk : k + 1 = j.val := by dsimp [k]; omega
    have he : aperture (k + 1) = aperture j.val := congrArg aperture hk
    have hka : ready ≤ aperture k + 3 / 10 := by
      have hn : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      dsimp [aperture]
      linarith only [hn]
    have has : aperture k + 3 / 10 + 1 ≤ s := by
      have hh := hsw.1
      rw [← he] at hh
      dsimp [aperture] at hh ⊢
      push_cast at hh
      linarith only [hh]
    have hsH : s ≤ horizon := hsw.2.trans (by linarith only [hab.2])
    have hkt : aperture k + 3 / 10 ≤ s := by linarith only [has]
    have R := small_complete_query Q hs ⟨hka.trans hkt, hsH⟩
    apply small_blank_activity Q
      ((by norm_num [ready] : (0 : ℝ) ≤ ready).trans hka) hsH
      (R.window hka le_rfl) ?_ ?_ ⟨has, le_rfl⟩ i hi
    · intro r hr q hq
      exact query_gap_input Q ⟨hka.trans hr.1.le, hr.2.le.trans hsH⟩ k
        ⟨hr.1, by rw [he]; exact hr.2.trans_le hsw.2⟩ q hq
    · have hh := R.total (aperture k + 3 / 10) ⟨hka, hkt⟩
      linarith only [hh]

end
end MindFormal.A617PaperConsumers.Formation
