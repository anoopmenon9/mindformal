import MindFormal.Example.A617PaperConsumers.FormationRetainedClosure

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem aperture_bounds (w : Word) (j : Fin w.1.val) :
    ready ≤ aperture j.val ∧ aperture j.val + 3 / 10 ≤ horizon := by
  have hj : j.val ≤ 2 := by have := w.1.isLt; omega
  have hjR : (j.val : ℝ) ≤ 2 := by exact_mod_cast hj
  have h0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  constructor <;> dsimp [aperture, ready, horizon] <;> linarith only [hjR, h0]

theorem exp_neg_five : Real.exp (-5) < (27 / 4000 : ℝ) := by
  have h := pow_le_pow_left₀ (Real.exp_pos (-1)).le PageBank.exp_neg_one_bound.le 5
  have he : Real.exp (-5) = Real.exp (-1) ^ 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  exact h.trans_lt (by norm_num)

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {w : Word} {ω : Ω} (Q : Tube B hB 1 w ω)
local notation "G" => fixedPath B hB 1 w ω
include Q

theorem retained_pool_upper {t : ℝ} (ht : t ∈ Icc ready (horizon : ℝ)) :
    pool 1 ((G).J t) ≤ 1531 / 1000 + 29 / 10 * ((G).x t 0 + (G).x t 1) := by
  have R := retained_query_box Q ht
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨(by norm_num [ready] : (0 : ℝ) ≤ ready).trans ht.1, ht.2⟩
  have h0 := (retained_query_loads Q ht R ⟨ht.1, le_rfl⟩ 0 (by norm_num)).2
  have h1 := (retained_query_loads Q ht R ⟨ht.1, le_rfl⟩ 1 (by norm_num)).2
  have hu := query_input_pair Q ht
  have hq := actual_focus_pair_le G t htH.1 0 1 (by norm_num)
  have hr0 := (Q.caps t htH 0).2.2
  have hr1 := (Q.caps t htH 1).2.2
  have hout := outside_load_small Q htH
    (outside_pulse_zero deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 1 w) ω
      htH.1 R.global.quiet ⟨htH.1, le_rfl⟩)
    (R.global.outsideW t ⟨htH.1, le_rfl⟩)
  rw [pool_six]
  norm_num [innovationAllowance, deliveryAmplitude] at h0 h1
  linarith only [h0, h1, hu, hq, hr0, hr1, hout 2 (by norm_num),
    hout 3 (by norm_num), hout 4 (by norm_num), hout 5 (by norm_num)]

theorem retained_target_floor {t L u z : ℝ} (ht : t ∈ Icc ready (horizon : ℝ))
    (i : Fin 6) (hi : i.val < 2) (hu : (G).input t i = u)
    (hL : L ≤ (G).x t 0 + (G).x t 1) (hz : 0 < z)
    (hslope : (1 / 10 + z) * (29 / 10) ≤ 135 / 100)
    (hnum : (1 / 10 + z) * (1531 / 1000 + 29 / 10 * L) ≤
      u + 135 / 100 * L - 1 / 100000) : z ≤ (G).target i t := by
  have hl := (retained_query_loads Q ht (retained_query_box Q ht)
    ⟨ht.1, le_rfl⟩ i hi).1
  rw [hu] at hl
  have hp := mul_le_mul_of_nonneg_left (retained_pool_upper Q ht)
    (show 0 ≤ 1 / 10 + z by linarith only [hz])
  have hm := mul_nonneg (sub_nonneg.mpr hslope) (sub_nonneg.mpr hL)
  have hc := physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 1 w) ω
  change z ≤ normalizedTarget (G).data.activity.σ (G).data.activity.g ((G).J t) i
  rw [hc.2.1, hc.2.2.1]
  apply (full_target_ge ((G).J t) (by norm_num)
    (fun k ↦ (G).data.transform.nonneg _) hz i).mpr
  nlinarith only [hl, hp, hm, hnum]

theorem retained_aperture_step (j : Fin w.1.val) {c L la lb : ℝ}
    (hc : aperture j.val ≤ c) (hla : 0 < la) (hlb : 0 ≤ lb)
    (hsmall : la ≤ 9 / 10 ∧ lb ≤ 9 / 10)
    (hsa : (1 / 10 + la) * (29 / 10) ≤ 135 / 100)
    (hsb : (1 / 10 + lb) * (29 / 10) ≤ 135 / 100)
    (hna : (1 / 10 + la) * (1531 / 1000 + 29 / 10 * L) ≤
      1 / 2 + 135 / 100 * L - 1 / 100000)
    (hnb : 0 < lb → (1 / 10 + lb) * (1531 / 1000 + 29 / 10 * L) ≤
      135 / 100 * L - 1 / 100000)
    (hL : ∀ s ∈ Icc c (aperture j.val + 3 / 10), L ≤ (G).x s 0 + (G).x s 1) :
    ∀ s ∈ Icc (c + 1 / 20) (aperture j.val + 3 / 10), ∀ i : Fin 2,
      3973 / 4000 * (if i = w.2 j then la else lb) - 4 * innovationAllowance ≤
        (G).x s (letter i) := by
  intro s hs i
  let lo : ℝ := if i = w.2 j then la else lb
  have hlo : 0 ≤ lo := by dsimp [lo]; split_ifs <;> positivity
  have hlhi : lo ≤ 1 := by
    dsimp [lo]
    split_ifs <;> linarith only [hsmall.1, hsmall.2]
  have hab := aperture_bounds w j
  have hc0 : 0 ≤ c := (by norm_num [ready] : (0 : ℝ) ≤ ready).trans (hab.1.trans hc)
  have hcs : c ≤ s := by linarith only [hs.1]
  have hh := activity_original_band G (letter i) hc0 hcs hlo
    (by norm_num : (0 : ℝ) ≤ 1) hlhi allowance_pos.le (by
      intro t ht
      have htq : t ∈ Icc ready (horizon : ℝ) :=
        ⟨hab.1.trans (hc.trans ht.1.le), ht.2.trans (hs.2.trans hab.2)⟩
      have hinput : (G).input t (letter i) =
          if letter i = letter (w.2 j) then 1 / 2 else 0 := by
        rw [Q.input t ⟨(by norm_num [ready] : (0 : ℝ) ≤ ready).trans htq.1, htq.2⟩]
        exact received_aperture _ _ _ _ j _ ⟨hc.trans ht.1.le, ht.2.trans hs.2⟩ _ i.isLt
      have htarget : lo ≤ (G).target (letter i) t := by
        by_cases he : i = w.2 j
        · change (if i = w.2 j then la else lb) ≤ _
          rw [ite_eq_left he]
          have hui : (G).input t (letter i) = 1 / 2 := by simpa only [he, ite_true] using hinput
          exact retained_target_floor Q htq (letter i) i.isLt hui
            (hL t ⟨ht.1.le, ht.2.trans hs.2⟩) hla hsa hna
        · have hui : (G).input t (letter i) = 0 := by
            have hne : letter i ≠ letter (w.2 j) := by
              intro heq
              apply he
              exact Fin.ext (congrArg (fun k : Fin 6 ↦ k.val) heq)
            simpa only [hne, ite_false] using hinput
          simp only [lo, he, ite_false]
          by_cases hb : 0 < lb
          · apply retained_target_floor Q htq (letter i) i.isLt hui
              (hL t ⟨ht.1.le, ht.2.trans hs.2⟩) hb hsb
            simpa only [zero_add] using hnb hb
          · have hz : lb = 0 := le_antisymm (le_of_not_gt hb) hlb
            rw [hz]
            exact ((G).target_bounds _ _).1
      exact ⟨htarget, ((G).target_bounds _ _).2.le.trans
        (by linarith only [(G).data.activity.g_pos])⟩)
    (fun t ht ↦ Q.noise t ⟨hc0.trans ht.1,
      ht.2.trans (hs.2.trans hab.2)⟩ (.inr (.inl (letter i))))
  have hν := (physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 1 w) ω).1
  rw [hν] at hh
  have he : Real.exp (-100 * (s - c)) ≤ 27 / 4000 :=
    (Real.exp_le_exp.mpr (by linarith only [hs.1])).trans exp_neg_five.le
  have hx := (Q.caps c ⟨hc0, hcs.trans (hs.2.trans hab.2)⟩ (letter i)).1.1
  have hex := (Real.exp_pos (-100 * (s - c))).le
  dsimp only [referenceActivity] at hh
  change 3973 / 4000 * lo - 4 * innovationAllowance ≤ _
  dsimp only [PhysicalGlobalData.x] at hx ⊢
  nlinarith only [hh.1, he, hex, hx, hlo]

end
end MindFormal.A617PaperConsumers.Formation
