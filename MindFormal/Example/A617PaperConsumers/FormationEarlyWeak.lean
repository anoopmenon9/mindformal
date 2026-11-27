import MindFormal.Example.A617PaperConsumers.FormationNativeEvents

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {w : Word} {ω : Ω} (Q : Tube B hB 2 w ω)
local notation "G" => fixedPath B hB 2 w ω
include Q

theorem early_weak_loads {r : ℝ} (ht : r ∈ Icc (5000 : ℝ) 5001)
    (i : Fin 6) (hi : i.val < 2) :
    (G).input r i + 135 / 100 * ((G).x r 0 + (G).x r 1) - 1 / 100000 ≤ (G).J r i ∧
      (G).J r i ≤ (G).input r i + 145 / 100 * ((G).x r 0 + (G).x r 1) +
        (G).pulse r i / 100 + (G).r r i () / 1000 +
          4 * (401 / 100) * (2 * innovationAllowance) + deliveryAmplitude / 40 := by
  have R := weak_preparation_box Q (show (5001 : ℝ) ∈ Icc (5000 : ℝ) 14000 by norm_num)
  have hr0 : 0 ≤ r := by linarith only [ht.1]
  have hrH : r ∈ Icc (0 : ℝ) horizon :=
    ⟨hr0, ht.2.trans (by norm_num [horizon])⟩
  have hout := (box_outside Q (show (5001 : ℝ) ∈ Icc (0 : ℝ) horizon by
    norm_num [horizon]) R.global).2 r ⟨hr0, ht.2⟩
  have hp := prediction_block ((G).W r i) ((G).x r)
    (L := 135 / 100) (U := 145 / 100) (z := 2 * innovationAllowance)
    (by norm_num : (0 : ℝ) ≤ 401 / 100)
    (fun k ↦ (Q.caps r hrH k).1.1)
    (fun k hk ↦ (hout k hk).1)
    (fun k hk ↦ ⟨(weak_relation_onset Q ht (R.restrict ht.2) i k hi hk).1.le,
      (weak_relation_onset Q ht (R.restrict ht.2) i k hi hk).2.le.trans (by norm_num)⟩)
    (fun k _ ↦ R.global.absW r ⟨hr0, ht.2⟩ i k)
  have hd := drive_small_values delivery_pos.le ((G).input_nonneg r i)
    ((G).pulse_mem r i) ((G).v r i) (Q.values r hrH i)
  have hq : 0 ≤ (G).pulse r i := by
    have h := (G).pulse_mem r i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h <;> simp [h]
  have hrn := (Q.caps r hrH i).2.1
  rw [raw_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 2 w) ω]
  constructor
  · apply le_trans ?_ (le_max_left _ _)
    norm_num [innovationAllowance, deliveryAmplitude] at hp
    linarith only [hp.1, hd.1, hq, hrn]
  · apply max_le ?_ ?_
    · linarith only [hp.2, hd.2]
    · have hu0 : 0 ≤ (G).input r i := (G).input_nonneg r i
      have hS0 := add_nonneg (Q.caps r hrH 0).1.1 (Q.caps r hrH 1).1.1
      have hb := allowance_pos.le
      have he := delivery_pos.le
      positivity


theorem early_weak_pool {t : ℝ} (ht : t ∈ Icc (5000 : ℝ) 5001) :
    pool 1 ((G).J t) ≤ 2031 / 1000 + 29 / 10 * ((G).x t 0 + (G).x t 1) := by
  have R := weak_preparation_box Q (show (5001 : ℝ) ∈ Icc (5000 : ℝ) 14000 by norm_num)
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨by linarith only [ht.1], ht.2.trans (by norm_num [horizon])⟩
  have h0 := (early_weak_loads Q ht 0 (by norm_num)).2
  have h1 := (early_weak_loads Q ht 1 (by norm_num)).2
  rw [weak_input Q ⟨ht.1, ht.2.trans (by norm_num)⟩ 0 (by norm_num)] at h0
  rw [weak_input Q ⟨ht.1, ht.2.trans (by norm_num)⟩ 1 (by norm_num)] at h1
  have hq := actual_focus_pair_le G t htH.1 0 1 (by norm_num)
  have hr0 := (Q.caps t htH 0).2.2
  have hr1 := (Q.caps t htH 1).2.2
  have hout := outside_load_small Q htH
    (outside_pulse_zero deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 2 w) ω
      (by norm_num : (0 : ℝ) ≤ 5001) R.global.quiet ⟨htH.1, ht.2⟩)
    (R.global.outsideW t ⟨htH.1, ht.2⟩)
  rw [pool_six]
  norm_num [innovationAllowance, deliveryAmplitude] at h0 h1
  linarith only [h0, h1, hq, hr0, hr1, hout 2 (by norm_num),
    hout 3 (by norm_num), hout 4 (by norm_num), hout 5 (by norm_num)]

theorem early_weak_target {t L z : ℝ} (ht : t ∈ Icc (5000 : ℝ) 5001)
    (i : Fin 6) (hi : i.val < 2) (hL : L ≤ (G).x t 0 + (G).x t 1) (hz : 0 < z)
    (hslope : (1 / 10 + z) * (29 / 10) ≤ 135 / 100)
    (hnum : (1 / 10 + z) * (2031 / 1000 + 29 / 10 * L) ≤
      1 / 2 + 135 / 100 * L - 1 / 100000) : z ≤ (G).target i t := by
  have hl := (early_weak_loads Q ht i hi).1
  rw [weak_input Q ⟨ht.1, ht.2.trans (by norm_num)⟩ i hi] at hl
  have hp := mul_le_mul_of_nonneg_left (early_weak_pool Q ht)
    (show 0 ≤ 1 / 10 + z by linarith only [hz])
  have hm := mul_nonneg (sub_nonneg.mpr hslope) (sub_nonneg.mpr hL)
  have hc := physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 2 w) ω
  change z ≤ normalizedTarget (G).data.activity.σ (G).data.activity.g ((G).J t) i
  rw [hc.2.1, hc.2.2.1]
  apply (full_target_ge ((G).J t) (by norm_num)
    (fun k ↦ (G).data.transform.nonneg _) hz i).mpr
  nlinarith only [hl, hp, hm, hnum]

theorem early_weak_step {c t L z : ℝ} (hc : 5000 ≤ c)
    (ht : t ∈ Icc (c + 1 / 20) 5001) (hz : 0 < z) (hz1 : z ≤ 1)
    (hslope : (1 / 10 + z) * (29 / 10) ≤ 135 / 100)
    (hnum : (1 / 10 + z) * (2031 / 1000 + 29 / 10 * L) ≤
      1 / 2 + 135 / 100 * L - 1 / 100000)
    (hL : ∀ s ∈ Icc c t, L ≤ (G).x s 0 + (G).x s 1)
    (i : Fin 6) (hi : i.val < 2) :
    3973 / 4000 * z - 4 * innovationAllowance ≤ (G).x t i := by
  have hc0 : 0 ≤ c := by linarith only [hc]
  have hct : c ≤ t := by linarith only [ht.1]
  have hh := activity_original_band G i hc0 hct hz.le
    (by norm_num : (0 : ℝ) ≤ 1) hz1 allowance_pos.le
    (fun s hs ↦ ⟨early_weak_target Q ⟨hc.trans hs.1.le, hs.2.trans ht.2⟩ i hi
      (hL s ⟨hs.1.le, hs.2⟩) hz hslope hnum,
      ((G).target_bounds _ _).2.le.trans (by linarith only [(G).data.activity.g_pos])⟩)
    (fun s hs ↦ Q.noise s ⟨hc0.trans hs.1, hs.2.trans (ht.2.trans
      (by norm_num [horizon]))⟩ (.inr (.inl i)))
  have hν := (physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 2 w) ω).1
  rw [hν] at hh
  have he : Real.exp (-100 * (t - c)) ≤ 27 / 4000 :=
    (Real.exp_le_exp.mpr (by linarith only [ht.1])).trans exp_neg_five.le
  have hx := (Q.caps c ⟨hc0, hct.trans (ht.2.trans (by norm_num [horizon]))⟩ i).1.1
  have he0 := (Real.exp_pos (-100 * (t - c))).le
  dsimp only [referenceActivity, PhysicalGlobalData.x] at hh hx ⊢
  nlinarith only [hh.1, he, he0, hx, hz]

theorem early_weak_active {t : ℝ} (ht : t ∈ Icc (5000 + 1 / 10 : ℝ) 5001)
    (i : Fin 6) (hi : i.val < 2) : 1 / 5 < (G).x t i := by
  have hfirst {s : ℝ} (hs : s ∈ Icc (5000 + 1 / 20 : ℝ) 5001) (k : Fin 6)
      (hk : k.val < 2) : 3973 / 4000 * (146 / 1000) - 4 * innovationAllowance ≤
        (G).x s k := by
    apply early_weak_step Q (c := 5000) (L := 0) le_rfl hs
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ k hk
    intro r hr
    have hrH : r ∈ Icc (0 : ℝ) horizon :=
      ⟨by linarith only [hr.1], hr.2.trans (hs.2.trans (by norm_num [horizon]))⟩
    exact add_nonneg (Q.caps r hrH 0).1.1 (Q.caps r hrH 1).1.1
  have hh := early_weak_step Q (c := 5000 + 1 / 20) (L := 29 / 100) (z := 21 / 100)
    (by norm_num) ⟨by linarith only [ht.1], ht.2⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      intro s hs
      have h0 := hfirst ⟨hs.1, hs.2.trans ht.2⟩ 0 (by norm_num)
      have h1 := hfirst ⟨hs.1, hs.2.trans ht.2⟩ 1 (by norm_num)
      norm_num [innovationAllowance, deliveryAmplitude] at h0 h1
      linarith only [h0, h1]) i hi
  norm_num [innovationAllowance, deliveryAmplitude] at hh
  linarith only [hh]

theorem weak_native_events (c : Bool) :
    (∃ k t i, t ∈ Icc (5000 + 1 / 5 : ℝ) (5000 + 2 / 5 : ℝ) ∧
      (((G).native horizon c).search k).event = some (t, i)) ∧
    (∃ k t i, t ∈ Icc (5000 + 3 / 5 : ℝ) (5000 + 4 / 5 : ℝ) ∧
      (((G).native horizon c).search k).event = some (t, i)) := by
  constructor
  · apply qualifying_window Q (by norm_num) (by norm_num [horizon]) (by norm_num)
      0 (by norm_num) ?_ c
    intro t ht
    exact early_weak_active Q ⟨by linarith only [ht.1], by linarith only [ht.2]⟩ 0 (by norm_num)
  · apply qualifying_window Q (by norm_num) (by norm_num [horizon]) (by norm_num)
      0 (by norm_num) ?_ c
    intro t ht
    exact early_weak_active Q ⟨by linarith only [ht.1], by linarith only [ht.2]⟩ 0 (by norm_num)

end
end MindFormal.A617PaperConsumers.Formation
