import MindFormal.Example.A617PaperConsumers.FormationRetainedTable
import MindFormal.Example.A617PaperConsumers.FormationWeakEnd
import MindFormal.Run.A617PaperConsumers.FormationSmallQuietKernel

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

structure SmallBox (P : PhysicalGlobalData 6 2 Unit Unit) (a t c : ℝ) : Prop where
  global : BroadBox P t
  upper : ∀ r ∈ Icc a t, ∀ i j : Fin 6, i.val < 2 → j.val < 2 → P.W r i j ≤ 34 / 100
  total : ∀ r ∈ Icc a t, P.x r 0 + P.x r 1 ≤ c

theorem SmallBox.window {P : PhysicalGlobalData 6 2 Unit Unit} {a t c b s : ℝ}
    (R : SmallBox P a t c) (hab : a ≤ b) (hst : s ≤ t) : SmallBox P b s c :=
  ⟨R.global.restrict hst,
    fun r hr i j hi hj ↦ R.upper r ⟨hab.trans hr.1, hr.2.trans hst⟩ i j hi hj,
    fun r hr ↦ R.total r ⟨hab.trans hr.1, hr.2.trans hst⟩⟩

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

theorem small_loads {a t c r : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ horizon)
    (R : SmallBox G a t c) (hr : r ∈ Icc a t) (i : Fin 6) (hi : i.val < 2) :
    (G).J r i ≤ (G).input r i + 34 / 100 * ((G).x r 0 + (G).x r 1) + 12 / 1000 ∧
      -(34 / 100) * ((G).x r 0 + (G).x r 1) - 1 / 100000 ≤ actualError G i r ∧
      actualError G i r ≤ (G).input r i + 11 / 1000 +
        401 / 100 * ((G).x r 0 + (G).x r 1) := by
  have hrH : r ∈ Icc (0 : ℝ) horizon := ⟨ha.trans hr.1, hr.2.trans ht⟩
  have hout := box_outside Q ⟨ha.trans hat, ht⟩ R.global
  have hp := prediction_block ((G).W r i) ((G).x r) (by norm_num : (0 : ℝ) ≤ 401 / 100)
    (fun k ↦ (Q.caps r hrH k).1.1)
    (fun k hk ↦ (hout.2 r ⟨hrH.1, hr.2⟩ k hk).1)
    (fun k hk ↦ ⟨R.global.lower r ⟨hrH.1, hr.2⟩ i k, R.upper r hr i k hi hk⟩)
    (fun k _ ↦ R.global.absW r ⟨hrH.1, hr.2⟩ i k)
  have hd := drive_small_values delivery_pos.le ((G).input_nonneg r i)
    ((G).pulse_mem r i) ((G).v r i) (Q.values r hrH i)
  have hq : 0 ≤ (G).pulse r i ∧ (G).pulse r i ≤ 1 := by
    have h := (G).pulse_mem r i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h <;> simp [h]
  have hrn := (Q.caps r hrH i).2
  have hS : 0 ≤ (G).x r 0 + (G).x r 1 :=
    add_nonneg (Q.caps r hrH 0).1.1 (Q.caps r hrH 1).1.1
  have hu : 0 ≤ (G).input r i := (G).input_nonneg r i
  norm_num [innovationAllowance, deliveryAmplitude] at hp hd
  constructor
  · rw [raw_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω]
    apply max_le ?_ ?_
    · linarith only [hp.2, hd.2, hq.2, hrn.2]
    · linarith only [hu, hS]
  · rw [error_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω]
    change -(34 / 100) * ((G).x r 0 + (G).x r 1) - 1 / 100000 ≤
      drive ((G).input r i) ((G).pulse r i) ((G).v r i) - ∑ j, (G).W r i j * (G).x r j ∧
      drive ((G).input r i) ((G).pulse r i) ((G).v r i) - ∑ j, (G).W r i j * (G).x r j ≤
        (G).input r i + 11 / 1000 + 401 / 100 * ((G).x r 0 + (G).x r 1)
    constructor <;> linarith only [hp.1, hp.2, hd.1, hd.2, hq.1, hq.2, hrn.1, hu]

theorem small_quiet_targets {a t c r : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ horizon)
    (R : SmallBox G a t c) (hr : r ∈ Ioo a t)
    (hu : ∀ i : Fin 6, i.val < 2 → (G).input r i = 0) :
    (G).target 0 r + (G).target 1 r ≤ 68 / 100 * ((G).x r 0 + (G).x r 1) := by
  have hJ (i : Fin 6) (hi : i.val < 2) := (small_loads Q ha hat ht R ⟨hr.1.le, hr.2.le⟩ i hi).1
  have hc := physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
  have hT (i : Fin 6) (hi : i.val < 2) :
      (G).target i r ≤ 34 / 100 * ((G).x r 0 + (G).x r 1) := by
    have hh := hJ i hi
    rw [hu i hi] at hh
    have hS : 0 ≤ (G).x r 0 + (G).x r 1 :=
      add_nonneg (Q.caps r ⟨ha.trans hr.1.le, hr.2.le.trans ht⟩ 0).1.1
        (Q.caps r ⟨ha.trans hr.1.le, hr.2.le.trans ht⟩ 1).1.1
    have hp : 1 ≤ pool 1 ((G).J r) := by
      unfold pool
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ (G).data.transform.nonneg _)
    have hm := mul_le_mul_of_nonneg_left hp
      (show 0 ≤ 1 / 10 + 34 / 100 * ((G).x r 0 + (G).x r 1) by positivity)
    change normalizedTarget (G).data.activity.σ (G).data.activity.g ((G).J r) i ≤ _
    rw [hc.2.1, hc.2.2.1]
    apply (full_target_le ((G).J r) (by norm_num) (fun k ↦ (G).data.transform.nonneg _)
      (by positivity) i).mpr
    linarith only [hh, hm]
  linarith only [hT 0 (by norm_num), hT 1 (by norm_num)]

theorem small_query_target_cap {t r : ℝ} (ht : t ∈ Icc ready (horizon : ℝ))
    (R : SmallBox G ready t (301 / 1000)) (hr : r ∈ Icc ready t) :
    (G).target 0 r + (G).target 1 r ≤ 3 / 10 := by
  have ha : 0 ≤ ready := by norm_num [ready]
  have h0 := (small_loads Q ha ht.1 ht.2 R hr 0 (by norm_num)).1
  have h1 := (small_loads Q ha ht.1 ht.2 R hr 1 (by norm_num)).1
  have hrq : r ∈ Icc ready (horizon : ℝ) := ⟨hr.1, hr.2.trans ht.2⟩
  have hu0 := (query_input_bounds Q hrq 0 (by norm_num)).2
  have hu1 := (query_input_bounds Q hrq 1 (by norm_num)).2
  have hus := query_input_pair Q hrq
  have hS := R.total r hr
  have hn : 0 ≤ (G).J r := fun i ↦ (G).data.transform.nonneg _
  have hp := pool_pos 1 ((G).J r) (by norm_num) hn
  have hP : 1 + (G).J r 0 + (G).J r 1 ≤ pool 1 ((G).J r) := by
    rw [pool_six]
    have hh : 0 ≤ (G).J r 2 + (G).J r 3 + (G).J r 4 + (G).J r 5 :=
      add_nonneg (add_nonneg (add_nonneg (hn 2) (hn 3)) (hn 4)) (hn 5)
    linarith only [hh]
  have hs : (G).J r 0 + (G).J r 1 ≤ 73 / 100 := by
    linarith only [h0, h1, hus, hS]
  have hsingle (i : Fin 6) (hJi : (G).J r i ≤ 62 / 100) :
      (G).J r i / pool 1 ((G).J r) - 1 / 10 ≤ 3 / 10 := by
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ hp).mpr
    have hj : 1 + (G).J r i ≤ pool 1 ((G).J r) := by
      unfold pool
      linarith only [Finset.single_le_sum (fun k _ ↦ hn k) (Finset.mem_univ i)]
    linarith only [hj, hJi]
  have hboth : (G).J r 0 / pool 1 ((G).J r) - 1 / 10 +
      ((G).J r 1 / pool 1 ((G).J r) - 1 / 10) ≤ 3 / 10 := by
    rw [show (G).J r 0 / pool 1 ((G).J r) - 1 / 10 +
      ((G).J r 1 / pool 1 ((G).J r) - 1 / 10) =
      ((G).J r 0 + (G).J r 1) / pool 1 ((G).J r) - 2 / 10 by ring]
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ hp).mpr
    linarith only [hP, hs]
  have hc := physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
  change normalizedTarget (G).data.activity.σ (G).data.activity.g ((G).J r) 0 +
    normalizedTarget (G).data.activity.σ (G).data.activity.g ((G).J r) 1 ≤ _
  rw [hc.2.1, hc.2.2.1]
  unfold normalizedTarget
  by_cases hz0 : 0 ≤ (G).J r 0 / pool 1 ((G).J r) - 1 / 10
  · rw [max_eq_left hz0]
    by_cases hz1 : 0 ≤ (G).J r 1 / pool 1 ((G).J r) - 1 / 10
    · rw [max_eq_left hz1]
      exact hboth
    · rw [max_eq_right (le_of_not_ge hz1), add_zero]
      exact hsingle 0 (by linarith only [h0, hu0, hS])
  · rw [max_eq_right (le_of_not_ge hz0), zero_add]
    by_cases hz1 : 0 ≤ (G).J r 1 / pool 1 ((G).J r) - 1 / 10
    · rw [max_eq_left hz1]
      exact hsingle 1 (by linarith only [h1, hu1, hS])
    · rw [max_eq_right (le_of_not_ge hz1)]
      norm_num

end
end MindFormal.A617PaperConsumers.Formation
