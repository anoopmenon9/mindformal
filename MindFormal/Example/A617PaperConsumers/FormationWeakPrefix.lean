import MindFormal.Example.A617PaperConsumers.FormationQuietCalendar
import MindFormal.Run.A617PaperConsumers.FormationPairCaps

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

structure WeakBox (P : PhysicalGlobalData 6 2 Unit Unit) (t : ℝ) : Prop where
  global : BroadBox P t
  block : ∀ r ∈ Icc (5000 : ℝ) t, ∀ i j : Fin 6, i.val < 2 → j.val < 2 →
    -(1 / 1000 : ℝ) ≤ P.W r i j ∧ P.W r i j ≤ 145 / 100
  total : ∀ r ∈ Icc (5000 : ℝ) t, P.x r 0 + P.x r 1 ≤ 601 / 1000

theorem BroadBox.restrict {P : PhysicalGlobalData 6 2 Unit Unit} {t s : ℝ}
    (R : BroadBox P t) (hst : s ≤ t) : BroadBox P s :=
  ⟨fun r hr i j ↦ R.absW r ⟨hr.1, hr.2.trans hst⟩ i j,
    fun r hr i hi j ↦ R.outsideW r ⟨hr.1, hr.2.trans hst⟩ i hi j,
    fun r hr i hi ↦ R.quiet r ⟨hr.1, hr.2.trans hst⟩ i hi⟩

theorem WeakBox.restrict {P : PhysicalGlobalData 6 2 Unit Unit} {t s : ℝ}
    (R : WeakBox P t) (hst : s ≤ t) : WeakBox P s :=
  ⟨R.global.restrict hst,
    fun r hr i j hi hj ↦ R.block r ⟨hr.1, hr.2.trans hst⟩ i j hi hj,
    fun r hr ↦ R.total r ⟨hr.1, hr.2.trans hst⟩⟩

/-- A complete-pool sum bound when both offered targets are positive. -/
theorem paired_target_sum_upper (J : Fin 6 → ℝ) (hJ : 0 ≤ J)
    (h0 : (71 / 1000 : ℝ) ≤ normalizedTarget 1 (1 / 10) J 0)
    (h1 : (71 / 1000 : ℝ) ≤ normalizedTarget 1 (1 / 10) J 1)
    (hU : J 0 + J 1 ≤ 277 / 100) :
    normalizedTarget 1 (1 / 10) J 0 + normalizedTarget 1 (1 / 10) J 1 ≤ 536 / 1000 := by
  have hp : 0 < pool 1 J := pool_pos 1 J (by norm_num) hJ
  have hraw0 : (71 / 1000 : ℝ) ≤ J 0 / pool 1 J - 1 / 10 := by
    exact (le_max_iff.mp h0).resolve_right (by norm_num)
  have hraw1 : (71 / 1000 : ℝ) ≤ J 1 / pool 1 J - 1 / 10 := by
    exact (le_max_iff.mp h1).resolve_right (by norm_num)
  change max (J 0 / pool 1 J - 1 / 10) 0 +
    max (J 1 / pool 1 J - 1 / 10) 0 ≤ _
  rw [max_eq_left (by linarith only [hraw0]), max_eq_left (by linarith only [hraw1])]
  have hsum : (J 0 + J 1) / pool 1 J ≤ 736 / 1000 := by
    apply (div_le_iff₀ hp).mpr
    have hn : 0 ≤ J 2 + J 3 + J 4 + J 5 :=
      add_nonneg (add_nonneg (add_nonneg (hJ 2) (hJ 3)) (hJ 4)) (hJ 5)
    rw [pool_six]
    linarith only [hU, hn]
  rw [add_div] at hsum
  linarith only [hsum]

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {w : Word} {ω : Ω} (Q : Tube B hB 2 w ω)
local notation "G" => fixedPath B hB 2 w ω
include Q

theorem weak_input {r : ℝ} (hr : r ∈ Icc (5000 : ℝ) 14000)
    (i : Fin 6) (hi : i.val < 2) : (G).input r i = 1 / 2 := by
  rw [Q.input r ⟨by linarith only [hr.1], hr.2.trans (by norm_num [horizon])⟩]
  exact received_weak deliveryAmplitude (1 / 10000) w _ hr i hi

/-- Weak-pair raw loads and surprise use the full six-column prediction
and the actual focus and value streams. -/
theorem weak_prefix_loads {t : ℝ} (ht : t ∈ Icc (5000 : ℝ) 14000)
    (R : WeakBox G t) {r : ℝ} (hr : r ∈ Icc (5000 : ℝ) t)
    (i : Fin 6) (hi : i.val < 2) :
    ((4993 / 10000 : ℝ) ≤ (G).J r i ∧ (G).J r i ≤ 1383 / 1000) ∧
      (-(372 / 1000 : ℝ) ≤ actualError G i r ∧ actualError G i r ≤ 511 / 1000) := by
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨by linarith only [ht.1], ht.2.trans (by norm_num [horizon])⟩
  have hrH : r ∈ Icc (0 : ℝ) horizon :=
    ⟨by linarith only [hr.1], hr.2.trans htH.2⟩
  have hr0 : r ∈ Icc (0 : ℝ) t := ⟨hrH.1, hr.2⟩
  have hout := box_outside Q htH R.global
  have hp := prediction_block ((G).W r i) ((G).x r) (by norm_num : (0 : ℝ) ≤ 401 / 100)
    (fun k ↦ (Q.caps r hrH k).1.1)
    (fun k hk ↦ (hout.2 r hr0 k hk).1)
    (fun k hk ↦ R.block r hr i k hi hk) (fun k _ ↦ R.global.absW r hr0 i k)
  have hd := drive_small_values delivery_pos.le ((G).input_nonneg r i)
    ((G).pulse_mem r i) ((G).v r i) (Q.values r hrH i)
  have hu := weak_input Q ⟨hr.1, hr.2.trans ht.2⟩ i hi
  rw [hu] at hd
  have hq : 0 ≤ (G).pulse r i ∧ (G).pulse r i ≤ 1 := by
    have h := (G).pulse_mem r i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h <;> simp [h]
  have hS0 := add_nonneg (Q.caps r hrH 0).1.1 (Q.caps r hrH 1).1.1
  have hS := R.total r hr
  have hpres := (Q.caps r hrH i).2
  constructor
  · rw [raw_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 2 w) ω, hu]
    norm_num [innovationAllowance, deliveryAmplitude] at hp hd
    constructor
    · apply le_trans ?_ (le_max_left _ _)
      linarith only [hp.1, hd.1, hq.1, hS, hpres.1]
    · apply max_le ?_ (by norm_num)
      linarith only [hp.2, hd.2, hq.2, hS, hpres.2]
  · rw [error_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 2 w) ω, hu]
    norm_num [innovationAllowance, deliveryAmplitude] at hp hd
    constructor <;> linarith only [hp.1, hp.2, hd.1, hd.2, hq.1, hq.2, hS]

theorem weak_prefix_targets {t : ℝ} (ht : t ∈ Icc (5000 : ℝ) 14000)
    (R : WeakBox G t) {r : ℝ} (hr : r ∈ Icc (5000 : ℝ) t) :
    (∀ i : Fin 6, i.val < 2 →
      (71 / 1000 : ℝ) ≤ (G).target i r ∧ (G).target i r ≤ 4 / 10) ∧
      (G).target 0 r + (G).target 1 r ≤ 536 / 1000 := by
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨by linarith only [ht.1], ht.2.trans (by norm_num [horizon])⟩
  have hr0 : r ∈ Icc (0 : ℝ) t := ⟨by linarith only [hr.1], hr.2⟩
  have hrH : r ∈ Icc (0 : ℝ) horizon := ⟨hr0.1, hr.2.trans htH.2⟩
  have hout := outside_load_small Q hrH
    (fun i hi ↦ outside_pulse_zero deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 2 w) ω
      htH.1 R.global.quiet hr0 i hi) (R.global.outsideW r hr0)
  have hpair := strong_target_from_loads deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos
    B hB (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 2 w) ω
    (fun i hi ↦ (weak_prefix_loads Q ht R hr i hi).1) hout
    (by norm_num : (0 : ℝ) < 71 / 1000) (by norm_num : (0 : ℝ) ≤ 4 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hpair, ?_⟩
  have h0 := hpair 0 (by norm_num)
  have h1 := hpair 1 (by norm_num)
  have hc := physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 2 w) ω
  change (71 / 1000 : ℝ) ≤ normalizedTarget (G).data.activity.σ (G).data.activity.g
    ((G).J r) 0 ∧ _ at h0
  change (71 / 1000 : ℝ) ≤ normalizedTarget (G).data.activity.σ (G).data.activity.g
    ((G).J r) 1 ∧ _ at h1
  change normalizedTarget (G).data.activity.σ (G).data.activity.g ((G).J r) 0 +
    normalizedTarget (G).data.activity.σ (G).data.activity.g ((G).J r) 1 ≤ _
  rw [hc.2.1, hc.2.2.1] at h0 h1 ⊢
  apply paired_target_sum_upper ((G).J r) (fun i ↦ (G).data.transform.nonneg _) h0.1 h1.1
  have hJ0 := (weak_prefix_loads Q ht R hr 0 (by norm_num)).1.2
  have hJ1 := (weak_prefix_loads Q ht R hr 1 (by norm_num)).1.2
  linarith only [hJ0, hJ1]

end
end MindFormal.A617PaperConsumers.Formation
