import MindFormal.Example.A617PaperConsumers.FormationNaiveValues

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {w : Word} {ω : Ω} (Q : Tube B hB 0 w ω)
local notation "G" => fixedPath B hB 0 w ω
include Q

theorem naive_first_values {t : ℝ} (ht : t ∈ Icc ready (ready + 3 / 10))
    (i : Fin 6) (b : Fin 2) : |(G).v t i b ()| ≤ deliveryAmplitude / 1000 := by
  have ha : 0 ≤ ready := by norm_num [ready]
  have htH : t ≤ horizon := ht.2.trans (by norm_num [ready, horizon])
  have hexp : Real.exp ((3 / 25000) * (t - ready)) ≤ 1 + 1 / 10000 := by
    have h0 : (0 : ℝ) ≤ (3 / 25000) * (t - ready) := by linarith only [ht.1]
    have h1 : (3 / 25000) * (t - ready) < 1 := by linarith only [ht.2]
    apply (Real.exp_bound_div_one_sub_of_interval h0 h1).trans
    apply (div_le_iff₀ (by linarith only [h1] :
      (0 : ℝ) < 1 - (3 / 25000) * (t - ready))).mpr
    linarith only [ht.2]
  have hd {r : ℝ} (hr : r ∈ Ioc ready t) (a : ValueRows) :
      |assembledDrift (G).data ((G).input r) ((G).pulse r) ((G).state r) (valueRow a)| ≤
        deliveryAmplitude / 250000 + (3 / 25000) *
          ‖fun k : ValueRows ↦ (G).state r (valueRow k)‖ := by
    have hrH : r ∈ Icc (0 : ℝ) horizon := ⟨ha.trans hr.1.le, hr.2.trans htH⟩
    apply value_drift_bound deliveryAmplitude fixedNoise delivery_pos.le
      ((G).state r) ((G).input r) ((G).pulse r) ((G).realPath r).property
      (fun k ↦ (Q.caps r hrH k).1.2) (fun k ↦ (Q.caps r hrH k).2.2) ?_ a
    intro k
    rw [Q.primary r hrH k]
    split_ifs <;> norm_num [deliveryAmplitude]
  have hh := (G).nonfloor_linear_from valueRow (fun _ ↦ rfl) ha ht.1
    (W := 2 * innovationAllowance) (b := 2 * innovationAllowance)
    (F := deliveryAmplitude / 250000) (c := 3 / 25000)
    (mul_nonneg (by norm_num) allowance_pos.le) (mul_nonneg (by norm_num) allowance_pos.le)
    (div_nonneg delivery_pos.le (by norm_num)) (by norm_num)
    (fun a ↦ naive_prepared_values Q a.1 a.2.1)
    (fun r hr a ↦ (abs_sub _ _).trans (by
      have h1 := Q.noise r ⟨ha.trans hr.1, hr.2.trans htH⟩ (.inr (.inr a))
      have h2 := Q.noise ready ⟨ha, ht.1.trans htH⟩ (.inr (.inr a))
      simp only [billedRow, valueRow] at h1 h2 ⊢
      linarith only [h1, h2]))
    (fun r hr a ↦ hd hr a) (i, b, ())
  have h1 := mul_le_mul_of_nonneg_left hexp
    (show 0 ≤ 2 * innovationAllowance + 2 * innovationAllowance by
      nlinarith only [allowance_pos.le])
  have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hexp 1)
    (div_nonneg delivery_pos.le (by norm_num) : 0 ≤ deliveryAmplitude / 250000)
  change |(G).v t i b ()| ≤ _ at hh
  norm_num [innovationAllowance, deliveryAmplitude] at hh h1 h2 ⊢
  nlinarith only [hh, h1, h2]

theorem naive_first_surprise (b : Fin 2) :
    0 < assembledResidual (G).data ((G).input (ready + 1 / 10))
      ((G).state (ready + 1 / 10)) () b := by
  have ht : ready + 1 / 10 ∈ Icc (0 : ℝ) horizon := by norm_num [ready, horizon]
  have hc := correction_bound ((G).state (ready + 1 / 10))
    (div_nonneg delivery_pos.le (by norm_num) : 0 ≤ deliveryAmplitude / 1000)
    (fun i ↦ (Q.caps (ready + 1 / 10) ht i).1)
    (fun i ↦ (Q.caps (ready + 1 / 10) ht i).2)
    (naive_first_values Q (show ready + 1 / 10 ∈ Icc ready (ready + 3 / 10) by
      constructor <;> linarith)) b
  change 0 < assembledResidual (canonicalPresenceData (mind deliveryAmplitude fixedNoise).drift)
    ((G).input (ready + 1 / 10)) ((G).state (ready + 1 / 10)) () b
  rw [residual_eq deliveryAmplitude fixedNoise ((G).input (ready + 1 / 10))
    ((G).state (ready + 1 / 10)) ((G).realPath (ready + 1 / 10)).property,
    Q.primary (ready + 1 / 10) ht b, ite_eq_right (by norm_num [ready])]
  have hl := (abs_le.mp hc).1
  norm_num [deliveryAmplitude] at hl ⊢
  linarith only [hl]

theorem naive_first_trace (hn : w.1.val ≠ 0) :
    let j : Fin w.1.val := ⟨0, Nat.pos_of_ne_zero hn⟩
    0 < (G).r (ready + 1 / 10) (letter (w.2 j)) () := by
  let j : Fin w.1.val := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hj : aperture j.val = ready := by simp [j, aperture]
  have hr := trace_lower_from G (letter (w.2 j)) ()
    (by norm_num [ready] : (0 : ℝ) ≤ ready + 1 / 20)
    (by linarith : ready + 1 / 20 ≤ ready + 1 / 10)
    (c := 1 / 5) (by
      rw [(physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
        (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 0 w) ω).2.2.2.1]
      norm_num) (by
      intro s hs
      have hh := offered_active Q j (t := s) ⟨by rw [hj]; exact hs.1,
        by rw [hj]; linarith only [hs.2]⟩
      exact (by norm_num : (1 / 5 : ℝ) ≤ 209 / 1000).trans hh.le)
  rw [(physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 0 w) ω).2.2.2.1] at hr
  have hr0 := (Q.caps (ready + 1 / 20) (by norm_num [ready, horizon]) (letter (w.2 j))).2.1
  have he : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have he0 := (Real.exp_pos (-(1 / 2 : ℝ))).le
  norm_num at hr
  dsimp only [PhysicalGlobalData.r] at hr0 ⊢
  nlinarith only [hr, hr0, he, he0]

theorem naive_first_learned_writers (hn : w.1.val ≠ 0) (b : Fin 2) :
    let j : Fin w.1.val := ⟨0, Nat.pos_of_ne_zero hn⟩
    0 < assembledDrift (G).data ((G).input (ready + 1 / 10)) ((G).pulse (ready + 1 / 10))
      ((G).state (ready + 1 / 10)) (valueRow (letter (w.2 j), b, ())) := by
  dsimp only
  rw [value_writer_formula]
  have hη : 0 < (if b = 0 then (1 / 10 ^ 6 : ℝ) else 2 / 10 ^ 6) := by
    split_ifs <;> norm_num
  exact mul_pos (mul_pos (naive_first_trace Q hn) hη) (naive_first_surprise Q b)

end
end MindFormal.A617PaperConsumers.Formation
