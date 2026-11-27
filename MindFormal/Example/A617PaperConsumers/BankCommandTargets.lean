import MindFormal.Example.A617PaperConsumers.BankSensory
set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set MeasureTheory Page
open scoped BigOperators NNReal

def predictionTolerance : ℝ := 1 / 10 ^ 28

theorem query_charge_nonneg (reverse : Bool) (q : Fin 11) (c : Fin 6) :
    0 ≤ queryCharge reverse q c :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (firstOrder_bounds reverse _ j).1
    (query_activity_bounds q j).1

theorem command_prediction_upper (reverse : Bool) (q : Fin 11) (c : Fin 6)
    (z : MindState (Fin 32) 2 (Fin 2) Unit) (hz : PhysicalMindState z)
    (hx : ∀ j, mindActivity z j ≤ 1)
    (hupper : ∀ j, mindActivity z j ≤ queryActivity q j + sensoryError)
    (hW : ∀ j, |mindRelation z (command reverse c) j -
      firstOrderMatrix reverse (command reverse c) j| ≤ acquisitionError) :
    (∑ j, mindRelation z (command reverse c) j * mindActivity z j) ≤
      queryCharge reverse q c + predictionTolerance := by
  have hb j : mindRelation z (command reverse c) j * mindActivity z j -
      firstOrderMatrix reverse (command reverse c) j * queryActivity q j ≤
        acquisitionError + 12 * m * sensoryError := by
    have hmat := firstOrder_bounds reverse (command reverse c) j
    have he := (abs_le.mp (hW j)).2
    have hx' : mindActivity z j - queryActivity q j ≤ sensoryError := by
      linarith only [hupper j]
    calc
      _ = (mindRelation z (command reverse c) j -
          firstOrderMatrix reverse (command reverse c) j) * mindActivity z j +
          firstOrderMatrix reverse (command reverse c) j * (mindActivity z j - queryActivity q j)
              := by ring
      _ ≤ acquisitionError * 1 + (12 * m) * sensoryError := add_le_add
        ((mul_le_mul_of_nonneg_right he (hz.1 j)).trans
          (mul_le_mul_of_nonneg_left (hx j) (by norm_num [acquisitionError])))
        ((mul_le_mul_of_nonneg_left hx' hmat.1).trans
          (mul_le_mul_of_nonneg_right hmat.2 (by norm_num [sensoryError])))
      _ = _ := by ring
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hb j)
  rw [Finset.sum_sub_distrib] at hs
  change (∑ j, mindRelation z (command reverse c) j * mindActivity z j) - queryCharge reverse q c
      ≤ _ at hs
  have hn : (∑ _j : Fin 32, (acquisitionError + 12 * m * sensoryError)) < predictionTolerance := by
    norm_num [acquisitionError, m, sensoryError, predictionTolerance]
  exact (sub_le_iff_le_add.mp (hs.trans hn.le)).trans_eq (add_comm _ _)

theorem command_prediction_close (reverse : Bool) (q : Fin 11) (c : Fin 6)
    (z : MindState (Fin 32) 2 (Fin 2) Unit) (hz : PhysicalMindState z)
    (hx : ∀ j, mindActivity z j ≤ 1)
    (hclose : ∀ j, |mindActivity z j - queryActivity q j| ≤ sensoryError)
    (hW : ∀ j, |mindRelation z (command reverse c) j -
      firstOrderMatrix reverse (command reverse c) j| ≤ acquisitionError) :
    |(∑ j, mindRelation z (command reverse c) j * mindActivity z j) -
      queryCharge reverse q c| ≤ predictionTolerance := by
  have hb j : |mindRelation z (command reverse c) j * mindActivity z j -
      firstOrderMatrix reverse (command reverse c) j * queryActivity q j| ≤
        acquisitionError + 12 * m * sensoryError := by
    have hmat := firstOrder_bounds reverse (command reverse c) j
    have hxa : |mindActivity z j| ≤ 1 := by rw [abs_of_nonneg (hz.1 j)]; exact hx j
    rw [show mindRelation z (command reverse c) j * mindActivity z j -
        firstOrderMatrix reverse (command reverse c) j * queryActivity q j =
        (mindRelation z (command reverse c) j - firstOrderMatrix reverse (command reverse c) j) *
          mindActivity z j + firstOrderMatrix reverse (command reverse c) j *
            (mindActivity z j - queryActivity q j) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hmat.1]
    have hh := add_le_add
      (mul_le_mul (hW j) hxa (abs_nonneg _) (by norm_num [acquisitionError]))
      (mul_le_mul hmat.2 (hclose j) (abs_nonneg _) (by norm_num [m]))
    simpa only [mul_one, mul_assoc] using hh
  rw [queryCharge, ← Finset.sum_sub_distrib]
  have hh := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hb j))
  exact hh.trans (by norm_num [acquisitionError, m, sensoryError, predictionTolerance])

/-- The finite CN2 gaps pay both the command numerator error and the entire
pool error. Every wrong command is clipped throughout the query. -/
theorem command_target_margins (reverse : Bool) (q : Fin 11) (c : Fin 6)
    (J : Fin 32 → ℝ) (hJ : 0 ≤ J)
    (hpool : |pool 1 J - queryPool q| ≤ sensoryError)
    (hupper : J (command reverse c) ≤ queryCharge reverse q c + predictionTolerance + 3 * ε) :
    (q.val ≠ c.val → normalizedTarget 1 g J (command reverse c) = 0) ∧
    (q.val = c.val →
      queryCharge reverse q c - predictionTolerance ≤ J (command reverse c) →
      (4 / 10 ^ 23 : ℝ) ≤ normalizedTarget 1 g J (command reverse c)) := by
  have hp : 0 < pool 1 J := pool_pos 1 J (by norm_num) hJ
  have hqp : 0 < queryPool q := lt_of_lt_of_le (by norm_num) (query_pool_bounds q).1
  have hpbound := abs_le.mp hpool
  have hQ : 1 ≤ queryPool q := by linarith [(query_pool_bounds q).1]
  constructor
  · intro hne
    have hg := (query_gap reverse q c).2 hne
    have hg' : queryCharge reverse q c + (5 / 10 ^ 23) * queryPool q < g * queryPool q := by
      have hh : (queryCharge reverse q c + (5 / 10 ^ 23) * queryPool q) / queryPool q < g := by
        simpa only [add_div, mul_div_cancel_right₀ _ hqp.ne'] using hg
      exact (div_lt_iff₀ hqp).mp hh
    have hnum : predictionTolerance + 3 * ε + g * sensoryError < (5 / 10 ^ 23 : ℝ) := by
      norm_num [predictionTolerance, ε, g, sensoryError]
    have hraw : J (command reverse c) ≤ g * pool 1 J := by
      have hl := mul_le_mul_of_nonneg_left hpbound.1 (show 0 ≤ g by norm_num [g])
      have hq := mul_le_mul_of_nonneg_left hQ (by norm_num : (0 : ℝ) ≤ 5 / 10 ^ 23)
      calc
        J (command reverse c) ≤ queryCharge reverse q c + predictionTolerance + 3 * ε := hupper
        _ ≤ queryCharge reverse q c + 5 / 10 ^ 23 - g * sensoryError := by
          linarith only [hnum]
        _ ≤ queryCharge reverse q c + (5 / 10 ^ 23) * queryPool q - g * sensoryError := by
          linarith only [hq]
        _ ≤ g * queryPool q - g * sensoryError := by linarith only [hg']
        _ ≤ g * pool 1 J := by nlinarith only [hl]
    apply max_eq_right
    exact sub_nonpos.mpr ((div_le_iff₀ hp).mpr hraw)
  · intro he hlower
    have hg := (query_gap reverse q c).1 he
    have hg' : (g + 6 / 10 ^ 23) * queryPool q < queryCharge reverse q c :=
      (lt_div_iff₀ hqp).mp (by linarith only [hg])
    have hnum : predictionTolerance + (g + 4 / 10 ^ 23) * sensoryError < (2 / 10 ^ 23 : ℝ) := by
      norm_num [predictionTolerance, g, sensoryError]
    have hl := mul_le_mul_of_nonneg_left hpbound.2
      (show 0 ≤ g + 4 / 10 ^ 23 by norm_num [g])
    have hq := mul_le_mul_of_nonneg_left hQ (by norm_num : (0 : ℝ) ≤ 2 / 10 ^ 23)
    have hraw : (g + 4 / 10 ^ 23) * pool 1 J ≤ J (command reverse c) := by
      nlinarith only [hg', hlower, hnum, hl, hq]
    apply (le_max_left _ _).trans'
    have hh := (le_div_iff₀ hp).mpr hraw
    linarith only [hh]

variable {Ω : Type*} [MeasurableSpace Ω]
  (noise : ℝ) (hnoise_pos : 0 < noise) (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (H : ℝ≥0) (W : ConstructedWorld (mind noise) B) (ω : Ω)
local notation "G" => StateExperiment.supportHistory (experimentWorld noise hnoise_pos B hB H W) ω

theorem raw_formula (t : ℝ) (i : Fin 32) :
    (G).J t i = max (drive ε ((G).input t i) ((G).pulse t i) (mindValue ((G).state t) i) +
      ∑ j, mindRelation ((G).state t) i j * mindActivity ((G).state t) j) 0 := by
  have hd : (G).data = canonicalPresenceData (mind noise).drift := rfl
  unfold PhysicalGlobalData.J
  rw [hd]
  norm_num [assembledInputs, rawInput, canonicalPresenceData, mind, base,
    RationalMind.toInstance, EquationInstance.drift, positivePartTransform, oneContentDriftData]

theorem query_pool_close (q : Fin 11) (t : ℝ)
    (hx : ∀ i, mindActivity ((G).state t) i ≤ 1)
    (hcap : ∀ i j, |mindRelation ((G).state t) i j| ≤ relationCap)
    (hret : ∀ i, |(G).input t i - queryVector q i| ≤ ε) :
    |pool 1 ((G).J t) - queryPool q| ≤ sensoryError := by
  have he i := input_perturbation noise ((G).state t) ((G).input t) (queryVector q)
    ((G).pulse t) ((G).realPath t).property hx hcap ((G).input_nonneg t)
    (by intro j; unfold queryVector; split_ifs <;> norm_num) hret ((G).pulse_mem t) i
  rw [ ← query_pool_formula, pool, pool, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  have hh := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ he i))
  exact hh.trans (by norm_num [roleRawError, relationCap, ε, sensoryError])

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
