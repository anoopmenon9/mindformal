import MindFormal.Equations.CompanionNoisePilot.Completion
import MindFormal.Tools.CompanionNoisePilot.PoolBounds
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
open Set
open scoped BigOperators

/-- Enlarged proof walls; the native estimates will imply the sharper
printed bounds. These walls are used only in a first-exit argument. -/
structure PoolBox (s : MindState (Fin 2) 2 Unit Unit) (a : ℝ) : Prop where
  activity : ∀ i, 0 ≤ mindActivity s i ∧ mindActivity s i ≤ 451 / 500
  trace : ∀ i, 0 ≤ mindTrace s i () ∧ mindTrace s i () ≤ 451 / 500
  receiver : mindActivity s 1 ≤ 3 / 1000
  source_weights : ∀ j, |mindRelation s 0 j| ≤ a / 100
  incoming : |mindRelation s 1 0 - 1| ≤ 3 / 1000
  self : |mindRelation s 1 1| ≤ 3 / 1000

theorem PoolBox.prediction {s : MindState (Fin 2) 2 Unit Unit} {a : ℝ}
    (B : PoolBox s a) (ha : 9 ≤ a) :
    |∑ l, mindRelation s 0 l * mindActivity s l| ≤ 181 / 20000 * a ∧
    |∑ l, mindRelation s 1 l * mindActivity s l| ≤ 181 / 200 := by
  have ha0 : 0 ≤ a := by linarith
  have hw : |mindRelation s 1 0| ≤ 1003 / 1000 := by
    have := abs_add_le (mindRelation s 1 0 - 1) 1
    rw [sub_add_cancel] at this
    norm_num at this
    linarith [B.incoming]
  simp only [Fin.sum_univ_two]
  constructor
  · calc
      _ ≤ |mindRelation s 0 0 * mindActivity s 0| +
          |mindRelation s 0 1 * mindActivity s 1| := abs_add_le _ _
      _ ≤ a / 100 * (451 / 500) + a / 100 * (3 / 1000) := by
        simp only [abs_mul, abs_of_nonneg (B.activity 0).1, abs_of_nonneg (B.activity 1).1]
        exact add_le_add
          (mul_le_mul (B.source_weights 0) (B.activity 0).2 (B.activity 0).1 (by positivity))
          (mul_le_mul (B.source_weights 1) B.receiver (B.activity 1).1 (by positivity))
      _ = _ := by ring
  · calc
      _ ≤ |mindRelation s 1 0 * mindActivity s 0| +
          |mindRelation s 1 1 * mindActivity s 1| := abs_add_le _ _
      _ ≤ (1003 / 1000 : ℝ) * (451 / 500) + (3 / 1000 : ℝ) * (3 / 1000) := by
        simp only [abs_mul, abs_of_nonneg (B.activity 0).1, abs_of_nonneg (B.activity 1).1]
        exact add_le_add (mul_le_mul hw (B.activity 0).2 (B.activity 0).1 (by norm_num))
          (mul_le_mul B.self B.receiver (B.activity 1).1 (by norm_num))
      _ ≤ _ := by norm_num

theorem PoolBox.inputs {s : MindState (Fin 2) 2 Unit Unit} {a : ℝ}
    (B : PoolBox s a) (ha : 9 ≤ a) (q : Fin 2 → ℝ) (hq0 : q 0 = 1) (hq1 : q 1 = 0)
    (hr1 : mindTrace s 1 () ≤ 3 / 1000) :
    49 / 50 * a ≤ assembledInputs
      (pilotData 0 a (1 / 1000000) (1 / 1000) (1 / 10) (by norm_num) (by norm_num)) 0 q s 0 ∧
    assembledInputs
      (pilotData 0 a (1 / 1000000) (1 / 1000) (1 / 10) (by norm_num) (by norm_num)) 0 q s 1 ≤
      181 / 200 := by
  have hp := B.prediction ha
  rw [pilot_raw_zero, pilot_raw_zero, hq0, hq1]
  simp only [mul_one, mul_zero, zero_add]
  constructor
  · apply le_trans _ (le_max_left _ _)
    have := (abs_le.mp hp.1).1
    have := (B.trace 0).1
    linarith
  · apply max_le _ (by norm_num)
    have hp' : (∑ l, mindRelation s 1 l * mindActivity s l) ≤
        (1003 / 1000 : ℝ) * (451 / 500) + (3 / 1000 : ℝ) * (3 / 1000) := by
      have hw : mindRelation s 1 0 ≤ 1003 / 1000 := by linarith [(abs_le.mp B.incoming).2]
      simp only [Fin.sum_univ_two]
      have h0 := mul_le_mul hw (B.activity 0).2 (B.activity 0).1 (by norm_num)
      have h1 := mul_le_mul (abs_le.mp B.self).2 B.receiver (B.activity 1).1 (by norm_num)
      linarith
    linarith

theorem PoolBox.targets {s : MindState (Fin 2) 2 Unit Unit} {a : ℝ}
    (B : PoolBox s a) (ha : 9 ≤ a) (q : Fin 2 → ℝ) (hq0 : q 0 = 1) (hq1 : q 1 = 0)
    (hr1 : mindTrace s 1 () ≤ 3 / 1000) :
    let d := pilotData 0 a (1 / 1000000) (1 / 1000) (1 / 10) (by norm_num) (by norm_num)
    normalizedTarget d.activity.σ d.activity.g (assembledInputs d 0 q s) 1 = 0 ∧
      361 / 500 ≤ normalizedTarget d.activity.σ d.activity.g (assembledInputs d 0 q s) 0 := by
  let d : MindDriftData (Fin 2) 2 Unit Unit :=
    pilotData 0 a (1 / 1000000) (1 / 1000) (1 / 10) (by norm_num) (by norm_num)
  have hi := B.inputs ha q hq0 hq1 hr1
  have hn : 0 ≤ assembledInputs d 0 q s 1 := by
    rw [pilot_raw_zero]
    exact le_max_right _ _
  have hh := pool_targets ha hi.1 hn hi.2
  simpa only [d, normalizedTarget, pool, Fin.sum_univ_two, pilotData, pilotActivity, add_assoc]
    using hh

theorem PoolBox.writers {s : MindState (Fin 2) 2 Unit Unit} {a : ℝ}
    (B : PoolBox s a) (ha : 9 ≤ a) (q : Fin 2 → ℝ) (hq0 : q 0 = 1) (hq1 : q 1 = 0) :
    (∀ j, |assembledDrift
      (pilotData 0 a (1 / 1000000) (1 / 1000) (1 / 10) (by norm_num) (by norm_num))
      0 q s (.inl (0,j))| ≤ (1 / 1000000 : ℝ) * (47 / 100 * a + 41 / 100)) ∧
    (∀ j, |assembledDrift
      (pilotData 0 a (1 / 1000000) (1 / 1000) (1 / 10) (by norm_num) (by norm_num))
      0 q s (.inl (1,j))| ≤ (42 / 100000000 : ℝ)) := by
  have hp := B.prediction ha
  constructor
  · intro j
    rw [pilot_relation]
    exact source_writer_bound ha (B.activity 0).1 (B.activity 0).2
      (B.trace j).1 (B.trace j).2 (B.source_weights j) hp.1
      (by rw [hq0]; norm_num) (by rw [hq0])
  · intro j
    rw [pilot_relation, hq1, mul_zero, zero_sub]
    apply receiver_writer_bound (B.activity 1).1 B.receiver (B.trace j).1 (B.trace j).2 _ hp.2
    fin_cases j
    · change |mindRelation s 1 0| ≤ 1003 / 1000
      have hh := abs_add_le (mindRelation s 1 0 - 1) 1
      rw [sub_add_cancel] at hh
      norm_num at hh
      linarith [B.incoming]
    · exact B.self.trans (by norm_num)

end MindFormal.CompanionNoisePilot
