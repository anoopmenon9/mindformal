import MindFormal.Example.A617PaperConsumers.BankDoses
set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Six operation queries, the positive-consequent refusal, and the four
single-cue refusals for the two joint operations. No query computes a conjunction. -/
def queryMask : Fin 11 → Finset (Fin 32) :=
  ![{6}, {8, 9}, {10}, {11}, {12, 13}, {14}, {7}, {8}, {9}, {12}, {13}]
def queryVector (q : Fin 11) (i : Fin 32) : ℝ := if i ∈ queryMask q then 1 / 4 else 0

def queryPool (q : Fin 11) : ℝ := 1 + (queryMask q).card / 4

def queryActivity (q : Fin 11) (i : Fin 32) : ℝ :=
  if i ∈ queryMask q then (1 / 4) / queryPool q - g else 0

def command (reverse : Bool) (r : Fin 6) : Fin 32 :=
  if reverse then ⟨5 - r.val, by omega⟩ else ⟨r.val, by omega⟩

def queryCharge (reverse : Bool) (q : Fin 11) (r : Fin 6) : ℝ :=
  ∑ j, firstOrderMatrix reverse (command reverse r) j * queryActivity q j

/-- Every finite query uses one or two separately sensed cues. -/
theorem query_pool_bounds (q : Fin 11) : 5 / 4 ≤ queryPool q ∧ queryPool q ≤ 3 / 2 := by
  fin_cases q <;> norm_num [queryPool, queryMask]


theorem query_mask_range (q : Fin 11) (i : Fin 32) (hi : i ∈ queryMask q) :
    6 ≤ i.val ∧ i.val ≤ 14 := by
  fin_cases q <;> norm_num [queryMask] at hi <;>
    rcases hi with rfl | rfl <;> norm_num

theorem command_range (reverse : Bool) (r : Fin 6) : (command reverse r).val < 6 := by
  cases reverse <;> dsimp [command] <;> omega

theorem query_activity_model (q : Fin 11) : normalizedTarget 1 g (queryVector q) = queryActivity q
    := by
  have hs : (∑ i, queryVector q i) = (queryMask q).card / 4 := by
    simp [queryVector, div_eq_mul_inv]
  have hp : 0 < (1 / 4) / queryPool q - g := by
    fin_cases q <;> norm_num [queryPool, queryMask, g]
  ext i
  unfold normalizedTarget pool
  rw [hs]
  by_cases hi : i ∈ queryMask q
  · simpa [queryVector, queryActivity, hi, queryPool] using max_eq_left hp.le
  · simp [queryVector, queryActivity, hi, show (0 : ℝ) ≤ g by norm_num]

theorem query_command_zero (reverse : Bool) (r : Fin 6) (q : Fin 11) :
    queryActivity q (command reverse r) = 0 := by
  have hn : command reverse r ∉ queryMask q := by
    intro h
    have := query_mask_range q _ h
    have := command_range reverse r
    omega
  simp [queryActivity, hn]

theorem query_old_zero (k : Fin 12) (q : Fin 11) :
    queryActivity q (oldFiller k) = 0 := by
  have hn : oldFiller k ∉ queryMask q := by
    intro h
    have hh := query_mask_range q _ h
    dsimp [oldFiller] at hh
    omega
  simp [queryActivity, hn]

theorem teaching_target_expanded (reverse : Bool) (k : Fin 12) (i : Fin 32) :
    normalizedTarget 1 g (teachingVector reverse k) i =
      (if i = taughtCommand reverse k then 10 / 31 - g else 0) +
      (if i = taughtCue k then 10 / 31 - g else 0) +
      (if i = oldFiller k then 1 / 31 - g else 0) := by
  rw [teaching_vector_target]
  have hc := command_ne_cue reverse k
  have hf := command_ne_filler reverse k
  have hq := cue_ne_filler k
  by_cases h1 : i = taughtCommand reverse k <;> by_cases h2 : i = taughtCue k <;>
    by_cases h3 : i = oldFiller k <;> simp_all

theorem command_of_teaching (reverse : Bool) (k : Fin 12) :
    taughtCommand reverse k = command reverse ⟨k.val / 2, by omega⟩ := rfl

theorem teaching_query_overlap (reverse : Bool) (q : Fin 11) (k : Fin 12) :
    (∑ j, normalizedTarget 1 g (teachingVector reverse k) j * queryActivity q j) =
      (10 / 31 - g) * queryActivity q (taughtCue k) := by
  simp_rw [teaching_target_expanded, add_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [command_of_teaching, query_command_zero, query_old_zero]
  ring

theorem teaching_command_coefficient (reverse : Bool) (r : Fin 6) (k : Fin 12) :
    (1 - β) * teachingVector reverse k (command reverse r) +
      β * normalizedTarget 1 g (teachingVector reverse k) (command reverse r) =
      if k.val / 2 = r.val then (1 - β) + β * (10 / 31 - g) else 0 := by
  have hcmd : command reverse r = taughtCommand reverse k ↔ k.val / 2 = r.val := by
    cases reverse <;> simp only [command, taughtCommand, Bool.false_eq_true, ↓reduceIte,
        Fin.mk.injEq]
    <;> omega
  have hc : command reverse r ≠ taughtCue k := by
    intro he
    have hh := command_range reverse r
    have hq : 6 ≤ (taughtCue k).val := by fin_cases k <;> norm_num [taughtCue]
    rw [he] at hh
    omega
  have hf : command reverse r ≠ oldFiller k := by
    intro he
    have hh := command_range reverse r
    rw [he] at hh
    dsimp [oldFiller] at hh
    omega
  rw [teaching_vector_target]
  simp only [teachingVector, hc, hf, or_false]
  by_cases h : k.val / 2 = r.val <;> simp [hcmd, h]

def singleWeight : ℝ := m * (10 / 31 - g) * ((1 - β) + β * (10 / 31 - g))

theorem query_count_form (reverse : Bool) (q : Fin 11) (r : Fin 6) :
    queryCharge reverse q r =
      ∑ k : Fin 12, if k.val / 2 = r.val ∧ taughtCue k ∈ queryMask q then
        singleWeight * ((1 / 4) / queryPool q - g) else 0 := by
  unfold queryCharge firstOrderMatrix
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have he : (∑ j, m * normalizedTarget 1 g (teachingVector reverse k) j *
      ((1 - β) * teachingVector reverse k (command reverse r) +
        β * normalizedTarget 1 g (teachingVector reverse k) (command reverse r)) * queryActivity q
            j) =
      m * ((1 - β) * teachingVector reverse k (command reverse r) +
        β * normalizedTarget 1 g (teachingVector reverse k) (command reverse r)) *
        (∑ j, normalizedTarget 1 g (teachingVector reverse k) j * queryActivity q j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _; ring
  rw [he, teaching_query_overlap, teaching_command_coefficient]
  by_cases h : k.val / 2 = r.val <;> by_cases hq : taughtCue k ∈ queryMask q
    <;> simp [h, hq, queryActivity, singleWeight, mul_assoc, mul_comm, mul_left_comm]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in -- The 66 query charges expand twelve teaching rows.
/-- Exact full first-order matrix charges certify every correct operation
and all joint/positive refusals, for both sensed teaching directions. -/
theorem query_gap (reverse : Bool) (q : Fin 11) (r : Fin 6) :
    (q.val = r.val →
      6 / 10 ^ 23 < queryCharge reverse q r / queryPool q - g) ∧
    (q.val ≠ r.val →
      queryCharge reverse q r / queryPool q + 5 / 10 ^ 23 < g) := by
  rw [query_count_form]
  fin_cases q <;> fin_cases r <;>
    norm_num [singleWeight, taughtCue, queryPool, queryMask, β, g, m, Fin.sum_univ_succ]

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
