import MindFormal.Example.A617PaperConsumers.BankBlank
set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set MeasureTheory Page
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def sensoryError : ℝ := 1 / 10 ^ 14
def targetTolerance : ℝ := 2 / 10 ^ 15

theorem query_activity_bounds (q : Fin 11) (i : Fin 32) :
    0 ≤ queryActivity q i ∧ queryActivity q i ≤ 1 := by
  have hh := normalizedTarget_bounds 1 g (queryVector q) i
    (by norm_num) (by norm_num) (by norm_num [g]) (by
      intro j; unfold queryVector; split_ifs <;> norm_num)
  rw [query_activity_model] at hh
  exact ⟨hh.1, by linarith [show 0 ≤ g by norm_num [g]]⟩

theorem query_pool_formula (q : Fin 11) : pool 1 (queryVector q) = queryPool q := by
  simp [pool, queryVector, queryPool, Finset.sum_ite_mem]
  ring

theorem firstOrder_bounds (reverse : Bool) (i j : Fin 32) :
    0 ≤ firstOrderMatrix reverse i j ∧ firstOrderMatrix reverse i j ≤ 12 * m := by
  have hm0 := m_pos.le
  have hh (k : Fin 12) :
      0 ≤ normalizedTarget 1 g (teachingVector reverse k) j *
        ((1 - β) * teachingVector reverse k i + β * normalizedTarget 1 g (teachingVector reverse
            k) i) ∧
      normalizedTarget 1 g (teachingVector reverse k) j *
        ((1 - β) * teachingVector reverse k i + β * normalizedTarget 1 g (teachingVector reverse
            k) i) ≤ 1 := by
    have htarget l := normalizedTarget_bounds 1 g (teachingVector reverse k) l
      (by norm_num) (by norm_num) (by norm_num [g])
      (fun r ↦ (teaching_vector_bounds reverse k r).1)
    have hg : 0 ≤ g := by norm_num [g]
    have hc : 0 ≤ (1 - β) * teachingVector reverse k i +
        β * normalizedTarget 1 g (teachingVector reverse k) i ∧
        (1 - β) * teachingVector reverse k i + β * normalizedTarget 1 g (teachingVector reverse k)
            i ≤ 1 := by
      have hb : 0 ≤ β := by norm_num [β]
      have hb' : 0 ≤ 1 - β := by norm_num [β]
      constructor
      · exact add_nonneg (mul_nonneg hb' (teaching_vector_bounds reverse k i).1)
          (mul_nonneg hb (htarget i).1)
      · calc
          _ ≤ (1 - β) * 1 + β * 1 := add_le_add
            (mul_le_mul_of_nonneg_left (teaching_vector_bounds reverse k i).2 hb')
            (mul_le_mul_of_nonneg_left ((htarget i).2.le.trans (sub_le_self 1 hg)) hb)
          _ = 1 := by ring
    exact ⟨mul_nonneg (htarget j).1 hc.1,
      (mul_le_mul (show normalizedTarget 1 g (teachingVector reverse k) j ≤ 1 by
        linarith [htarget j]) hc.2 hc.1 (by norm_num)).trans_eq (by ring)⟩
  constructor
  · apply Finset.sum_nonneg
    intro k _
    have := mul_nonneg hm0 (hh k).1
    simpa only [mul_assoc] using this
  · calc
      _ ≤ ∑ _k : Fin 12, m := Finset.sum_le_sum fun k _ ↦ by
        simpa only [mul_assoc, mul_one] using mul_le_mul_of_nonneg_left (hh k).2 hm0
      _ = _ := by simp

variable {Ω : Type*} [MeasurableSpace Ω]
  (noise : ℝ) (hnoise_pos : 0 < noise) (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (H : ℝ≥0) (W : ConstructedWorld (mind noise) B) (ω : Ω)
local notation "G" => StateExperiment.supportHistory (experimentWorld noise hnoise_pos B hB H W) ω

theorem query_target_close (q : Fin 11) (t : ℝ)
    (hx : ∀ i, mindActivity ((G).state t) i ≤ 1)
    (hcap : ∀ i j, |mindRelation ((G).state t) i j| ≤ relationCap)
    (hret : ∀ i, |(G).input t i - queryVector q i| ≤ ε) (i : Fin 32) :
    |(G).target i t - queryActivity q i| ≤ targetTolerance := by
  have hh := role_target_bound noise ((G).state t) ((G).input t) (queryVector q)
    ((G).pulse t) ((G).realPath t).property hx hcap ((G).input_nonneg t)
    (by intro j; unfold queryVector; split_ifs <;> norm_num) hret ((G).pulse_mem t) i
  rw [query_activity_model] at hh
  rw [target_as_normalized noise hnoise_pos B hB H W ω]
  exact hh.trans (by norm_num [roleTargetError, roleRawError, relationCap, ε, targetTolerance])

/-- Every sensory coordinate approaches the query target before a return.
The upper bound holds from the actual cut, including its entering tail;
the two-sided bound holds after .01 time units. -/
theorem query_activity_close (q : Fin 11) {t : ℝ}
    (ht : (ready : ℝ) ≤ t) (ht25 : t ≤ 25)
    (hstart : ∀ i, mindActivity ((G).state ready) i ≤ 1 / 10 ^ 40)
    (hcaps : ∀ s ∈ Icc (ready : ℝ) t,
      (∀ i, mindActivity ((G).state s) i ≤ 1) ∧
      (∀ i, mindTrace ((G).state s) i () ≤ 1) ∧
      (∀ i j, |mindRelation ((G).state s) i j| ≤ relationCap))
    (hreturn : ∀ s ∈ Ioc (ready : ℝ) t, ∀ i, |(G).input s i - queryVector q i| ≤ ε)
    (hx : ∀ s ∈ Icc (0 : ℝ) 25, ∀ i,
      |(G).driver s.toNNReal (.inr (.inl i))| ≤ noiseBudget) :
    (∀ i, mindActivity ((G).state t) i ≤ queryActivity q i + sensoryError) ∧
    ((ready : ℝ) + 1 / 100 ≤ t → ∀ i,
      |mindActivity ((G).state t) i - queryActivity q i| ≤ sensoryError) := by
  have hTol : 0 ≤ targetTolerance := by norm_num [targetTolerance]
  have hν := (physical_constants noise hnoise_pos B hB H W ω).1
  have he1 : Real.exp (-ν * (t - ready)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have hν0 : 0 ≤ ν := by norm_num [ν]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν0) (sub_nonneg.mpr ht))
  have hn i := (G).activity_from_bounds i ready.coe_nonneg ht
    (lo := max (queryActivity q i - targetTolerance) 0)
    (hi := queryActivity q i + targetTolerance) (b := 2 * noiseBudget)
    (le_max_right _ _) (by linarith [(query_activity_bounds q i).1])
    (max_le (by linarith) (by linarith [(query_activity_bounds q i).1]))
    (by norm_num [noiseBudget]) (by
      intro s hs
      have hc := hcaps s ⟨hs.1.le, hs.2⟩
      have hb := abs_le.mp (query_target_close noise hnoise_pos B hB H W ω q s
        hc.1 hc.2.2 (hreturn s hs) i)
      exact ⟨max_le (by linarith [hb.1]) ((G).target_bounds i s).1, by linarith [hb.2]⟩)
    (fun s hs ↦ driver_increment noise hnoise_pos B hB H W ω
      (by norm_num [ready]) ⟨ready.coe_nonneg.trans hs.1, hs.2.trans ht25⟩ hx i)
  have hupper i : mindActivity ((G).state t) i ≤ queryActivity q i + sensoryError := by
    have hh := (hn i).2
    rw [hν] at hh
    dsimp only [referenceActivity] at hh
    rw [sub_mul] at hh
    have hqa := query_activity_bounds q i
    have hx0 := ((G).realPath ready).property.1 i
    have he0 := (Real.exp_pos (-ν * (t - ready))).le
    have hs := mul_le_mul_of_nonneg_right (hstart i) he0
    have hs' := mul_le_mul_of_nonneg_left he1 (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 40)
    have hprod := mul_nonneg (show 0 ≤ queryActivity q i + targetTolerance by linarith) he0
    have hnum : targetTolerance + (1 / 10 ^ 40 : ℝ) + 4 * noiseBudget < sensoryError := by
      norm_num [targetTolerance, noiseBudget, sensoryError]
    calc
      _ ≤ queryActivity q i + targetTolerance +
          (mindActivity ((G).state ready) i * Real.exp (-ν * (t - ready)) -
            (queryActivity q i + targetTolerance) * Real.exp (-ν * (t - ready))) + 4 * noiseBudget
                := by
        convert hh using 1
        ring
      _ ≤ queryActivity q i + targetTolerance +
          mindActivity ((G).state ready) i * Real.exp (-ν * (t - ready)) + 4 * noiseBudget :=
        add_le_add_left (add_le_add_right (sub_le_self _ hprod) _) _
      _ ≤ queryActivity q i + targetTolerance + (1 / 10 ^ 40 : ℝ) + 4 * noiseBudget :=
        add_le_add_left (add_le_add_right (hs.trans (by simpa only [mul_one] using hs')) _) _
      _ = queryActivity q i + (targetTolerance + (1 / 10 ^ 40 : ℝ) + 4 * noiseBudget) := by ring
      _ ≤ queryActivity q i + sensoryError := add_le_add_right hnum.le _
  refine ⟨hupper, ?_⟩
  intro hdelay i
  have he : Real.exp (-ν * (t - ready)) ≤ (1 / 10 ^ 90 : ℝ) := by
    have hsmall : Real.exp (-ν * (t - ready)) ≤ 1 / (1 + ν / 100) := by
      apply (Real.exp_le_exp.mpr (show - ν * (t - ready) ≤ -(ν / 100) by
        have hν0 : 0 ≤ ν := by norm_num [ν]
        nlinarith [mul_le_mul_of_nonneg_left hdelay hν0])).trans
      rw [Real.exp_neg]
      have hh : 1 + ν / 100 ≤ Real.exp (ν / 100) := by
        linarith only [Real.add_one_le_exp (ν / 100)]
      simpa only [one_div] using one_div_le_one_div_of_le
        (by norm_num [ν] : 0 < 1 + ν / 100) hh
    exact hsmall.trans (by norm_num [ν])
  have hlo : max (queryActivity q i - targetTolerance) 0 ≤ 1 :=
    max_le (by linarith [(query_activity_bounds q i).2]) (by norm_num)
  have hδ : queryActivity q i - targetTolerance ≤ max (queryActivity q i - targetTolerance) 0 :=
    le_max_left _ _
  have hh := (hn i).1
  rw [hν] at hh
  dsimp only [referenceActivity] at hh
  rw [sub_mul] at hh
  have he0 := (Real.exp_pos (-ν * (t - ready))).le
  have hprod := mul_le_mul hlo he he0 (by norm_num : (0 : ℝ) ≤ 1)
  have hxprod : 0 ≤ mindActivity ((G).state ready) i * Real.exp (-ν * (t - ready)) :=
    mul_nonneg (((G).realPath ready).property.1 i) he0
  have hnum : targetTolerance + (1 / 10 ^ 90 : ℝ) + 4 * noiseBudget < sensoryError := by
    norm_num [targetTolerance, noiseBudget, sensoryError]
  have hsmall : max (queryActivity q i - targetTolerance) 0 * Real.exp (-ν * (t - ready)) ≤
      (1 / 10 ^ 90 : ℝ) := by simpa only [one_mul] using hprod
  have hlow : queryActivity q i - sensoryError ≤ mindActivity ((G).state t) i := by
    calc
      _ ≤ queryActivity q i - (targetTolerance + (1 / 10 ^ 90 : ℝ) + 4 * noiseBudget) :=
        sub_le_sub_left hnum.le _
      _ = (queryActivity q i - targetTolerance) - (1 / 10 ^ 90 : ℝ) - 4 * noiseBudget := by ring
      _ ≤ max (queryActivity q i - targetTolerance) 0 - (1 / 10 ^ 90 : ℝ) - 4 * noiseBudget :=
        sub_le_sub_right (sub_le_sub_right hδ _) _
      _ ≤ max (queryActivity q i - targetTolerance) 0 -
          max (queryActivity q i - targetTolerance) 0 * Real.exp (-ν * (t - ready)) - 4 *
              noiseBudget :=
        sub_le_sub_right (sub_le_sub_left hsmall _) _
      _ ≤ max (queryActivity q i - targetTolerance) 0 +
          (mindActivity ((G).state ready) i * Real.exp (-ν * (t - ready)) -
            max (queryActivity q i - targetTolerance) 0 * Real.exp (-ν * (t - ready))) - 4 *
                noiseBudget := by
        convert sub_le_sub_right (add_le_add_left hxprod
          (max (queryActivity q i - targetTolerance) 0 -
            max (queryActivity q i - targetTolerance) 0 * Real.exp (-ν * (t - ready))))
          (4 * noiseBudget) using 1 <;> ring
      _ ≤ _ := by convert hh using 1; ring
  exact abs_le.mpr ⟨by linarith only [hlow], by linarith only [hupper i]⟩

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
