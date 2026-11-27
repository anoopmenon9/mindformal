import MindFormal.Tools.A695GamesRoles.CalendarMeasure

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.RetainedCalendar
noncomputable section
open Set MeasureTheory
open scoped BigOperators

theorem trainingMask_one {rate : ℝ} (hr : 0 < rate) {count j : ℕ}
    (hj : j < count) {t : ℝ} (ht : t ∈ trainingReceipt rate j) :
    trainingMask rate count t=1 := by
  rw [trainingMask,Finset.sum_eq_single j]
  · simp [windowWeight,ht]
  · intro k _ hkj
    have hn : t ∉ trainingReceipt rate k := fun hk ↦
      Set.disjoint_left.mp (training_disjoint hr hkj) hk ht
    simp [windowWeight,hn]
  · exact fun hn ↦ (hn (Finset.mem_range.mpr hj)).elim

theorem trainingMask_zero {rate : ℝ} {count : ℕ} {t : ℝ}
    (ht : ∀ j < count,t ∉ trainingReceipt rate j) : trainingMask rate count t=0 := by
  apply Finset.sum_eq_zero
  intro j hj
  simp [windowWeight,ht j (Finset.mem_range.mp hj)]

/-- The long training intervals carry the actual matched receipt. Only
the short calendar complement is charged, before the next free or
own-action exposure. No receipt after the query cut enters this bound. -/
theorem prefix_price {rate t : ℝ} (hr : 0 < rate) (count : ℕ) (hc : count ≤ 3)
    (ht : t ∈ Icc (freeTime rate count) (freeTime rate count+5))
    {kappa : ℝ → ℝ} {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hi : IntervalIntegrable kappa volume 0 t)
    (hb : ∀ s ∈ Icc 0 t,kappa s ∈ Icc (0 : ℝ) 28)
    (htrain : ∀ j < count,∀ s ∈ trainingReceipt rate j,kappa s=q) :
    (∫ s in (0:ℝ)..t,|kappa s-q|) ≤ 1000 := by
  have h0 : 0 ≤ t := by
    have hp := period_gt hr
    have hj := Nat.cast_nonneg (α:=ℝ) count
    dsimp [freeTime] at ht
    nlinarith [ht.1]
  have hm := trainingMask_integrable rate count 0 t
  have hbound : ∀ s ∈ Icc 0 t,|kappa s-q| ≤ 29*(1-trainingMask rate count s) := by
    intro s hs
    by_cases hh : ∃ j < count,s ∈ trainingReceipt rate j
    · obtain ⟨j,hj,hjs⟩ := hh
      rw [htrain j hj s hjs,trainingMask_one hr hj hjs]
      norm_num
    · have hn : ∀ j < count,s ∉ trainingReceipt rate j := fun j hj hs ↦ hh ⟨j,hj,hs⟩
      rw [trainingMask_zero hn]
      rw [abs_le]
      constructor <;> linarith [(hb s hs).1,(hb s hs).2,hq.1,hq.2]
  have hint := intervalIntegral.integral_mono_on h0 (hi.sub intervalIntegrable_const).abs
    ((intervalIntegrable_const.sub hm).const_mul 29) hbound
  have he : (∫ s in (0:ℝ)..t,29*(1-trainingMask rate count s))=
      29*(t-(count:ℝ)*duration rate) := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub intervalIntegrable_const hm,
      intervalIntegral.integral_const,trainingMask_integral hr count ht.1]
    simp
  rw [he] at hint
  have hcr : (count:ℝ) ≤ 3 := by exact_mod_cast hc
  have ht' : t-(count:ℝ)*duration rate ≤ 8*(count:ℝ)+5 := by
    dsimp [freeTime,period] at ht
    nlinarith [ht.2]
  linarith

/-- The same price also controls earlier cuts. The enclosing completed
training calendar is legitimate because its commitments are already
fixed; monotonicity only enlarges the nonnegative discrepancy integral. -/
theorem prefix_price_until {rate t : ℝ} (hr : 0 < rate) (count : ℕ) (hc : count ≤ 3)
    (_ht0 : 0 ≤ t) (ht : t ≤ freeTime rate count+5)
    {kappa : ℝ → ℝ} {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1)
    (hi : ∀ a b,IntervalIntegrable kappa volume a b)
    (hb : ∀ s ∈ Icc 0 (max t (freeTime rate count)),kappa s ∈ Icc (0:ℝ) 28)
    (htrain : ∀ j < count,∀ s ∈ trainingReceipt rate j,kappa s=q) :
    (∫ s in (0:ℝ)..t,|kappa s-q|) ≤ 1000 := by
  have hfn : 0 ≤ freeTime rate count := by
    dsimp [freeTime]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith [period_gt hr])
  have hprice := prefix_price hr count hc
    (show max t (freeTime rate count) ∈ Icc (freeTime rate count) (freeTime rate count+5) from
      ⟨le_max_right _ _,max_le ht (by linarith)⟩) hq (hi _ _) hb htrain
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (f:=fun s ↦ |kappa s-q|)
    ((hi 0 t).sub intervalIntegrable_const).abs
    ((hi t (max t (freeTime rate count))).sub intervalIntegrable_const).abs
  have hn : 0 ≤ ∫ s in t..max t (freeTime rate count),|kappa s-q| :=
    intervalIntegral.integral_nonneg (le_max_left _ _) (fun _ _ ↦ abs_nonneg _)
  linarith

end
end MindFormal.A695GamesRoles.RetainedCalendar
