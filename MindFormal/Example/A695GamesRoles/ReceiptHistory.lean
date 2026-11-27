import MindFormal.Example.A695GamesRoles.PartnerPhases
import MindFormal.Example.A695GamesRoles.TrainingReceipts
import MindFormal.Tools.A695GamesRoles.CalendarMeasure

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory RetainedCalendar
open scoped BigOperators

/-- The cutoff in the world never substitutes future commitments. On
the proved history, both actual commitments precede every delivery cut. -/
theorem receipts_past {epsilon : ℝ} (he : epsilon∈Ioc (0:ℝ) (1/2))
    (arm : Bool) (h : RawHist) {f0 : ℝ} (hf0 : f0≤focalUpper epsilon)
    (hF : ∀ j<4,(h 0).val j=(f0+freeTime epsilon j,Sum.inl (policyLabel arm)))
    (hP : ∀ k : Fin 10,∃ t∈Icc (phaseTime epsilon k) (phaseTime epsilon k+epsilon/2),
      (h 1).val k.val=(t,Sum.inl (phaseWinner arm k))) (t : ℝ) (c : Fin 3) :
    receipts epsilon t (fun a ↦ actionPast t (h a)) c=receipts epsilon t h c := by
  have hfsmall : focalUpper epsilon<2*epsilon := by
    have he0 := he.1.le
    have hh := pow_le_pow_left₀ he0 he.2 2
    dsimp [focalUpper]
    norm_num at hh
    have hm := mul_le_mul_of_nonneg_right hh he0
    nlinarith [he.1]
  have hfunit : focalUpper epsilon ≤ 1 := by
    have hh := pow_le_pow_left₀ he.1.le he.2 3
    norm_num [focalUpper] at hh ⊢
    linarith
  unfold receipts
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    by_cases ht : t∈freeReceipt epsilon epsilon j.val
    · have hf := hF j.val j.isLt
      obtain ⟨p,hp,hpm⟩ := hP ⟨3*j.val,by omega⟩
      have hpt : p≤freeTime epsilon j.val+epsilon/2 := by
        simpa [phaseTime,Nat.mul_div_left] using hp.2
      have hf' := past_slot (h 0) (t:=t) hf (by linarith [ht.1])
      have hp' := past_slot (h 1) (t:=t) hpm (by linarith [ht.1,he.1])
      simp only [freePay,hf',hp',hf,hpm]
    · simp [gate,ht]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases ht : t∈trainingReceipt epsilon j.val
    · have hf := hF j.val (by omega)
      obtain ⟨y,hy,hym⟩ := hP ⟨3*j.val+1,by omega⟩
      obtain ⟨r,hr,hrm⟩ := hP ⟨3*j.val+2,by omega⟩
      have hyt : y≤freeTime epsilon j.val+2+epsilon/2 := by
        simpa [phaseTime,Nat.add_div,Nat.add_mod,Nat.mul_div_left] using hy.2
      have hrt : r≤freeTime epsilon j.val+4+epsilon/2 := by
        convert hr.2 using 1
        norm_num [phaseTime,Nat.add_div,Nat.add_mod,Nat.mul_div_left]
      have hf' := past_slot (h 0) (t:=t) hf (by linarith [ht.1])
      have hy' := past_slot (h 1) (t:=t) hym (by linarith [ht.1,he.2])
      have hr' := past_slot (h 1) (t:=t) hrm (by linarith [ht.1,he.2])
      simp only [pairPay,hf',hy',hr',hf,hym,hrm]
    · simp [gate,ht]

theorem receipt_integral {epsilon : ℝ} (he : epsilon∈Ioc (0:ℝ) (1/2))
    (h : RawHist) (c : Fin 3) :
    (∫ t in (0:ℝ)..horizon epsilon,receipts epsilon t h c)=
      (∑ j : Fin 4,freePay h j.val c)+duration epsilon*(∑ j : Fin 3,pairPay h j.val c) := by
  have hgi (s : Set ℝ) (hs : MeasurableSet s) (v : ℝ) :
      IntervalIntegrable (fun t ↦ gate s t*v) volume 0 (horizon epsilon) :=
    (windowWeight_integrable hs _ _).mul_const v
  have hfree (j : Fin 4) :
      (∫ t in (0:ℝ)..horizon epsilon,gate (freeReceipt epsilon epsilon j.val) t)=1 := by
    have hft : 0 ≤ freeTime epsilon j.val :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith [period_gt he.1])
    have htop := freeTime_mono he.1 (show j.val≤3 by omega)
    change (∫ t in (0:ℝ)..horizon epsilon,windowWeight
      (Ioc (freeTime epsilon j.val+2*epsilon) (freeTime epsilon j.val+2*epsilon+1)) t)=1
    rw [windowWeight_integral (by linarith [he.1]) (by linarith)
      (by dsimp [horizon]; linarith [he.2])]
    ring
  have htrain (j : Fin 3) :
      (∫ t in (0:ℝ)..horizon epsilon,gate (trainingReceipt epsilon j.val) t)=duration epsilon := by
    have hft : 0 ≤ freeTime epsilon j.val :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith [period_gt he.1])
    have hh := training_end_before he.1 (show j.val<3 by omega)
    change (∫ t in (0:ℝ)..horizon epsilon,windowWeight
      (Ioc (freeTime epsilon j.val+6) (freeTime epsilon j.val+6+duration epsilon)) t)=_
    rw [windowWeight_integral (by linarith) (by linarith [(duration_positive he.1)])
      (by dsimp [horizon]; linarith)]
    ring
  change (∫ t in (0:ℝ)..horizon epsilon,
    (∑ j : Fin 4,gate (freeReceipt epsilon epsilon j.val) t*freePay h j.val c)+
      ∑ j : Fin 3,gate (trainingReceipt epsilon j.val) t*pairPay h j.val c)=_
  have hFi : IntervalIntegrable (fun t ↦
      ∑ j : Fin 4,gate (freeReceipt epsilon epsilon j.val) t*freePay h j.val c)
      volume 0 (horizon epsilon) := by
    convert IntervalIntegrable.sum Finset.univ (fun j : Fin 4 ↦ fun _ ↦
      hgi (freeReceipt epsilon epsilon j.val) measurableSet_Ioc (freePay h j.val c)) using 1
    funext t
    simp [Finset.sum_apply]
  have hTi : IntervalIntegrable (fun t ↦
      ∑ j : Fin 3,gate (trainingReceipt epsilon j.val) t*pairPay h j.val c)
      volume 0 (horizon epsilon) := by
    convert IntervalIntegrable.sum Finset.univ (fun j : Fin 3 ↦ fun _ ↦
      hgi (trainingReceipt epsilon j.val) measurableSet_Ioc (pairPay h j.val c)) using 1
    funext t
    simp [Finset.sum_apply]
  rw [intervalIntegral.integral_add hFi hTi,
    intervalIntegral.integral_finsetSum (fun j _ ↦ hgi (freeReceipt epsilon epsilon j.val) measurableSet_Ioc _),
    intervalIntegral.integral_finsetSum (fun j _ ↦ hgi (trainingReceipt epsilon j.val) measurableSet_Ioc _)]
  simp only [intervalIntegral.integral_mul_const,hfree,htrain,one_mul,Finset.mul_sum]

end
end MindFormal.A695GamesRoles.Learner
