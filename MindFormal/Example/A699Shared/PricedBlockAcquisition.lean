import MindFormal.Example.AstraCarried.BlockAcquisition
import MindFormal.Example.A699Shared.PricedStepBank
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory AstraCarried CoholdingCertificate
open scoped BigOperators NNReal
variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Every finite primitive block program with subthreshold display
levels is acquired from plain zero. The endpoint is derived by the
complete block recursion. The positive-price entrance preserves the
carried D4 trace and is available for every later physical calendar.
The constant A is fixed before the positive gain is chosen. -/
theorem finite_block_priced_acquisition (P : Parameters) (hrate : P.rate = 1) (M : ℕ)
    (a : ℕ → Fin N → ℝ) (d : ℕ → ℝ)
    (ha : ∀ k i, 0 ≤ a k i) (hd : ∀ k, 0 ≤ d k)
    (ha2 : ∀ k < M, 0 < ∑ i, a k i ^ 2) {X : ℝ} (hX : 0 ≤ X)
    (hlevels : ∀ i, (∑ k : Fin M, a k i) ≤ X) :
    ∃ A : ℝ, 0 < A ∧ ∀ (m : ℚ) (hm : 0 < m) (δ : ℝ),
      0 < δ → X + δ / 2 < 3 → (m : ℝ) * A ≤ δ / 2 →
      ∀ (C : Calendar N) (e : ℝ) (he : 0 < e)
        (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G) (H : ℝ≥0),
      (blockTime d M + 1) / (m : ℝ) ≤ H →
      (∀ t ∈ Icc 0 ((blockTime d M + 1) / m), C.input t = 0) →
      ∃ r : Fin N → ℝ, (∀ i, r i ∈ Icc 0 X) ∧
        r = (blockDisplay M a d ha hd).preparedTrace P m hm (blockTime d M+1) ∧
        PricedEntrance C (by omega) (P.withGain m hm) he G hG
          ⟨(blockTime d M + 1) / m, div_nonneg
            (add_nonneg (blockTime_nonneg d hd M) (by norm_num)) (by exact_mod_cast hm.le)⟩ H
          (blankState (blockBank (P.withGain 1 (by norm_num)) a d 0 M) r) δ := by
  let D := blockDisplay M a d ha hd
  let T := blockTime d M + 1
  have htime : 0 ≤ blockTime d M := by
    simpa using blockTime_mono d hd (Nat.zero_le M)
  have hT : 0 < T := by dsimp [T]; linarith
  let P₁ := P.withGain 1 (by norm_num)
  obtain ⟨Z, hZ, hZ0, hZe, hZI, _, hZend⟩ :=
    block_calendar_exists P₁ M a d ha hd ha2 hX hlevels 0
  let zp : C(HorizonTime T, RelationBank N) :=
    ⟨fun t ↦ Z t, hZ.comp continuous_subtype_val⟩
  let K := ‖zp‖
  have hK : 0 ≤ K := norm_nonneg _
  have hZB (t : ℝ) (ht : t ∈ Icc 0 T) : ‖Z t‖ ≤ K :=
    ContinuousMap.norm_coe_le_norm zp ⟨t, ht⟩
  let V := Page.jumpVariation D.cut D.jump T
  let B := calendarDefect (N := N) P₁ X K (N * V) (N * (V + V)) *
    Real.exp (calendarRelationL N P₁ X X * T)
  let J := ∑ j, ‖D.jump j‖
  let A := |B| + J + 1
  have hJ : 0 ≤ J := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, ?_⟩
  intro m hm δ hδ hguard hsmall C e he G hG H hcH hC
  have hmR : (0 : ℝ) ≤ m := by exact_mod_cast hm.le
  have hbank : (m : ℝ) * B ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_left (show B ≤ A by
      dsimp [A]; linarith [le_abs_self B]) hmR).trans hsmall
  have hblank : (m : ℝ) * J ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_left (show J ≤ A by
      dsimp [A]; linarith [abs_nonneg B]) hmR).trans hsmall
  have hsig : D.signal = Page.stepSignal D.cut D.jump := by
    funext t i
    exact D.signal_steps t i
  have hcut (j : Fin M × Bool) : D.cut j + 1 ≤ T := by
    have hs := blockTime_mono d hd (Nat.le_of_lt j.1.2)
    have hf := blockTime_mono d hd (Nat.succ_le_of_lt j.1.2)
    rcases j with ⟨j, b⟩
    cases b <;> dsimp [D, Display.cut, blockDisplay, T] <;> linarith
  have hi : IntervalIntegrable (fun t ↦ calendarRelation P₁
      (Page.stepSignal D.cut D.jump) (Page.stepSignal D.cut D.jump) (fun _ ↦ 0) t (Z t))
        volume 0 T := by rw [← hsig]; exact hZI
  have hz : ∀ t ∈ Icc 0 T, Z t = ∫ s in (0 : ℝ)..t,
      calendarRelation P₁ (Page.stepSignal D.cut D.jump)
        (Page.stepSignal D.cut D.jump) (fun _ ↦ 0) s (Z s) := by
    rw [← hsig]
    intro t ht
    simpa only [zero_add] using hZe t ht
  obtain ⟨r, hr, htrace, hp⟩ := acquire_step_bank_priced P hrate D hT hX hK hδ hguard hlevels hcut
    Z hZ hZ0 hZB hi hz m hm hbank hblank C he G hG H hcH hC
  refine ⟨r, hr, htrace, ?_⟩
  rw [hZend] at hp
  exact hp

end
end MindFormal.A699Shared
