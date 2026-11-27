import MindFormal.Example.A699Shared.PricedStepState
import MindFormal.Example.AstraCarried.BlockAcquisition
import MindFormal.Tools.AstraCarried.FiniteMin
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory AstraCarried
open scoped BigOperators NNReal
variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The endpoint of a full block program is acquired before its final
down-ramp. Activities approach the last plateau, every bank entry is the
complete affine recursion, and the actual trace is retained. The positive
gain is chosen after a finite deterministic defect constant, leaving all
writers and all original innovations active in the native mind. -/
theorem finite_block_state_acquisition (P : Parameters) (hrate : P.rate = 1) (M : ℕ)
    (a : ℕ → Fin N → ℝ) (d : ℕ → ℝ)
    (ha : ∀ k i, 0 ≤ a k i) (hd : ∀ k, 0 ≤ d k)
    (ha2 : ∀ k < M, 0 < ∑ i, a k i ^ 2) {X : ℝ} (hX : 0 ≤ X)
    (hlevels : ∀ i, (∑ k : Fin M, a k i) ≤ X) (hT : 0 < blockTime d M) :
    ∃ A : ℝ, 0 < A ∧ ∀ (m : ℚ) (hm : 0 < m) (δ : ℝ),
      0 < δ → X+δ/2 < 3 → (m : ℝ)*A ≤ δ/2 →
      ∀ (C : Calendar N) (e : ℝ) (he : 0 < e)
        (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G) (H : ℝ≥0),
      blockTime d M/(m : ℝ) ≤ H →
      (∀ t ∈ Icc 0 (blockTime d M/m), C.input t = 0) →
      ∃ r : Fin N → ℝ, (∀ i, r i ∈ Icc 0 X) ∧
        r = (blockDisplay M a d ha hd).preparedTrace P m hm (blockTime d M) ∧
        PricedEntrance C (by omega) (P.withGain m hm) he G hG
          ⟨blockTime d M/m,div_nonneg hT.le (by exact_mod_cast hm.le)⟩ H
          (seedState (blockBank (P.withGain 1 (by norm_num)) a d 0 M)
            ((blockDisplay M a d ha hd).signal (blockTime d M)) r) δ := by
  let D := blockDisplay M a d ha hd
  let T := blockTime d M
  let P₁ := P.withGain 1 (by norm_num)
  obtain ⟨Z,hZ,hZ0,hZe,hZI,hprefix,_⟩ :=
    block_calendar_exists P₁ M a d ha hd ha2 hX hlevels 0
  let zp : C(HorizonTime T, RelationBank N) := ⟨fun t ↦ Z t,hZ.comp continuous_subtype_val⟩
  let K := ‖zp‖
  have hZB (t : ℝ) (ht : t ∈ Icc 0 T) : ‖Z t‖ ≤ K := ContinuousMap.norm_coe_le_norm zp ⟨t,ht⟩
  let J := {j : Fin M × Bool // D.cut j < T}
  obtain ⟨gap,hgap,hgaps⟩ := finite_positive_min
    (fun j : J ↦ T-D.cut j.val) (fun j ↦ sub_pos.mpr j.property)
  have hcut (j : Fin M × Bool) (hj : D.cut j < T) : D.cut j+gap ≤ T := by
    have h := hgaps ⟨j,hj⟩
    linarith
  let V := Page.jumpVariation D.cut D.jump T
  let B := calendarDefect (N := N) P₁ X K (N*V) (N*(V+V))*
    Real.exp (calendarRelationL N P₁ X X*T)
  let S := (∑ j, ‖D.jump j‖)/gap
  let A := |B|+S+1
  have hS : 0 ≤ S := div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hgap.le
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro m hm δ hδ hguard hsmall C e he G hG H hcH hC
  have hmR : (0 : ℝ) ≤ m := by exact_mod_cast hm.le
  have hbank : (m : ℝ)*B ≤ δ/2 :=
    (mul_le_mul_of_nonneg_left (show B ≤ A by dsimp [A]; linarith [le_abs_self B]) hmR).trans hsmall
  have hend : ((m : ℝ)/gap)*(∑ j, ‖D.jump j‖) ≤ δ/2 := by
    have h := (mul_le_mul_of_nonneg_left
      (show S ≤ A by dsimp [A]; linarith [abs_nonneg B]) hmR).trans hsmall
    dsimp [S] at h
    convert h using 1; ring
  have hsig : D.signal = Page.stepSignal D.cut D.jump := funext fun t ↦ funext fun i ↦
    D.signal_steps t i
  have hstep (t : ℝ) (_ : t ∈ Icc 0 T) (i : Fin N) :
      Page.stepSignal D.cut D.jump t i ∈ Icc 0 X := by
    rw [← hsig]
    exact D.signal_bounds hlevels t i
  have hi : IntervalIntegrable (fun t ↦ calendarRelation P₁
      (Page.stepSignal D.cut D.jump) (Page.stepSignal D.cut D.jump) (fun _ ↦ 0) t (Z t)) volume
        0 T := by
    rw [← hsig]
    apply hZI.mono_set
    rw [uIcc_of_le hT.le,uIcc_of_le (by linarith : 0 ≤ blockTime d M+1)]
    exact Icc_subset_Icc le_rfl (by linarith)
  have hz : ∀ t ∈ Icc 0 T, Z t = ∫ s in (0 : ℝ)..t,
      calendarRelation P₁ (Page.stepSignal D.cut D.jump)
        (Page.stepSignal D.cut D.jump) (fun _ ↦ 0) s (Z s) := by
    rw [← hsig]
    intro t ht
    simpa only [zero_add] using hZe t ⟨ht.1,by have ht' : t ≤ blockTime d M := ht.2; linarith⟩
  obtain ⟨r,hr,htrace,hpaid⟩ := acquire_step_state_priced P hrate D.cut D.jump
    D.cuts_nonnegative hT hX (norm_nonneg zp) hδ hguard hgap hstep hcut
    Z hZ hZ0 hZB hi hz m hm hbank hend C he G hG H hcH hC
  refine ⟨r,hr,htrace,?_⟩
  rw [← hsig,hprefix M le_rfl] at hpaid
  exact hpaid

end
end MindFormal.A699Shared
