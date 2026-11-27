import MindFormal.Example.A705SupportChoices.FiveNative
import MindFormal.Run.CountableContinuationRepair.Rows
import MindFormal.Run.CountableScopeRepair.CompleteEstimates

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 19.16.9: the five-mind encounter's outcome. With every original loading at most `10⁻¹²`,
the history on which all five realizations exist from the prepared start and every
innovation stays within `10⁻⁸` through `441` has probability at least `1 - 10⁻⁹`; on it every
mind makes the four requested acts, carries its compared contrast to the free release within
`1/16` of FM1.3's, and commits freely to the act that contrast favours; the world then
retains those free commitments. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair CountableScopeRepair FiveBands
open scoped NNReal ENNReal BigOperators

/-- Every row of a member's original loading has squared norm at most `e²`. -/
theorem five_row (a : Fin 5) (e : ℝ) (z : InstanceArguments 3 2 Unit Unit)
    (c : CoordinateIndex (Fin 3) 2 Unit Unit) :
    (∑' j, ‖(fiveMind a e).amplitude z c j‖ₑ ^ 2) ≤ ENNReal.ofReal (e ^ 2) := by
  change (∑' j, ‖e * ((fiveLoading a c j : ℚ) : ℝ)‖ₑ ^ 2) ≤ _
  rw [tsum_fintype]
  have hr : (∑ j, (e * ((fiveLoading a c j : ℚ) : ℝ)) ^ 2) ≤ e ^ 2 := by
    unfold fiveLoading
    split
    · rename_i s _
      rw [Finset.sum_eq_single ⟨s.val + 18 * a.val, by omega⟩]
      · simp
      · intro j _ hj
        have : j.val ≠ s.val + 18 * a.val := fun h ↦ hj (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [Rat.cast_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      positivity
  calc
    _ = ENNReal.ofReal (∑ j, (e * ((fiveLoading a c j : ℚ) : ℝ)) ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      apply Finset.sum_congr rfl
      intro j _
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hr

theorem exp_neg_forty_le : Real.exp (-40) ≤ 1 / 10 ^ 17 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 40) (by norm_num)]
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have h2 : (2.7 : ℝ) ^ 40 ≤ Real.exp 1 ^ 40 := pow_le_pow_left₀ (by norm_num) h1 40
  rw [← Real.exp_nat_mul] at h2
  norm_num at h2 ⊢
  linarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Fin 90 → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}

/-- The good history. -/
theorem five_noise_event (X : FiveSetup) (heX : X.e ≤ 1 / 10 ^ 12) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - 1 / 10 ^ 9 ≤ μ.real good ∧ ∀ ω ∈ good,
      (∀ a, (fiveExperiment hB hnull X).observed.path a 0 ω = fiveStart (X.S0 a)) ∧
      ∀ a, ∃ R : SharpRealization (fiveExperiment hB hnull X) a ω,
        ∀ t ∈ Icc (0 : ℝ) 441, ∀ c, |R.path.driver t.toNNReal c| ≤ (pw : ℝ) := by
  have hτ : IsStoppingTime ℱ (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) := fun _ ↦ MeasurableSet.const _
  have he := X.e_pos
  have hpw : ((pw : ℚ) : ℝ) = 1 / 10 ^ 8 := by norm_num [pw]
  have hcap0 : 0 ≤ X.e ^ 2 * (fiveH : ℝ) := by positivity
  let bad : (Σ _ : Fin 5, CoordinateIndex (Fin 3) 2 Unit Unit) → Set Ω := fun k ↦
    {ω | (∃ t ≤ fiveH, ((pw : ℚ) : ℝ) ≤ |CompleteProjection.stoppedInnovation (fiveExperiment hB hnull X)
        k.1 (@coordinateWeight _ (fun a b ↦ Classical.propDecidable (a = b)) k.2) (fun _ ↦ ⊤) t ω|) ∧
      CompleteProjection.stoppedBracket (fiveExperiment hB hnull X) k.1
        (@coordinateWeight _ (fun a b ↦ Classical.propDecidable (a = b)) k.2) fiveH
        (fun _ ↦ ⊤) ω ≤ ENNReal.ofReal (X.e ^ 2 * (fiveH : ℝ))}
  have hp : ∀ k, μ.real (bad k) ≤ rowPrice ((pw : ℚ) : ℝ) (X.e ^ 2 * (fiveH : ℝ)) := fun k ↦
    CompleteProjection.stopped_tail (fiveExperiment hB hnull X) k.1
      (@coordinateWeight _ (fun a b ↦ Classical.propDecidable (a = b)) k.2) fiveH
      (fun _ ↦ ⊤) hτ hcap0 (by rw [hpw]; norm_num)
  have hQ : ∀ᵐ ω ∂μ, (∀ a, (fiveExperiment hB hnull X).observed.path a 0 ω = fiveStart (X.S0 a)) ∧
      ∀ a, Nonempty (SharpRealization (fiveExperiment hB hnull X) a ω) := by
    have hs : ∀ a, ∀ᵐ ω ∂μ, Nonempty (SharpRealization (fiveExperiment hB hnull X) a ω) := fun a ↦ by
      filter_upwards [sharp_native (fiveExperiment hB hnull X) a (five_floor hB hnull X a)] with ω h
      obtain ⟨P, hd, hs, hi, hm, hn⟩ := h
      exact ⟨⟨P, hd, hs, hi, hm, hn⟩⟩
    filter_upwards [five_initial hB hnull X, ae_all_iff.mpr hs] with ω h0 hR
    exact ⟨h0, hR⟩
  obtain ⟨good, hgm, -, hg, hmass⟩ := finite_certificate_event μ univ MeasurableSet.univ (ε := 0)
    (by simp) bad (fun _ ↦ rowPrice ((pw : ℚ) : ℝ) (X.e ^ 2 * (fiveH : ℝ))) hp hQ
  refine ⟨good, hgm, ?_, fun ω hω ↦ ⟨(hg ω hω).1.1, fun a ↦ ?_⟩⟩
  · have hcard : Fintype.card (Σ _ : Fin 5, CoordinateIndex (Fin 3) 2 Unit Unit) = 105 := by
      simp [Fintype.card_sigma, Fintype.card_sum, Fintype.card_prod]
    have hprice : rowPrice ((pw : ℚ) : ℝ) (X.e ^ 2 * (fiveH : ℝ)) ≤ 2 / 10 ^ 17 := by
      have hne : X.e ^ 2 * (fiveH : ℝ) ≠ 0 := by rw [fiveH_coe]; positivity
      unfold rowPrice
      rw [ite_eq_right hne]
      have hx : -((pw : ℚ) : ℝ) ^ 2 / (2 * (X.e ^ 2 * (fiveH : ℝ))) ≤ -40 := by
        rw [hpw, fiveH_coe, div_le_iff₀ (by positivity)]
        have : X.e ^ 2 ≤ (1 / 10 ^ 12) ^ 2 := pow_le_pow_left₀ he.le heX 2
        nlinarith
      have := (Real.exp_le_exp.mpr hx).trans exp_neg_forty_le
      linarith
    have hsum : ∑ _k : (Σ _ : Fin 5, CoordinateIndex (Fin 3) 2 Unit Unit),
        rowPrice ((pw : ℚ) : ℝ) (X.e ^ 2 * (fiveH : ℝ)) ≤ 1 / 10 ^ 9 := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      push_cast
      linarith
    have := min_le_right 1 (0 + ∑ _k : (Σ _ : Fin 5, CoordinateIndex (Fin 3) 2 Unit Unit),
      rowPrice ((pw : ℚ) : ℝ) (X.e ^ 2 * (fiveH : ℝ)))
    linarith
  · let R := Classical.choice ((hg ω hω).1.2 a)
    refine ⟨R, fun t ht c ↦ ?_⟩
    by_contra hcon
    push Not at hcon
    apply (hg ω hω).2 ⟨a, c⟩
    have hbr : CompleteProjection.stoppedBracket (fiveExperiment hB hnull X) a
        (@coordinateWeight _ (fun a b ↦ Classical.propDecidable (a = b)) c) fiveH
        (fun _ ↦ ⊤) ω ≤ ENNReal.ofReal (X.e ^ 2 * (fiveH : ℝ)) :=
      bracket_before (fiveExperiment hB hnull X) a fiveH (fun _ ↦ ⊤) ω c X.e
        (fun s _ _ ↦ five_row a X.e _ c)
    refine ⟨⟨t.toNNReal, ?_, ?_⟩, hbr⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht.1, fiveH_coe]; exact ht.2
    · rw [R.innovation] at hcon
      change ((pw : ℚ) : ℝ) ≤ |CompleteProjection.innovation (fiveExperiment hB hnull X) a
        (@coordinateWeight _ (fun a b ↦ Classical.propDecidable (a = b)) c)
        (ItoFiltration.stopTime ⊤ t.toNNReal) ω|
      rw [ItoFiltration.stopTime_of_le le_top, coordinate_innovation]
      exact hcon.le

/-- FM1.3's comparison value of a mind under a preparation, as the case's reference. -/
theorem refOf_retained (S0 : Fin 5 → Bool) (a : Fin 5) :
    ((refOf (S0 a) (kOf S0 a) : ℚ) : ℝ) = retained (1 / 2) 1
      (contrast (fun _ _ ↦ 1) (fun _ ↦ 0) (Finset.univ.filter fun j ↦ S0 j = true) a)
      (if S0 a then 4 else -4) 2 := by
  rw [retained_eq]
  unfold contrast totalWeight refOf kOf
  have hS : (Finset.univ.filter fun j ↦ S0 j = true).erase a =
      (Finset.univ.erase a).filter fun j ↦ S0 j = true := Finset.filter_erase _ _ _ |>.symm
  rw [hS]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin]
  cases S0 a <;> push_cast <;> norm_num

/-- The free act FM1.3 selects. -/
def freeAct (S0 : Fin 5 → Bool) (a : Fin 5) : Fin 3 :=
  if 0 < retained (1 / 2) 1 (contrast (fun _ _ ↦ 1) (fun _ ↦ 0) (Finset.univ.filter fun j ↦ S0 j = true) a)
    (if S0 a then 4 else -4) 2 then 1 else 0

theorem winnerOf_freeAct (S0 : Fin 5 → Bool) (a : Fin 5) : winnerOf (S0 a) (kOf S0 a) = freeAct S0 a := by
  unfold winnerOf freeAct
  rw [← refOf_retained]
  congr 1
  exact propext (by exact_mod_cast Iff.rfl)

/-- A free act recorded by the free release stays in every later record, and the world's
retained commitment of its mind from then on is that act. -/
theorem retained_after {X : FiveSetup} {ω : Ω} {a : Fin 5} {t4 : ℝ} (ht4 : t4 ≤ 440 + 1 / 5)
    (hslot : ((fiveExperiment hB hnull X).observed.records fiveH ω a false).val.val 4 =
      (t4, Sum.inl (freeAct X.S0 a)))
    {H : ℝ≥0} (hH : fiveH ≤ H) {t : ℝ} (ht : 440 + 1 / 5 < t) :
    retainedOf X.S0 (fun b k ↦ ((actionPast t ((fiveExperiment hB hnull X).observed.records H ω b false).val).val k).2)
      1 a = decide (freeAct X.S0 a = 1) := by
  have hpre := congrArg (fun h ↦ (h false).val.val 4)
    ((fiveExperiment hB hnull X).observed.records_prefix hH ω a)
  simp only [cutClocks, censorHistory_val] at hpre
  rw [hslot] at hpre
  have hH4 : ((fiveExperiment hB hnull X).observed.records H ω a false).val.val 4 =
      (t4, Sum.inl (freeAct X.S0 a)) := by
    split_ifs at hpre with hle
    · exact hpre.symm
    · simp [emptyActionSlot] at hpre
  have hpast : (actionPast t ((fiveExperiment hB hnull X).observed.records H ω a false).val).val 4 =
      (t4, Sum.inl (freeAct X.S0 a)) := by
    unfold actionPast
    simp only [hH4]
    rw [ite_eq_left (show t4 < t by linarith)]
  unfold retainedOf
  simp only [one_ne_zero, ite_false]
  rw [hpast]
  unfold freeAct commitOf
  split_ifs <;> simp

/-- THE ENCOUNTER'S OUTCOME. On the good history every mind makes the four requested
acts through the native gate, carries its compared contrast to the free release within
`1/16` of FM1.3's, commits freely to the act that contrast favours, and the world retains
every mind's free commitment for the next cycle. -/
theorem five_outcome (X : FiveSetup) (heX : X.e ≤ 1 / 10 ^ 12) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - 1 / 10 ^ 9 ≤ μ.real good ∧ ∀ ω ∈ good, ∀ a : Fin 5,
      (∀ e : ℕ, e < 4 → ∃ t ∈ Icc (110 * (e : ℝ)) (110 * e + 1 / 8),
        ((fiveExperiment hB hnull X).observed.records fiveH ω a false).val.val e = (t, Sum.inl (exAct e))) ∧
      |(mindValue ((fiveExperiment hB hnull X).observed.path a (440 : ℝ).toNNReal ω) 1 0 () -
          mindValue ((fiveExperiment hB hnull X).observed.path a (440 : ℝ).toNNReal ω) 0 0 ()) -
        retained (1 / 2) 1 (contrast (fun _ _ ↦ 1) (fun _ ↦ 0) (Finset.univ.filter fun j ↦ X.S0 j = true) a)
          (if X.S0 a then 4 else -4) 2| ≤ 1 / 16 ∧
      (∃ t ∈ Icc (440 : ℝ) (440 + 1 / 5),
        ((fiveExperiment hB hnull X).observed.records fiveH ω a false).val.val 4 = (t, Sum.inl (freeAct X.S0 a))) ∧
      ∀ H : ℝ≥0, fiveH ≤ H → ∀ t : ℝ, 440 + 1 / 5 < t →
        retainedOf X.S0 (fun b k ↦ ((actionPast t ((fiveExperiment hB hnull X).observed.records H ω b false).val).val k).2)
          1 a = decide (freeAct X.S0 a = 1) := by
  obtain ⟨good, hgm, hmass, hgood⟩ := five_noise_event (hB := hB) (hnull := hnull) X heX
  refine ⟨good, hgm, hmass, fun ω hω a ↦ ?_⟩
  obtain ⟨h0, hR⟩ := hgood ω hω
  obtain ⟨R, hξ⟩ := hR a
  obtain ⟨hrun, hx0, hr0, hv0⟩ := five_runHyp R (h0 a) hξ
  have hC := caseOf_ok (X.S0 a) (kOf_le X.S0 a)
  obtain ⟨hslots, hfree, hB440⟩ := five_run hrun hC hx0 hr0 hv0
  have hcon := five_contrast hrun.good hC hB440
  rw [winnerOf_freeAct] at hfree
  obtain ⟨t4, ht4, hslot4⟩ := hfree
  refine ⟨hslots, ?_, ⟨t4, ht4, hslot4⟩, fun H hH t ht ↦ retained_after ht4.2 hslot4 hH ht⟩
  · rw [← refOf_retained]
    have h1 : vV R.path 1 440 = mindValue ((fiveExperiment hB hnull X).observed.path a (440 : ℝ).toNNReal ω) 1 0 () := by
      unfold vV; rw [R.state]
    have h0' : vV R.path 0 440 = mindValue ((fiveExperiment hB hnull X).observed.path a (440 : ℝ).toNNReal ω) 0 0 () := by
      unfold vV; rw [R.state]
    rw [← h1, ← h0']
    exact hcon

end
end MindFormal.A705SupportChoices
