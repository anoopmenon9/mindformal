import MindFormal.Chapters.Ch16.A705SharedDescriptions.PairNative
import MindFormal.Run.CountableContinuationRepair.Rows
import MindFormal.Run.CountableScopeRepair.CompleteEstimates
import MindFormal.Chapters.Ch16.A705SharedDescriptions.Transfer

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 19.29 part 6: the answer read of the acquired two-bit pair and its squared error. On a
history with both realizations' innovations within `10⁻⁶`, each mind's answer content is aware
at `19/2` exactly when both bits are one, so its binary read equals `PQ`. With all 36 original
innovation loadings at most `10⁻⁹`, that history has probability at least `1 − 1/128`, and each
mind's binary read has squared error at most `1/128 < 1/64`. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A630TwoRaces CountableContinuationRepair
  CountableScopeRepair
open scoped NNReal ENNReal

theorem pairSwap_eq_zero (i : Fin 3) : pairSwap i = 0 ↔ i.val = 1 := by
  fin_cases i <;> simp [pairSwap]

/-- The returned input from `13/2` is the partner's bit on content `1`. -/
theorem pair_return {b : ℝ} (h : FiniteActionHistory (Fin 3)) (hx : FirstAct b (h.val 0))
    (hb : b = 0 ∨ b = 1) {s : ℝ} (hs : 13 / 2 ≤ s) (i : Fin 3) :
    pairReturn s ((actionPast s h).val 0) i = if b = 1 ∧ i.val = 1 then 1 / 20 else 0 := by
  have hslot : (actionPast s h).val 0 = if (h.val 0).1 < s then h.val 0 else emptyActionSlot (Fin 3) := rfl
  rw [hslot]
  rcases hb with rfl | rfl
  · rw [ite_eq_right (fun h : (0 : ℝ) = 1 ∧ _ ↦ absurd h.1 (by norm_num))]
    unfold pairReturn
    apply ite_eq_right
    rintro ⟨-, h1', h2'⟩
    split_ifs at h1' h2' with hlt
    · rcases hx.2 rfl with h2 | h1
      · rw [h2] at h2'; cases h2'
      · linarith
    · simp [emptyActionSlot] at h2'
  · obtain ⟨t, ht, hxt⟩ := hx.1 rfl
    rw [hxt, ite_eq_left (show (t, (Sum.inl 0 : Fin 3 ⊕ Unit)).1 < s by simp only; linarith [ht.2])]
    unfold pairReturn
    have hc : (13 / 2 ≤ s ∧ (t, (Sum.inl 0 : Fin 3 ⊕ Unit)).1 ≤ 25 / 4 ∧
        (t, (Sum.inl 0 : Fin 3 ⊕ Unit)).2 = Sum.inl (pairSwap i)) ↔ i.val = 1 := by
      simp only [Sum.inl.injEq]
      rw [eq_comm, pairSwap_eq_zero]
      constructor
      · exact fun h ↦ h.2.2
      · exact fun h ↦ ⟨hs, by linarith [ht.2], h⟩
    by_cases hi : i.val = 1
    · rw [ite_eq_left (hc.mpr hi), ite_eq_left ⟨rfl, hi⟩]
    · rw [ite_eq_right (fun h ↦ hi (hc.mp h)), ite_eq_right (fun h ↦ hi h.2)]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Fin 36 → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}
  {X : PairSetup ℱ}

theorem pairH_toNNReal : (19 / 2 : ℝ).toNNReal = pairH := by
  apply NNReal.eq; rw [Real.coe_toNNReal _ (by norm_num)]; rfl

/-- Each mind's answer content is aware at `19/2` exactly when both bits are one. -/
theorem pair_read_of {ω : Ω} {a : Bool} (R : SharpRealization (pairExperiment hB hnull X) a ω)
    (R' : SharpRealization (pairExperiment hB hnull X) (!a) ω)
    (h0 : (pairExperiment hB hnull X).observed.path a 0 ω = pairStart)
    (h0' : (pairExperiment hB hnull X).observed.path (!a) 0 ω = pairStart)
    (hξ : ∀ t ∈ Icc (0 : ℝ) (19 / 2), ∀ c, |R.path.driver t.toNNReal c| ≤ 1 / 10 ^ 6)
    (hξ' : ∀ t ∈ Icc (0 : ℝ) (19 / 2), ∀ c, |R'.path.driver t.toNNReal c| ≤ 1 / 10 ^ 6) :
    (1 / 100000 ≤ mindActivity ((pairExperiment hB hnull X).observed.path a pairH ω) 2) ↔
      (X.bit a ω = 1 ∧ X.bit (!a) ω = 1) := by
  have hG : R.path.data = pairDrift a := R.data
  obtain ⟨hq, -⟩ := pair_first_act R h0 hξ
  obtain ⟨-, hact'⟩ := pair_first_act R' h0' hξ'
  have hend : mindActivity ((pairExperiment hB hnull X).observed.path a pairH ω) 2 =
      mindActivity (R.path.state (19 / 2)) 2 := by
    rw [R.state, pairH_toNNReal]
  rw [hend]
  have hb := X.bit_binary a ω
  have hb' := X.bit_binary (!a) ω
  -- the query input from 13/2
  have hlate : ∀ s ∈ Ico (13 / 2 : ℝ) (19 / 2), ∀ i, R.path.input s i =
      (if i.val = 0 then X.bit a ω / 20 else 0) + (if X.bit (!a) ω = 1 ∧ i.val = 1 then 1 / 20 else 0) := by
    intro s hs i
    have hs0 : 0 ≤ s := by linarith [hs.1]
    rw [R.input s]
    have ht : s.toNNReal ≤ pairH := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0, pairH_coe]; linarith [hs.2]
    rw [pair_input_eq hB hnull X ht ω a i, Real.coe_toNNReal _ hs0]
    unfold pairInput
    rw [pair_return _ hact' hb' hs.1 i, ite_eq_right (by linarith [hs.1] : ¬ s < 4)]
    have h55 : (11 / 2 : ℝ) ≤ s := by linarith [hs.1]
    simp only [h55, true_and, zero_add]
  have hearly : ∀ s ∈ Ico (11 / 2 : ℝ) (13 / 2), ∀ i, R.path.input s i =
      if i.val = 0 then X.bit a ω / 20 else 0 := by
    intro s hs i
    rw [pair_input_early R (by linarith [hs.1]) hs.2 i, ite_eq_right (by linarith [hs.1] : ¬ s < 4),
      zero_add]
    simp only [show (11 / 2 : ℝ) ≤ s from hs.1, true_and]
  rcases hb with ha0 | ha1
  · -- own bit zero
    have hu : ∀ s ∈ Ico (11 / 2 : ℝ) (13 / 2), ∀ i, R.path.input s i = 0 := by
      intro s hs i; rw [hearly s hs i, ha0]; split_ifs <;> norm_num
    obtain ⟨hoff, -⟩ := pair_off R.path hG hξ hq hu
    have hx := pair_offq R.path hG hξ hoff (fun s hs ↦ by
      have e0 := hlate s hs 0
      have e1 := hlate s hs 1
      have e2 := hlate s hs 2
      rw [ha0] at e0 e1 e2
      norm_num at e0 e1 e2
      refine ⟨e0, ?_, ?_, e2⟩ <;> rw [e1] <;> split_ifs <;> norm_num)
    constructor
    · intro h; linarith
    · rintro ⟨h, -⟩; rw [ha0] at h; norm_num at h
  · -- own bit one
    have hu : ∀ s ∈ Ico (11 / 2 : ℝ) (13 / 2), ∀ i, R.path.input s i = pairQuery 1 0 i := by
      intro s hs i; rw [hearly s hs i, ha1]; unfold pairQuery; fin_cases i <;> norm_num
    obtain ⟨hon, -⟩ := pair_on R.path hG hξ hq hu
    rcases hb' with hb0 | hb1
    · have hx := pair_own R.path hG hξ hon (fun s hs i ↦ by
        rw [hlate s hs i, ha1, hb0]; unfold pairQuery; fin_cases i <;> norm_num)
      constructor
      · intro h; linarith
      · rintro ⟨-, h⟩; rw [hb0] at h; norm_num at h
    · have hx := pair_both R.path hG hξ hon (fun s hs i ↦ by
        rw [hlate s hs i, ha1, hb1]; unfold pairQuery; fin_cases i <;> norm_num)
      exact ⟨fun _ ↦ ⟨ha1, hb1⟩, fun _ ↦ hx⟩

/-- Each original innovation loading of the pair is at most its noise size. -/
theorem pairLoading_sq (a : Bool) (e : ℝ) (c : CoordinateIndex (Fin 3) 2 Unit Unit) (j : Fin 36) :
    (e * ((pairLoading a c j : ℚ) : ℝ)) ^ 2 ≤ e ^ 2 := by
  unfold pairLoading
  split
  · split_ifs <;> simp [sq_nonneg]
  · simp [sq_nonneg]

/-- Every row of either mind's original loading has squared norm at most `(6e)²`. -/
theorem pair_row (a : Bool) (e : ℝ) (z : InstanceArguments 3 2 Unit Unit)
    (c : CoordinateIndex (Fin 3) 2 Unit Unit) :
    (∑' j, ‖(pairMind a e).amplitude z c j‖ₑ ^ 2) ≤ ENNReal.ofReal ((6 * e) ^ 2) := by
  change (∑' j, ‖e * ((pairLoading a c j : ℚ) : ℝ)‖ₑ ^ 2) ≤ _
  rw [tsum_fintype]
  have hr : (∑ j, (e * ((pairLoading a c j : ℚ) : ℝ)) ^ 2) ≤ (6 * e) ^ 2 := by
    calc (∑ j, (e * ((pairLoading a c j : ℚ) : ℝ)) ^ 2) ≤ ∑ _j : Fin 36, e ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ pairLoading_sq a e c j
      _ = (6 * e) ^ 2 := by simp; ring
  calc
    _ = ENNReal.ofReal (∑ j, (e * ((pairLoading a c j : ℚ) : ℝ)) ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      apply Finset.sum_congr rfl
      intro j _
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hr

theorem exp_neg_ten_le : Real.exp (-10) ≤ 1 / 20000 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 10) (by norm_num)]
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have h2 : (2.7 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
  rw [← Real.exp_nat_mul] at h2
  norm_num at h2 ⊢
  linarith

/-- With every original loading at most `10⁻⁹`, the history on which both realizations exist
from the prepared start and every innovation stays within `10⁻⁶` through `19/2` has
probability at least `1 − 1/128`. -/
theorem pair_noise_event (X : PairSetup ℱ) (heX : X.e ≤ 1 / 10 ^ 9) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - 1 / 128 ≤ μ.real good ∧ ∀ ω ∈ good,
      (∀ a, (pairExperiment hB hnull X).observed.path a 0 ω = pairStart) ∧
      ∀ a, ∃ R : SharpRealization (pairExperiment hB hnull X) a ω,
        ∀ t ∈ Icc (0 : ℝ) (19 / 2), ∀ c, |R.path.driver t.toNNReal c| ≤ 1 / 10 ^ 6 := by
  have hτ : IsStoppingTime ℱ (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) := fun _ ↦ MeasurableSet.const _
  have he := X.e_pos
  have hcap0 : 0 ≤ (6 * X.e) ^ 2 * (pairH : ℝ) := by positivity
  let bad : (Σ _ : Bool, CoordinateIndex (Fin 3) 2 Unit Unit) → Set Ω := fun k ↦
    {ω | (∃ t ≤ pairH, (1 / 10 ^ 6 : ℝ) ≤ |CompleteProjection.stoppedInnovation (pairExperiment hB hnull X)
        k.1 (@coordinateWeight _ (fun a b ↦ Classical.propDecidable (a = b)) k.2) (fun _ ↦ ⊤) t ω|) ∧
      CompleteProjection.stoppedBracket (pairExperiment hB hnull X) k.1 (@coordinateWeight _ (fun a b ↦ Classical.propDecidable (a = b)) k.2) pairH
        (fun _ ↦ ⊤) ω ≤ ENNReal.ofReal ((6 * X.e) ^ 2 * (pairH : ℝ))}
  have hp : ∀ k, μ.real (bad k) ≤ rowPrice (1 / 10 ^ 6) ((6 * X.e) ^ 2 * (pairH : ℝ)) := fun k ↦
    CompleteProjection.stopped_tail (pairExperiment hB hnull X) k.1 (@coordinateWeight _ (fun a b ↦ Classical.propDecidable (a = b)) k.2) pairH
      (fun _ ↦ ⊤) hτ hcap0 (by norm_num)
  have hQ : ∀ᵐ ω ∂μ, (∀ a, (pairExperiment hB hnull X).observed.path a 0 ω = pairStart) ∧
      ∀ a, Nonempty (SharpRealization (pairExperiment hB hnull X) a ω) := by
    filter_upwards [pair_initial hB hnull X,
      sharp_native (pairExperiment hB hnull X) false (pair_floor hB hnull X false),
      sharp_native (pairExperiment hB hnull X) true (pair_floor hB hnull X true)] with ω h0 hA hB'
    refine ⟨h0, fun a ↦ ?_⟩
    cases a
    · obtain ⟨P, hd, hs, hi, hm, hn⟩ := hA; exact ⟨⟨P, hd, hs, hi, hm, hn⟩⟩
    · obtain ⟨P, hd, hs, hi, hm, hn⟩ := hB'; exact ⟨⟨P, hd, hs, hi, hm, hn⟩⟩
  obtain ⟨good, hgm, -, hg, hmass⟩ := finite_certificate_event μ univ MeasurableSet.univ (ε := 0)
    (by simp) bad (fun _ ↦ rowPrice (1 / 10 ^ 6) ((6 * X.e) ^ 2 * (pairH : ℝ))) hp hQ
  refine ⟨good, hgm, ?_, fun ω hω ↦ ⟨(hg ω hω).1.1, fun a ↦ ?_⟩⟩
  · have hcard : Fintype.card (Σ _ : Bool, CoordinateIndex (Fin 3) 2 Unit Unit) = 42 := by
      simp [Fintype.card_sigma, Fintype.card_sum, Fintype.card_prod]
    have hprice : rowPrice (1 / 10 ^ 6) ((6 * X.e) ^ 2 * (pairH : ℝ)) ≤ 2 / 20000 := by
      have hne : (6 * X.e) ^ 2 * (pairH : ℝ) ≠ 0 := by rw [pairH_coe]; positivity
      unfold rowPrice
      rw [ite_eq_right hne]
      have hx : -(1 / 10 ^ 6 : ℝ) ^ 2 / (2 * ((6 * X.e) ^ 2 * (pairH : ℝ))) ≤ -10 := by
        rw [pairH_coe, div_le_iff₀ (by positivity)]
        have : X.e ^ 2 ≤ (1 / 10 ^ 9) ^ 2 := pow_le_pow_left₀ he.le heX 2
        nlinarith
      have := (Real.exp_le_exp.mpr hx).trans exp_neg_ten_le
      linarith
    have hsum : ∑ _k : (Σ _ : Bool, CoordinateIndex (Fin 3) 2 Unit Unit),
        rowPrice (1 / 10 ^ 6) ((6 * X.e) ^ 2 * (pairH : ℝ)) ≤ 1 / 128 := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      push_cast
      linarith
    have := min_le_right 1 (0 + ∑ _k : (Σ _ : Bool, CoordinateIndex (Fin 3) 2 Unit Unit),
      rowPrice (1 / 10 ^ 6) ((6 * X.e) ^ 2 * (pairH : ℝ)))
    linarith
  · let R := Classical.choice ((hg ω hω).1.2 a)
    refine ⟨R, fun t ht c ↦ ?_⟩
    by_contra hcon
    push Not at hcon
    apply (hg ω hω).2 ⟨a, c⟩
    have hbr : CompleteProjection.stoppedBracket (pairExperiment hB hnull X) a (@coordinateWeight _ (fun a b ↦ Classical.propDecidable (a = b)) c) pairH
        (fun _ ↦ ⊤) ω ≤ ENNReal.ofReal ((6 * X.e) ^ 2 * (pairH : ℝ)) :=
      bracket_before (pairExperiment hB hnull X) a pairH (fun _ ↦ ⊤) ω c (6 * X.e)
        (fun s _ _ ↦ pair_row a X.e _ c)
    refine ⟨⟨t.toNNReal, ?_, ?_⟩, hbr⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht.1, pairH_coe]; exact ht.2
    · rw [R.innovation] at hcon
      change (1 / 10 ^ 6 : ℝ) ≤ |CompleteProjection.innovation (pairExperiment hB hnull X) a
        (@coordinateWeight _ (fun a b ↦ Classical.propDecidable (a = b)) c)
        (ItoFiltration.stopTime ⊤ t.toNNReal) ω|
      rw [ItoFiltration.stopTime_of_le le_top, coordinate_innovation]
      exact hcon.le

/-- Mind `a`'s native binary read: the D7 awareness of its answer content at `19/2`. -/
def pairRead (hB : BrownianFiltration μ ℱ B) (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (X : PairSetup ℱ) (a : Bool) (ω : Ω) : ℝ :=
  if (pairMind a X.e).reads.awarenessBar ≤
      mindActivity ((pairExperiment hB hnull X).observed.path a pairH ω) 2 then 1 else 0

/-- Each mind's native binary read has squared error at most `1/128` against `PQ`. -/
theorem pair_read_risk (X : PairSetup ℱ) (heX : X.e ≤ 1 / 10 ^ 9) (a : Bool) :
    ∫ ω, (X.P ω * X.Q ω - pairRead hB hnull X a ω) ^ 2 ∂μ ≤ 1 / 128 := by
  obtain ⟨good, hgm, hmass, hgood⟩ := pair_noise_event (hB := hB) (hnull := hnull) X heX
  have hbar : (pairMind a X.e).reads.awarenessBar = 1 / 100000 := by
    change ((1 / 100000 : ℚ) : ℝ) = 1 / 100000; norm_num
  have hPm : Measurable X.P := X.P_known.mono (ℱ.le _) le_rfl
  have hQm : Measurable X.Q := X.Q_known.mono (ℱ.le _) le_rfl
  have hZ : Measurable fun ω ↦ X.P ω * X.Q ω := hPm.mul hQm
  have hRm : Measurable (pairRead hB hnull X a) := by
    have hpath : Measurable fun ω ↦ (pairExperiment hB hnull X).observed.path a pairH ω :=
      (((pairExperiment hB hnull X).observed.adapted a pairH).mono (ℱ.le pairH)).measurable
    have hx : Measurable fun ω ↦ mindActivity ((pairExperiment hB hnull X).observed.path a pairH ω) 2 :=
      (measurable_pi_apply _).comp hpath
    exact Measurable.ite (measurableSet_le measurable_const hx) measurable_const measurable_const
  have hPQ (ω : Ω) : X.P ω * X.Q ω = 0 ∨ X.P ω * X.Q ω = 1 := by
    rcases X.P_binary ω with h | h <;> rcases X.Q_binary ω with h' | h' <;> simp [h, h']
  have h01 : ∀ ω, pairRead hB hnull X a ω ∈ Icc (0 : ℝ) 1 ∧ X.P ω * X.Q ω ∈ Icc (0 : ℝ) 1 ∧
      X.P ω * X.Q ω ∈ Icc (0 : ℝ) 1 := by
    intro ω
    have hr : pairRead hB hnull X a ω ∈ Icc (0 : ℝ) 1 := by
      unfold pairRead; split_ifs <;> norm_num
    rcases hPQ ω with h | h <;> rw [h] <;> exact ⟨hr, by norm_num, by norm_num⟩
  have hclose : ∀ ω ∈ good, |pairRead hB hnull X a ω - X.P ω * X.Q ω| ≤ 0 := by
    intro ω hω
    obtain ⟨h0, hR⟩ := hgood ω hω
    obtain ⟨R, hξ⟩ := hR a
    obtain ⟨R', hξ'⟩ := hR (!a)
    have hiff := pair_read_of R R' (h0 a) (h0 (!a)) hξ hξ'
    have hbits : X.bit a ω * X.bit (!a) ω = X.P ω * X.Q ω := by
      cases a
      · rfl
      · change X.Q ω * X.P ω = _; ring
    unfold pairRead
    rw [hbar, ← hbits]
    by_cases hboth : X.bit a ω = 1 ∧ X.bit (!a) ω = 1
    · rw [ite_eq_left (hiff.mpr hboth), hboth.1, hboth.2]; norm_num
    · rw [ite_eq_right (fun h ↦ hboth (hiff.mp h))]
      have h0' : X.bit a ω * X.bit (!a) ω = 0 := by
        rcases X.bit_binary a ω with h1 | h1 <;> rcases X.bit_binary (!a) ω with h2 | h2 <;>
          simp_all
      rw [h0']; norm_num
  have hT := read_loss_transfer (μ := μ) hRm hZ hZ h01 hgm le_rfl hclose
  have hzero : ∫ ω, (X.P ω * X.Q ω - X.P ω * X.Q ω) ^ 2 ∂μ = 0 := by simp
  have hc : μ.real goodᶜ ≤ 1 / 128 := by
    rw [measureReal_compl hgm, probReal_univ]; linarith
  have hsq : ∫ ω, (X.P ω * X.Q ω - pairRead hB hnull X a ω) ^ 2 ∂μ =
      ∫ ω, (pairRead hB hnull X a ω - X.P ω * X.Q ω) ^ 2 ∂μ := by
    congr 1; funext ω; ring
  rw [hsq]
  linarith

end
end MindFormal.A705SharedDescriptions
