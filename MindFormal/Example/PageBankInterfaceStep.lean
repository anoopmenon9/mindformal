import MindFormal.Example.PageBankCertificates
set_option linter.style.header false

/-! On the actual own run, one agreeing block with its original innovation
certificate preserves all state certificates and contains native focus. -/
namespace MindFormal.PageBank.InWorld
noncomputable section
open Set
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
variable (P : Program M n) (s : ℝ) (hs : 0 < s)
  (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G)
  (H : ℝ≥0) (W : ConstructedWorld (PageFamily.mind (parameters s hs)) G)

local notation "bank" => experimentWorld P s hs G hG H W
local notation "clock" => blockClock P s hs G hG H W

/-- Entering bounds are extracted from the retained state certificates. -/
theorem certificates_bounds (K : Set Ω) {k : ℕ} {ω : Ω}
    (hc : ω ∈ certificates P s hs G hG H W K k) :
    ((bank).supportHistory ω).path (clock k ω) ∈ boundsRegion (relationScale k) := by
  cases k with
  | zero =>
    simpa only [blockClock, Nat.cast_zero, zero_mul, add_zero, relationScale,
      pow_zero, mul_one, boundsRegion, mem_ofPred_eq] using
      And.intro hc.2.1 (And.intro hc.2.2.1 hc.2.2.2.1)
  | succ k => exact hc.1.2.1

/-- The input on an agreeing block is the gate input for the ideal current
marks, derived from the original action record and every earlier state certificate. -/
theorem certificates_input (K : Set Ω) (j : Fin n) {ω : Ω}
    (hc : ω ∈ certificates P s hs G hG H W K j)
    (hI : ω ∈ blockAgreement P s hs G hG H W j) :
    ∀ r ∈ Ioc (clock j ω : ℝ) ((clock j ω : ℝ) + 1 / 5),
      ((bank).supportHistory ω).input r = PageDelivery.gateInput (inputScale j)
        (idealMarks P j (P.gates j).1) (idealMarks P j (P.gates j).2.1) := by
  let B := clock (j.val + 1) ω
  let S := ((bank).supportHistory ω).native B false
  let c (l : Fin n) : Fin 3 := ((S.search (l.val + 1)).event).elim 0 Prod.snd
  have hp := certificates_native P s hs G hG H W K j.isLt.le hc B
    (clock_mono P s hs G hG H W (Nat.le_succ _) ω)
  have hprev (l : Fin n) (hl : l.val < j.val) :
      (S.search (l.val + 1)).event = some ((clock (l.val + 1) ω : ℝ), c l) ∧
      correct (idealMarks P l (P.gates l).1) (idealMarks P l (P.gates l).2.1) (c l) := by
    obtain ⟨i, hi, hb⟩ := hp.2 l hl
    have hci : c l = i := by dsimp [c]; rw [hi]; rfl
    exact ⟨by rwa [hci], by rwa [hci]⟩
  have hm := copiedMarks_eq_of_bits P c j.isLt.le
    (fun l hl ↦ correct_decodes _ _ _ (hprev l hl).2)
  intro r hr
  rw [hI r (by simpa only [blockClock_succ, NNReal.coe_add, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat] using hr)]
  have hu := routing_on_gate P s hs G hG H ω W B
    (headerClock P s hs G hG H W ω).coe_nonneg c j (by
      dsimp [B, blockClock]
      simp only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
        Nat.cast_add, Nat.cast_one]
      exact le_rfl) (by
        simpa only [blockClock, Nat.cast_zero, zero_mul, add_zero] using hp.1)
      (fun l hl ↦ by
        simpa only [blockClock, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
          NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Nat.cast_add, Nat.cast_one]
          using (hprev l hl).1) r (by
        simpa only [blockClock, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
          NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hr)
  simpa only [hm, B, presented] using hu

/-- The certificate implication is pathwise on the solver's derived full-measure
event. The presentation premise is later charged solely as a failure set. -/
theorem certificates_step (K : Set Ω) (j : Fin n) {ω : Ω}
    (hω : (bank).own.data.toPhysicalNoiseData.Good ω)
    (hc : ω ∈ certificates P s hs G hG H W K j)
    (hn : ω ∉ blockExcursion P s hs G hG H W j)
    (hI : ω ∈ blockAgreement P s hs G hG H W j) :
    ω ∈ certificates P s hs G hG H W K (j.val + 1) ∧
    ∃ k t i, t ∈ Icc ((clock j ω : ℝ) + 1 / 10) (clock (j.val + 1) ω : ℝ) ∧
      ((((bank).supportHistory ω).native (clock (j.val + 1) ω) true).search k).event =
        some (t, i) := by
  let a : ℝ := clock j ω
  let run := (bank).supportHistory ω
  let b₁ := idealMarks P j (P.gates j).1
  let b₂ := idealMarks P j (P.gates j).2.1
  have ha : 0 ≤ a := (clock j ω).coe_nonneg
  have hsuc : (clock (j.val + 1) ω : ℝ) = a + 1 / 5 := by
    simp only [blockClock_succ, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat, a]
  have hz := certificates_bounds P s hs G hG H W K hc
  have hx : ∀ i, mindActivity (run.state a) i ≤ 91 / 100 := by
    simpa only [run, a, PhysicalGlobalData.state, PhysicalGlobalData.realPath,
      ContinuousMap.coe_mk, Real.toNNReal_coe] using hz.1
  have hr : ∀ i, mindTrace (run.state a) i () ≤ 1 := by
    simpa only [run, a, PhysicalGlobalData.state, PhysicalGlobalData.realPath,
      ContinuousMap.coe_mk, Real.toNNReal_coe] using hz.2.1
  have hW : ∀ i l, |mindRelation (run.state a) i l| ≤ relationScale j := by
    simpa only [run, a, PhysicalGlobalData.state, PhysicalGlobalData.realPath,
      ContinuousMap.coe_mk, Real.toNNReal_coe] using hz.2.2
  have hxx r (hrr : r ∈ Icc a (a + 1 / 5)) i :
      |run.driver r.toNNReal (.inr (.inl i)) -
        run.driver a.toNNReal (.inr (.inl i))| ≤ 1 / 1000 := by
    simpa only [run, a, billedRow, Real.toNNReal_coe] using
      driver_of_no_excursion P s hs G hG H W hω hn (by simpa only
        [a, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hrr)
        (.inr i)
  have hww r (hrr : r ∈ Icc a (a + 1 / 5)) i l :
      |run.driver r.toNNReal (.inl (i, l)) -
        run.driver a.toNNReal (.inl (i, l))| ≤ 1 / 1000 := by
    simpa only [run, a, billedRow, Real.toNNReal_coe] using
      driver_of_no_excursion P s hs G hG H W hω hn (by simpa only
        [a, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hrr)
        (.inl (i, l))
  have hu := certificates_input P s hs G hG H W K j hc hI
  have hin r (hrr : r ∈ Ioc a (a + 1 / 5)) i :
      run.input r i ≤ 10 * (100 * (1 + relationScale j)) := by
    rw [hu r hrr]
    change PageDelivery.gateInput (100 * (1 + relationScale j)) b₁ b₂ i ≤ _
    cases b₁ <;> cases b₂ <;> fin_cases i <;>
      norm_num [PageDelivery.gateInput, inputScale] <;> linarith [relationScale_ge j]
  have hscore := block_action_scores P s hs G hG H W ω ha (relationScale_ge j)
    b₁ b₂ hx hr hW hu hxx hww
  have hready : ω ∈ releaseReady P s hs G hG H W (j.val + 1) := by
    change run.path (clock (j.val + 1) ω) ∈ releaseRegion P (j.val + 1)
    have hval : (run.path (clock (j.val + 1) ω)).val = run.state (a + 1 / 5) := by
      rw [← hsuc]
      simp only [PhysicalGlobalData.state, PhysicalGlobalData.realPath,
        ContinuousMap.coe_mk, Real.toNNReal_coe]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      rw [hval]
      exact (block_activity_terminal P s hs G hG H W ω ha hx hxx i).le.trans
        (by norm_num)
    · rw [hval]
      exact block_trace P s hs G hG H W ω ha (by linarith) hx hr hxx
    · intro i l
      rw [hval]
      have hb := block_relations P s hs G hG H W ω ha (by linarith)
        (by linarith : a + 1 / 5 - a ≤ 1 / 5) (relationScale_ge j)
        hx hW hin hxx hww i l
      have hR : relationScale (j.val + 1) = (103 / 100) * relationScale j := by
        simp only [relationScale, pow_succ]
        ring
      rw [hR]
      exact hb.le
    · intro l hl
      have hlj : l = j := Fin.ext (by omega)
      subst l
      rw [hval]
      exact ⟨fun i hi ↦ (hscore.1 i hi).le.trans' (by norm_num),
        fun i hi ↦ (hscore.2 i hi).trans (by norm_num)⟩
  refine ⟨⟨⟨hc, hready⟩, hn⟩, ?_⟩
  simpa only [hsuc, a] using block_native_focus P s hs G hG H W ω ha (relationScale_ge j)
    b₁ b₂ hx hr hW hu hxx hww (clock (j.val + 1) ω) hsuc.ge

end
end MindFormal.PageBank.InWorld
