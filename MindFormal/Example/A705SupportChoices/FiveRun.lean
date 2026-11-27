import MindFormal.Example.A705SupportChoices.FiveCase

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.16.9: one mind's run through the first cycle from a checked case. On a good path
whose input is the calendar read from the actual records, and whose native V race turns
the race margins into recorded acts, the mind's first four acts are the requested acts of
the four exposures, each within `1/8` of its exposure's start, its fifth act is the free act
the case's larger value selects, within `1/5` of the free release, and the case's bands
hold at the free release. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory CountableContinuationRepair FiveBands
open scoped NNReal BigOperators

theorem cycleInput_at (S0 : Fin 5 → Bool) (lab : Fin 5 → ℕ → Fin 3 ⊕ Unit) (a : Fin 5) (c : ℕ)
    {e : ℕ} (he : e < 4) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 110) (i : Fin 3) :
    cycleInput S0 lab a c (110 * e + w) i = expo S0 lab a c e w i := by
  interval_cases e
  · have h1 : (110 * ((0 : ℕ) : ℝ) + w) < 110 := by push_cast; linarith
    simp only [cycleInput, h1, ite_true]; congr 1; push_cast; ring
  · have h1 : ¬ (110 * ((1 : ℕ) : ℝ) + w) < 110 := by push_cast; linarith
    have h2 : (110 * ((1 : ℕ) : ℝ) + w) < 220 := by push_cast; linarith
    simp only [cycleInput, h1, h2, ite_true, ite_false]; congr 1; push_cast; ring
  · have h1 : ¬ (110 * ((2 : ℕ) : ℝ) + w) < 110 := by push_cast; linarith
    have h2 : ¬ (110 * ((2 : ℕ) : ℝ) + w) < 220 := by push_cast; linarith
    have h3 : (110 * ((2 : ℕ) : ℝ) + w) < 330 := by push_cast; linarith
    simp only [cycleInput, h1, h2, h3, ite_true, ite_false]; congr 1; push_cast; ring
  · have h1 : ¬ (110 * ((3 : ℕ) : ℝ) + w) < 110 := by push_cast; linarith
    have h2 : ¬ (110 * ((3 : ℕ) : ℝ) + w) < 220 := by push_cast; linarith
    have h3 : ¬ (110 * ((3 : ℕ) : ℝ) + w) < 330 := by push_cast; linarith
    have h4 : (110 * ((3 : ℕ) : ℝ) + w) < 440 := by push_cast; linarith
    simp only [cycleInput, h1, h2, h3, h4, ite_true, ite_false]; congr 1; push_cast; ring

theorem fiveInput_first (S0 : Fin 5 → Bool) (lab : Fin 5 → ℕ → Fin 3 ⊕ Unit) (a : Fin 5)
    {e : ℕ} (he : e < 4) {t : ℝ} (ht0 : 110 * (e : ℝ) ≤ t) (ht : t < 110 * e + 110) (i : Fin 3) :
    fiveInput S0 t lab a i = expo S0 lab a 0 e (t - 110 * e) i := by
  have he' : (e : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp he
  have h450 : t < 450 := by linarith
  have := cycleInput_at S0 lab a 0 he (w := t - 110 * e) (by linarith) (by linarith) i
  rw [show 110 * (e : ℝ) + (t - 110 * e) = t by ring] at this
  simp only [fiveInput, h450, ite_true]
  exact this

theorem exAct_cueU (e : ℕ) (i : Fin 3) :
    ((cueU e i : ℚ) : ℝ) = if i = exAct e then 1 else 0 := by
  unfold cueU exAct v3
  fin_cases i <;> split_ifs <;> simp_all

theorem expo_rise (S0 : Fin 5 → Bool) (lab : Fin 5 → ℕ → Fin 3 ⊕ Unit) (a : Fin 5) (c e : ℕ)
    {w : ℝ} (hw : w < 2) (i : Fin 3) : expo S0 lab a c e w i = ((cueU e i : ℚ) : ℝ) := by
  have h1 : w < 100 := by linarith
  have h2 : ¬ (2 ≤ w ∧ i = 2) := fun h ↦ by linarith [h.1]
  simp only [expo, h1, h2, ite_true, ite_false, add_zero]
  rw [exAct_cueU]

theorem expo_pay (S0 : Fin 5 → Bool) (lab : Fin 5 → ℕ → Fin 3 ⊕ Unit) (a : Fin 5) (c e : ℕ)
    {w : ℝ} (hw2 : 2 ≤ w) (hw : w < 100) (i : Fin 3) {y : ℚ} (hy : payoffInput S0 lab a c e = (y : ℝ) / 10 ^ 4) :
    expo S0 lab a c e w i = ((payU e y i : ℚ) : ℝ) := by
  simp only [expo, hw, ite_true, hw2, true_and]
  rw [hy]
  unfold payU v3
  have hex : exAct e ≠ 2 := by unfold exAct; split_ifs <;> decide
  fin_cases i <;> unfold exAct at hex ⊢ <;> split_ifs <;> simp_all

theorem expo_drain (S0 : Fin 5 → Bool) (lab : Fin 5 → ℕ → Fin 3 ⊕ Unit) (a : Fin 5) (c e : ℕ)
    {w : ℝ} (hw : 100 ≤ w) (i : Fin 3) : expo S0 lab a c e w i = ((zeroU i : ℚ) : ℝ) := by
  have h1 : ¬ w < 100 := not_lt.mpr hw
  simp only [expo, h1, ite_false]
  unfold zeroU v3; fin_cases i <;> simp

theorem fiveInput_offer (S0 : Fin 5 → Bool) (lab : Fin 5 → ℕ → Fin 3 ⊕ Unit) (a : Fin 5)
    {t : ℝ} (ht0 : 440 ≤ t) (ht : t < 445) (i : Fin 3) :
    fiveInput S0 t lab a i = ((offerU i : ℚ) : ℝ) := by
  have h450 : t < 450 := by linarith
  have h1 : ¬ t < 110 := by linarith
  have h2 : ¬ t < 220 := by linarith
  have h3 : ¬ t < 330 := by linarith
  have h4 : ¬ t < 440 := by linarith
  simp only [fiveInput, cycleInput, h450, h1, h2, h3, h4, ht, ite_true, ite_false]
  unfold offerU v3; fin_cases i <;> simp

/-- The payoff the world returns for the mind's actual act of exposure `e` in the first
cycle, once that act is in the past. -/
theorem payoffInput_first (S0 : Fin 5 → Bool) (a : Fin 5) {k : ℕ}
    (hpay : ∀ L : Bool, payoffOf S0 a L = if L then (k : ℝ) else 4 - k)
    (rec : Fin 5 → FiniteActionHistory (Fin 3)) {e : ℕ} {s te : ℝ} (hte : te < s)
    (hslot : (rec a).val e = (te, Sum.inl (exAct e))) :
    payoffInput S0 (fun b j ↦ ((actionPast s (rec b)).val j).2) a 0 e = ((payY k e : ℚ) : ℝ) / 10 ^ 4 := by
  have hpast : (actionPast s (rec a)).val e = (rec a).val e := by
    simp only [actionPast, hslot, hte, ite_true]
  unfold payoffInput
  rw [show 5 * 0 + e = e by omega]
  beta_reduce
  rw [hpast, hslot]
  have hret : retainedOf S0 (fun b j ↦ ((actionPast s (rec b)).val j).2) 0 = S0 := by
    funext j; simp [retainedOf]
  unfold commitOf exAct payY
  split_ifs with h
  · simp only [Fin.val_zero, ite_true]
    rw [hret, hpay]; push_cast; simp
  · have h1 : ((1 : Fin 3) : ℕ) = 1 := rfl
    simp only [Fin.val_one, one_ne_zero, ite_false, ite_true]
    rw [hret, hpay]; push_cast; simp

/-- The run's interface to the experiment: the good path, the calendar input read from the
actual records, the payoff table, the prepared start, and V's native race turning margins
into recorded acts with the carried refractory release. -/
structure RunHyp (G : SharpPath 3 2 Unit Unit) (S0 : Fin 5 → Bool) (a : Fin 5) (k : ℕ)
    (rec : Fin 5 → FiniteActionHistory (Fin 3)) (rel : ℕ → ℝ) : Prop where
  good : Good G 441
  input : ∀ t ∈ Icc (0 : ℝ) 441, ∀ i, G.input t i =
    fiveInput S0 t (fun b j ↦ ((actionPast t (rec b)).val j).2) a i
  pay : ∀ L : Bool, payoffOf S0 a L = if L then (k : ℝ) else 4 - k
  rel0 : rel 0 = 0
  race : ∀ (m : ℕ) (w : Fin 3) (L U : ℝ), 0 ≤ L → L ≤ U → rel m ≤ U → U ≤ 441 →
    (∀ t, rel m ≤ t → t < L → ∀ j, guardR G j t < 0) → 0 ≤ guardR G w U →
    (∀ t ∈ Icc L U, ∀ j, j ≠ w → 0 ≤ guardR G j t → 0 ≤ guardR G w t ∧ scoreR G j t < scoreR G w t) →
    ∃ t ∈ Icc L U, (rec a).val m = (t, Sum.inl w) ∧ rel (m + 1) = t + 105

/-- The run's state entering exposure `e`. -/
def Inv (G : SharpPath 3 2 Unit Unit) (a : Fin 5) (rec : Fin 5 → FiniteActionHistory (Fin 3)) (rel : ℕ → ℝ)
    (C : CaseData) (e : ℕ) : Prop :=
  BandsAt G (C.startR e) (110 * e) ∧ rel e ≤ 110 * e ∧
    (∀ t, rel e ≤ t → t < 110 * e → ∀ j, guardR G j t < 0) ∧
    ∀ j < e, ∃ t ∈ Icc (110 * (j : ℝ)) (110 * j + 1 / 8), (rec a).val j = (t, Sum.inl (exAct j))

variable {G : SharpPath 3 2 Unit Unit} {S0 : Fin 5 → Bool} {a : Fin 5} {k : ℕ}
  {rec : Fin 5 → FiniteActionHistory (Fin 3)} {rel : ℕ → ℝ}

theorem cast110 (e : ℕ) (c : ℚ) : ((110 * (e : ℚ) + c : ℚ) : ℝ) = 110 * (e : ℝ) + c := by push_cast; ring

/-- One exposure. -/
theorem expo_step (hR : RunHyp G S0 a k rec rel) {C : CaseData} {e : ℕ} (he : e < 4)
    (hE : ExpoOK k C e) (hI : Inv G a rec rel C e) : Inv G a rec rel C (e + 1) := by
  obtain ⟨hpR, hsR, heR, hpP, hsP, heP, hpD, hsD, heD, hrise, hdrain⟩ := hE
  obtain ⟨hB, hrel, hbefore, hslots⟩ := hI
  have he3 : (e : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp he
  have hg := hR.good
  have c0 : ((110 * e : ℚ) : ℝ) = 110 * (e : ℝ) := by push_cast; ring
  have cR : (endT (110 * e) (C.R e) : ℝ) = 110 * e + 2 := by rw [heR]; exact cast110 e 2
  have cP0 : ((110 * e + 2 : ℚ) : ℝ) = 110 * e + 2 := cast110 e 2
  have cP : (endT (110 * e + 2) (C.P e) : ℝ) = 110 * e + 100 := by rw [heP]; exact cast110 e 100
  have cD0 : ((110 * e + 100 : ℚ) : ℝ) = 110 * e + 100 := cast110 e 100
  have cD : (endT (110 * e + 100) (C.D e) : ℝ) = 110 * e + 110 := by rw [heD]; exact cast110 e 110
  -- the rise
  have huR : ∀ s ∈ Ico ((110 * e : ℚ) : ℝ) (endT (110 * e) (C.R e)), ∀ i, G.input s i = cueU e i := by
    intro s hs i
    rw [cR, c0] at hs
    rw [hR.input s ⟨by linarith [hs.1], by linarith [hs.2]⟩ i, fiveInput_first _ _ _ he hs.1 (by linarith [hs.2]) i]
    exact expo_rise _ _ _ _ _ (by linarith [hs.2]) i
  obtain ⟨hBR, hfR⟩ := piece_sound hg (C.R e) (C.startR e) (110 * e) hpR hsR (by rw [cR]; linarith) huR
    (by rw [c0]; exact hB)
  -- the requested act
  have hrise' := hrise
  unfold riseB at hrise'
  rcases hRe : C.R e with _ | ⟨⟨P1, S1⟩, _ | ⟨⟨P2, S2⟩, rest⟩⟩
  · rw [hRe] at hrise'; exact absurd hrise' (by simp)
  · rw [hRe] at hrise'; exact absurd hrise' (by simp)
  rw [hRe] at hrise' hfR
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrise'
  obtain ⟨⟨⟨⟨⟨hr1, hr2⟩, hq2⟩, ha1⟩, ha2⟩, hb2⟩ := hrise'
  have hf1 := hfR (P1, C.startR e, S1) (by simp [triples])
  have hf2 := hfR (P2, S1, S2) (by simp [triples])
  have ha1' : (P1.a : ℝ) = 110 * e := by rw [ha1]; exact c0
  have ha2' : (P2.a : ℝ) = P1.b := by rw [ha2]
  have hb2' : (P2.b : ℝ) = 110 * e + 1 / 8 := by rw [hb2]; push_cast; ring
  obtain ⟨te, hte, hslot, hrel'⟩ := hR.race e (exAct e) (110 * e) (110 * e + 1 / 8) (by positivity)
    (by linarith) (by linarith) (by linarith) hbefore
    (by
      have := qual_sound hg hq2 (b := (P2.b : ℝ)) (by rw [hb2']; positivity) (by rw [hb2']; linarith) hf2.2
      rw [hb2'] at this; exact this)
    (by
      intro t ht j hj hgj
      exfalso
      by_cases htb : t ≤ P1.b
      · exact absurd hgj (not_le.mpr (rival_sound hr1 hf1.1 t ⟨by rw [ha1']; exact ht.1, htb⟩ j hj))
      · exact absurd hgj (not_le.mpr (rival_sound hr2 hf2.1 t ⟨by rw [ha2']; exact (not_le.mp htb).le,
          by rw [hb2']; exact ht.2⟩ j hj)))
  -- the returned payoff
  have huP : ∀ s ∈ Ico ((110 * e + 2 : ℚ) : ℝ) (endT (110 * e + 2) (C.P e)), ∀ i,
      G.input s i = payU e (payY k e) i := by
    intro s hs i
    rw [cP, cP0] at hs
    rw [hR.input s ⟨by linarith [hs.1], by linarith [hs.2]⟩ i,
      fiveInput_first _ _ _ he (by linarith [hs.1]) (by linarith [hs.2]) i]
    exact expo_pay _ _ _ _ _ (by linarith [hs.1]) (by linarith [hs.2]) i
      (payoffInput_first S0 a hR.pay rec (by linarith [hte.2, hs.1]) hslot)
  have hBR' : BandsAt G (C.endR e) ((110 * e + 2 : ℚ) : ℝ) := by
    rw [cP0]; have := hBR; rw [cR, hRe] at this; unfold CaseData.endR; rw [hRe]; exact this
  obtain ⟨hBP, -⟩ := piece_sound hg (C.P e) (C.endR e) (110 * e + 2) hpP hsP (by rw [cP]; linarith) huP hBR'
  -- the drain
  have huD : ∀ s ∈ Ico ((110 * e + 100 : ℚ) : ℝ) (endT (110 * e + 100) (C.D e)), ∀ i,
      G.input s i = zeroU i := by
    intro s hs i
    rw [cD, cD0] at hs
    rw [hR.input s ⟨by linarith [hs.1], by linarith [hs.2]⟩ i,
      fiveInput_first _ _ _ he (by linarith [hs.1]) (by linarith [hs.2]) i]
    exact expo_drain _ _ _ _ _ (by linarith [hs.1]) i
  have hBP' : BandsAt G (C.endP e) ((110 * e + 100 : ℚ) : ℝ) := by
    rw [cD0]; have := hBP; rw [cP] at this; exact this
  obtain ⟨hBD, hfD⟩ := piece_sound hg (C.D e) (C.endP e) (110 * e + 100) hpD hsD (by rw [cD]; linarith) huD hBP'
  -- the next exposure
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cD] at hBD
    have h : ((110 * ((e + 1 : ℕ) : ℝ)) : ℝ) = 110 * e + 110 := by push_cast; ring
    rw [h]; exact hBD
  · rw [hrel']; push_cast; linarith [hte.2]
  · intro t ht1 ht2 j
    unfold drainB at hdrain
    rcases hl : (triples (C.endP e) (C.D e)).getLast? with _ | p
    · rw [hl] at hdrain; exact absurd hdrain (by simp)
    rw [hl] at hdrain
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdrain
    obtain ⟨⟨hq, hpa⟩, hpb⟩ := hdrain
    have hf := hfD p (List.mem_of_getLast? hl)
    have hpa' : (p.1.a : ℝ) ≤ 110 * e + 105 := by
      have := (Rat.cast_le (K := ℝ)).mpr hpa; push_cast at this; linarith
    have hpb' : (p.1.b : ℝ) = 110 * e + 110 := by rw [hpb]; exact cast110 e 110
    rw [hrel'] at ht1
    push_cast at ht2
    exact quiet_sound hq hf.1 t ⟨by linarith [hte.1], by linarith⟩ j
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact hslots j hj
    · exact ⟨te, hte, hslot⟩

theorem otherOf_cases (w j : Fin 3) (hw : w.val < 2) (hj : j.val < 2) (hjw : j ≠ w) : j = otherOf w := by
  fin_cases w <;> fin_cases j <;> simp_all [otherOf]

/-- THE FIRST CYCLE OF ONE MIND. -/
theorem five_run (hR : RunHyp G S0 a k rec rel) {seed : Bool} {C : CaseData} (hC : CaseOK seed k C)
    (hx0 : ∀ i, xA G i 0 = 0) (hr0 : ∀ i, rT G i 0 = 0) (hv0 : ∀ i, vT G i 0 = startV seed i) :
    (∀ e : ℕ, e < 4 → ∃ t ∈ Icc (110 * (e : ℝ)) (110 * e + 1 / 8), (rec a).val e = (t, Sum.inl (exAct e))) ∧
    (∃ t ∈ Icc (440 : ℝ) (440 + 1 / 5), (rec a).val 4 = (t, Sum.inl (winnerOf seed k))) ∧
    BandsAt G (C.endD 3) 440 := by
  obtain ⟨hS0, hE0, hE1, hE2, hE3, hpQ, hsQ, heQ, hdom, hqual, -⟩ := hC
  have hg := hR.good
  have hI0 : Inv G a rec rel C 0 := by
    refine ⟨fun i ↦ ⟨?_, ?_, ?_⟩, by rw [hR.rel0]; simp, fun t h1 h2 ↦ ?_, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    · have hm : G.targetConv i 0 = 0 := by
        unfold SharpPath.targetConv; rw [expConv_zero]; exact hx0 i
      simp only [CaseData.startR, Nat.cast_zero, mul_zero, hm]
      have h := hS0 i
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2.1⟩
    · simp only [CaseData.startR, Nat.cast_zero, mul_zero, hr0]
      have h := hS0 i
      exact ⟨by exact_mod_cast h.2.2.1, by exact_mod_cast h.2.2.2.1⟩
    · simp only [CaseData.startR, Nat.cast_zero, mul_zero, hv0]
      have h := hS0 i
      exact ⟨by exact_mod_cast h.2.2.2.2.1, by exact_mod_cast h.2.2.2.2.2⟩
    · rw [hR.rel0] at h1; simp at h2; linarith
  have hI4 := expo_step hR (by norm_num) hE3 (expo_step hR (by norm_num) hE2
    (expo_step hR (by norm_num) hE1 (expo_step hR (by norm_num) hE0 hI0)))
  obtain ⟨hB4, hrel4, hbefore4, hslots⟩ := hI4
  have c440 : ((440 : ℚ) : ℝ) = 440 := by norm_num
  have cQ : (endT 440 C.Q : ℝ) = 440 + 1 / 5 := by rw [heQ]; push_cast; ring
  have hB4' : BandsAt G (C.endD 3) ((440 : ℚ) : ℝ) := by
    rw [c440]; have := hB4; norm_num at this; exact this
  have huQ : ∀ s ∈ Ico ((440 : ℚ) : ℝ) (endT 440 C.Q), ∀ i, G.input s i = offerU i := by
    intro s hs i
    rw [cQ, c440] at hs
    rw [hR.input s ⟨by linarith [hs.1], by linarith [hs.2]⟩ i]
    exact fiveInput_offer _ _ _ hs.1 (by linarith [hs.2]) i
  obtain ⟨hBQ, hfQ⟩ := piece_sound hg C.Q (C.endD 3) 440 hpQ hsQ (by rw [cQ]; norm_num) huQ hB4'
  set w := winnerOf seed k
  have hw : w.val < 2 := hqual.1
  obtain ⟨t4, ht4, hslot4, -⟩ := hR.race 4 w 440 (440 + 1 / 5) (by norm_num) (by norm_num)
    (by norm_num at hrel4 ⊢; linarith)
    (by norm_num)
    (fun t h1 h2 j ↦ hbefore4 t h1 (by norm_num; exact h2) j)
    (by
      have := qual_sound hg hqual (b := (endT 440 C.Q : ℝ)) (by rw [cQ]; norm_num) (by rw [cQ]; norm_num) hBQ
      rw [cQ] at this; exact this)
    (by
      intro t ht j hj hgj
      have hj2 : j.val < 2 := by
        by_contra h
        unfold guardR at hgj; rw [ite_eq_right h] at hgj; norm_num at hgj
      have hjo := otherOf_cases w j hw hj2 hj
      obtain ⟨p, hp, htp⟩ := triples_cover C.Q (C.endD 3) 440 hpQ hsQ t ⟨by rw [c440]; exact ht.1,
        by rw [cQ]; exact ht.2⟩ (by
          intro h; rw [h] at heQ; simp [endT] at heQ)
      have hwin := triples_window C.Q (C.endD 3) 440 hpQ hsQ p hp
      have hsc := dom_sound hg (hdom p hp) (hfQ p hp).1
        (by have := (Rat.cast_le (K := ℝ)).mpr hwin.1; push_cast at this; linarith)
        (by have := (Rat.cast_le (K := ℝ)).mpr hwin.2.2; rw [heQ] at this; push_cast at this; linarith) t htp
      rw [← hjo] at hsc
      refine ⟨?_, hsc⟩
      unfold guardR at hgj ⊢
      rw [ite_eq_left hj2] at hgj
      rw [ite_eq_left hw]
      unfold scoreR at hsc
      linarith)
  exact ⟨fun e he ↦ hslots e he, ⟨t4, ht4, hslot4⟩, by norm_num at hB4; exact hB4⟩

/-- The compared contrast at the free release lies within `1/16` of FM1.3's. -/
theorem five_contrast (hg : Good G 441) {seed : Bool} {C : CaseData} (hC : CaseOK seed k C)
    (hB : BandsAt G (C.endD 3) 440) :
    |(vV G 1 440 - vV G 0 440) - refOf seed k| ≤ 1 / 16 := by
  have hcon := hC.2.2.2.2.2.2.2.2.2.2
  have h1 := (hB 1).2.2
  have h0 := (hB 0).2.2
  have hξ1 := abs_le.mp (hg.noise 440 ⟨by norm_num, by norm_num⟩ (.inr (.inr (.inl (1, 0, ())))))
  have hξ0 := abs_le.mp (hg.noise 440 ⟨by norm_num, by norm_num⟩ (.inr (.inr (.inl (0, 0, ())))))
  have hl := (Rat.cast_le (K := ℝ)).mpr hcon.1
  have hh := (Rat.cast_le (K := ℝ)).mpr hcon.2
  push_cast at hl hh
  unfold vT at h1 h0
  unfold vV
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h0.1, h0.2]

end
end MindFormal.A705SupportChoices
