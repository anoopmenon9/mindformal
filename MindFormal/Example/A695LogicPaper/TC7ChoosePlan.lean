import MindFormal.Example.A695LogicPaper.TC7Plan

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set

private theorem positive_budget {C d δ : ℝ} (hC : 0 ≤ C) (hd : 0<d) (hδ : 0<δ) :
    ∃ s>0,s ≤ d ∧ C*s<δ := by
  let B := min d (δ/(C+1))
  have hB : 0<B := lt_min hd (div_pos hδ (by linarith))
  refine ⟨B/2,by positivity,(by linarith [min_le_left d (δ/(C+1))]),?_⟩
  have hlt : B/2<δ/(C+1) := by
    have h := min_le_right d (δ/(C+1))
    dsimp only [B] at hB ⊢
    linarith
  have h := (lt_div_iff₀ (show 0<C+1 by linarith)).mp hlt
  nlinarith

set_option maxHeartbeats 1600000 in
-- The joint finite-rate construction checks all coupled numerical budgets together.
/-- All write, relaxation, trace and arrival budgets have one finite
positive choice of primitive parameters. The construction fixes the
instruction loads before either rate and introduces no native success
event as an assumption. -/
theorem exists_finite_read_plan {ε : ℝ}
    (hε : ε∈Ioc (0 : ℝ) (1/10000000000)) : Nonempty (FiniteReadPlan ε) := by
  obtain ⟨hq,hqn,hA,hAn,hC,hCr⟩ := plan_coefficients_nonneg hε.1
  have hs := read_step_bounds.1.1
  have htol := (phase_tolerance_bounds hε).1.1
  have hD := (phase_tolerance_bounds hε).2.1
  let Cb := quietNoise+auxiliaryNoise ε+1
  let db := min (1/1000) (min (ε*cueGain 0/100000000) (readStep/100))
  let eb := min (readStep/100) (1/100000)
  have hCb : 0 ≤ Cb := by dsimp only [Cb]; positivity
  have hdb : 0<db := by dsimp only [db]; positivity
  have heb : 0<eb := by dsimp only [eb]; positivity
  obtain ⟨b,hb,hbd,hbC⟩ := positive_budget hCb hdb heb
  have hbq : quietNoise*b<readStep/100 := by
    have h := mul_le_mul_of_nonneg_right
      (show quietNoise ≤ Cb by dsimp only [Cb]; linarith) hb.le
    exact h.trans_lt (hbC.trans_le (min_le_left _ _))
  have hbA : auxiliaryNoise ε*b<(1/100000 : ℝ) := by
    have h := mul_le_mul_of_nonneg_right
      (show auxiliaryNoise ε ≤ Cb by dsimp only [Cb]; linarith) hb.le
    exact h.trans_lt (hbC.trans_le (min_le_right _ _))
  have hbs : b ≤ readStep/100 := hbd.trans ((min_le_right _ _).trans (min_le_right _ _))
  let Ck := quietClock+2*auxiliaryFactor ε+1
  let ek := min (readStep/100) (1/100000)
  have hCk : 0 ≤ Ck := by dsimp only [Ck]; positivity
  have hek : 0<ek := by dsimp only [ek]; positivity
  obtain ⟨κ,hκ,hκtol,hκC⟩ := positive_budget hCk htol hek
  have hκq : quietClock*κ<readStep/100 := by
    have h := mul_le_mul_of_nonneg_right
      (show quietClock ≤ Ck by dsimp only [Ck]; linarith) hκ.le
    exact h.trans_lt (hκC.trans_le (min_le_left _ _))
  have hκA : 2*auxiliaryFactor ε*κ<(1/100000 : ℝ) := by
    have h := mul_le_mul_of_nonneg_right
      (show 2*auxiliaryFactor ε ≤ Ck by dsimp only [Ck]; linarith) hκ.le
    exact h.trans_lt (hκC.trans_le (min_le_right _ _))
  obtain ⟨τ,hτ,hτd,hτC⟩ := positive_budget hC (by norm_num : (0 : ℝ)<1/10)
    (show 0<readStep/2 by positivity)
  obtain ⟨c,hc,_,hcExp,_⟩ := exists_fast_rational 1 (by norm_num : (0 : ℝ)<1)
    (show 0<ε*cueGain 0/1000000 by positivity)
  have hc0 : 0<(c : ℝ) := Rat.cast_pos.mpr hc
  simp only [mul_one] at hcExp
  obtain ⟨lam,hlam,_,hlamExp,hlamInv⟩ := exists_fast_rational 1
    (show 0<τ/2 by positivity) hκ
  have hlam0 : 0<(lam : ℝ) := Rat.cast_pos.mpr hlam
  let Aν := max 1 (max (10*(c : ℝ))
    (max (1000*(lam : ℝ)*(c : ℝ)) (2*readWriteCoefficient ε*(c : ℝ)/readStep)))
  obtain ⟨ν,hν,hνA,hνExp,hνInv⟩ := exists_fast_rational Aν
    (show 0<τ/2 by positivity) hκ
  have hν0 : 0<(ν : ℝ) := Rat.cast_pos.mpr hν
  let L := (c : ℝ)/(ν : ℝ)
  have hL : 0<L := div_pos hc0 hν0
  have hνc : 10*(c : ℝ)<(ν : ℝ) :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt hνA
  have hνlam : 1000*(lam : ℝ)*(c : ℝ)<(ν : ℝ) :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans_lt hνA
  have hνcost : 2*readWriteCoefficient ε*(c : ℝ)/readStep<(ν : ℝ) :=
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans_lt hνA
  have hLd : L ≤ 1/10 := by
    apply (div_le_iff₀ hν0).mpr
    linarith
  have hLtrace : (lam : ℝ)*L ≤ 1/1000 := by
    dsimp only [L]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hν0).mpr
    linarith
  have hLcost : readWriteCoefficient ε*L<readStep/2 := by
    dsimp only [L]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hν0).mpr
    have h := (div_lt_iff₀ hs).mp hνcost
    nlinarith
  have hquiet : quietClock*(1/(ν : ℝ)+1/(lam : ℝ))+quietNoise*b ≤ readStep := by
    have h1 := mul_lt_mul_of_pos_left hνInv hq
    have h2 := mul_lt_mul_of_pos_left hlamInv hq
    nlinarith
  have haux : 2*auxiliaryFactor ε*(1/(ν : ℝ)+1/(lam : ℝ))+
      (33/10)*(writeGain : ℝ)+auxiliaryNoise ε*b ≤ 1/1000 := by
    have h1 := mul_lt_mul_of_pos_left hνInv (show 0<2*auxiliaryFactor ε by positivity)
    have h2 := mul_lt_mul_of_pos_left hlamInv (show 0<2*auxiliaryFactor ε by positivity)
    norm_num only [writeGain,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    nlinarith
  refine ⟨{
    ν := ν
    lam := lam
    hν := hν
    hlam := hlam
    τ := τ
    L := L
    b := b
    τ_bounds := ⟨hτ,hτd⟩
    L_bounds := ⟨hL,hLd⟩
    b_pos := hb
    b_small := hbd
    quiet_paid := hquiet
    auxiliary_paid := haux
    cue_write_paid := by nlinarith
    read_write_paid := by nlinarith
    fast_activity := hνExp.le.trans hκtol
    fast_trace := hlamExp.le.trans hκtol
    short_read := hLtrace
    arrival := ?_
  }⟩
  have hid : -(ν : ℝ)*L=-(c : ℝ) := by dsimp only [L]; field_simp
  rw [hid]
  exact hcExp.le

end
end MindFormal.A695LogicPaper.TC7
