/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import Mathlib.Tactic

/-! Bounds on both signed II terms, before native integration. -/

namespace MindFormal.CompanionAttention

def signedWrite (β p x W E m : ℝ) : ℝ :=
  ((1 - β) * p * E + β * x * (p - W)) * m

def bindingMargin (β a pLo pHi wHi error : ℝ) : ℝ :=
  β * a * (pLo - wHi) - (1 - β) * pHi * error

def omissionMargin (β pLo pHi prediction inactive : ℝ) : ℝ :=
  (1 - β) * pLo * prediction - β * inactive * pHi

theorem signed_binding_bound {β p x W E m a pLo pHi wHi error mLo : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hpLo : pLo ≤ p) (hpHi : p ≤ pHi) (hx : a ≤ x) (hW : W ≤ wHi)
    (hsep : wHi < pLo) (herr : 0 ≤ error) (hE : -error ≤ E)
    (hmLo : 0 ≤ mLo) (hm : mLo ≤ m)
    (hd : 0 < bindingMargin β a pLo pHi wHi error) :
    mLo * bindingMargin β a pLo pHi wHi error ≤ signedWrite β p x W E m := by
  have hpred : -(1 - β) * pHi * error ≤ (1 - β) * p * E := by
    have h₁ := mul_le_mul_of_nonneg_left hE (mul_nonneg (sub_nonneg.mpr hβ1) hp)
    have hsign : 0 ≤ (1 - β) * error := mul_nonneg (sub_nonneg.mpr hβ1) herr
    have h₂' := mul_le_mul_of_nonneg_left hpHi hsign
    nlinarith [h₁, h₂']
  have hbind : β * a * (pLo - wHi) ≤ β * x * (p - W) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hx hβ
    · linarith
    · exact (sub_pos.mpr hsep).le
    · exact mul_nonneg hβ (ha.trans hx)
  have hG : bindingMargin β a pLo pHi wHi error ≤
      (1 - β) * p * E + β * x * (p - W) := by
    dsimp [bindingMargin]
    linarith
  unfold signedWrite
  calc
    _ ≤ m * ((1 - β) * p * E + β * x * (p - W)) :=
      mul_le_mul hm hG hd.le (hmLo.trans hm)
    _ = _ := mul_comm _ _

theorem signed_omission_bound {β p x W S m pLo pHi prediction inactive mLo : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hp0 : 0 ≤ p) (hpLo : pLo ≤ p)
    (hpHi : p ≤ pHi) (hS : prediction ≤ S) (hpred : 0 ≤ prediction)
    (hx0 : 0 ≤ x) (hx : x ≤ inactive) (hW : 0 ≤ W)
    (hmLo : 0 ≤ mLo) (hm : mLo ≤ m)
    (hd : 0 < omissionMargin β pLo pHi prediction inactive) :
    signedWrite β p x W (-S) m ≤ -mLo * omissionMargin β pLo pHi prediction inactive := by
  have hpLo0 : 0 ≤ pLo := by
    by_contra! hn
    have hfirst := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hβ1) hn.le) hpred
    have hlast := mul_nonneg (mul_nonneg hβ (hx0.trans hx)) (hp0.trans hpHi)
    dsimp [omissionMargin] at hd
    linarith
  have hfirst : (1 - β) * pLo * prediction ≤ (1 - β) * p * S := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hpLo (sub_nonneg.mpr hβ1)
    · exact hS
    · exact hpred
    · exact mul_nonneg (sub_nonneg.mpr hβ1) hp0
  have hlast : β * x * (p - W) ≤ β * inactive * pHi := by
    calc
      _ ≤ β * x * p := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hβ hx0)
      _ ≤ β * inactive * pHi :=
        mul_le_mul (mul_le_mul_of_nonneg_left hx hβ) hpHi hp0
          (mul_nonneg hβ (hx0.trans hx))
  have hG : (1 - β) * p * (-S) + β * x * (p - W) ≤
      -omissionMargin β pLo pHi prediction inactive := by
    dsimp [omissionMargin]
    nlinarith [hfirst, hlast]
  unfold signedWrite
  calc
    _ ≤ (-omissionMargin β pLo pHi prediction inactive) * m :=
      mul_le_mul_of_nonneg_right hG (hmLo.trans hm)
    _ ≤ (-omissionMargin β pLo pHi prediction inactive) * mLo :=
      mul_le_mul_of_nonpos_left hm (neg_nonpos.mpr hd.le)
    _ = _ := by ring

end MindFormal.CompanionAttention
