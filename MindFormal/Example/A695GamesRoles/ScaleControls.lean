import MindFormal.Example.A695GamesRoles.LearnerValue
import MindFormal.Example.A695GamesRoles.FocalInputs
import MindFormal.Tools.A695GamesRoles.ScaleSelection
import MindFormal.Tools.A695GamesRoles.RetainedConstant
import MindFormal.Tools.A695GamesRoles.PrefixPrice

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory CountableContinuationRepair RetainedCalendar RetainedEligibility

variable (G : SharpPath 7 2 Unit Unit) {a : Fin 2} {K : ℕ} {arm : Bool} {epsilon : ℝ}
    (he : epsilon ∈ Ioc (0 : ℝ) 1)
    (hn11 : epsilon^11 ≤ tiny)
    (hn : ∀ t ∈ Icc 0 (horizon epsilon),∀ c,|G.driver t.toNNReal c| ≤ epsilon^11)
    (hd : G.data=nativeData a K epsilon he.1) (hs : G.state 0=start arm a)
    (hu : ∀ t ∈ Icc 0 (horizon epsilon),∀ i,G.input t i ≤ 128)

include hn11 hn hd hs hu in
theorem uniform_relation (hw : relationPrice epsilon ≤ tiny) :
    ∀ t ∈ Icc 0 (horizon epsilon),∀ i j,
      |mindRelation (G.state t) i j-mindRelation (start arm a) i j| ≤ tiny := by
  have he0 : 0 ≤ epsilon := he.1.le
  have hnoise : epsilon^11 ∈ Icc (0:ℝ) (1/10) :=
    ⟨(pow_pos he.1 11).le,hn11.trans (by norm_num [tiny])⟩
  have hh := relation_displacement G he hd hs hnoise hn (horizon_positive he.1).le hu
  intro t ht i j
  have heq := (price_identities he.1.ne').1
  have hex : Real.exp (50*epsilon^6*t) ≤ Real.exp (50*epsilon^6*horizon epsilon) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have hp : 0 ≤ horizon epsilon*(4000*epsilon^6)+epsilon^11 := by
    have hH := horizon_positive he.1
    positivity
  have hb := (hh t ht i j).trans (mul_le_mul_of_nonneg_left hex hp)
  rw [hs] at hb
  exact hb.trans (heq ▸ hw)

include hn11 hn in
theorem uniform_focal_value
    (hd : G.data=nativeData 0 K epsilon he.1) (hs : G.state 0=start arm 0)
    (hk : ∀ t ∈ Icc 0 (horizon epsilon),∀ b,reward K (G.input t) b ∈ Icc (0:ℝ) 28)
    (hv : focalPrice epsilon ≤ tiny) :
    ∀ t ∈ Icc 0 (horizon epsilon),∀ i b,|mindValue (G.state t) i b ()| ≤ tiny := by
  have he0 : 0 ≤ epsilon := he.1.le
  have hnoise : epsilon^11 ∈ Icc (0:ℝ) (1/10) :=
    ⟨(pow_pos he.1 11).le,hn11.trans (by norm_num [tiny])⟩
  have hh := focal_value_bound G he hnoise hn (horizon_positive he.1).le hk hd hs
  intro t ht i b
  have heq := (price_identities he.1.ne').2.1
  have hex : Real.exp (10000*epsilon^6*t) ≤ Real.exp (10000*epsilon^6*horizon epsilon) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have hp : 0 ≤ horizon epsilon*(3000000*epsilon^6)+epsilon^11 := by
    have hH := horizon_positive he.1
    positivity
  exact ((hh t ht i b).trans (mul_le_mul_of_nonneg_left hex hp)).trans (heq ▸ hv)

include hn11 hn in
theorem uniform_partner_filter
    (hd : G.data=nativeData 1 K epsilon he.1) (hs : G.state 0=start arm 1)
    (hk : ∀ t ∈ Icc 0 (horizon epsilon),∀ b,reward K (G.input t) b ∈ Icc (0:ℝ) 28)
    (hi : ∀ b s t,IntervalIntegrable (fun r ↦ reward K (G.input r) b) volume s t) :
    ∀ t ∈ Icc 0 (horizon epsilon),∀ i b,
      |mindValue (G.state t) i b ()-filtered epsilon (fun s b ↦ reward K (G.input s) b) t i b| ≤
        partnerPrice epsilon-6000*epsilon := by
  have he0 : 0 ≤ epsilon := he.1.le
  have hnoise : epsilon^11 ∈ Icc (0:ℝ) (1/10) :=
    ⟨(pow_pos he.1 11).le,hn11.trans (by norm_num [tiny])⟩
  have hh := partner_value_comparison G he hnoise hn (horizon_positive he.1).le hk hd hs hi
  intro t ht i b
  have heq := (price_identities he.1.ne').2.2
  have hex : Real.exp (10000*epsilon*t) ≤ Real.exp (10000*epsilon*horizon epsilon) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have hp : 0 ≤ horizon epsilon*(1000000*epsilon*(2*epsilon^3*horizon epsilon+epsilon^3))+epsilon^11 := by
    have hH := horizon_positive he.1
    positivity
  have hb := (hh t ht i b).trans (mul_le_mul_of_nonneg_left hex hp)
  rw [heq]
  linarith

end
end MindFormal.A695GamesRoles.Learner
