import MindFormal.Example.A695GamesRoles.FocalInputs
import MindFormal.Equations.TargetLipschitz

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory CountableContinuationRepair
open scoped BigOperators

/-- Zero, common free offer, yielding exposure, resistant exposure. -/
def partnerOffer (kind : Fin 4) (i : Fin 7) : ℝ :=
  if kind=0 then 0 else if kind=1 then (if i=0 ∨ i=1 then 10 else 0)
  else if kind=2 then (if i=0 then 10 else 0) else (if i=1 then 10 else 0)

def partnerTarget (kind : Fin 4) (i : Fin 7) : ℝ :=
  max (partnerOffer kind i/(3/10+∑ j,partnerOffer kind j)-1/10000000000) 0

theorem partnerOffer_nonneg (kind : Fin 4) (i : Fin 7) : 0 ≤ partnerOffer kind i := by
  unfold partnerOffer
  split_ifs <;> norm_num

theorem partnerTarget_values :
    (∀ i,partnerTarget 0 i=0) ∧
    partnerTarget 1 0=partnerTarget 1 1 ∧
    (49/100 : ℝ) ≤ partnerTarget 1 0 ∧
    (9/10 : ℝ) ≤ partnerTarget 2 0 ∧
    (9/10 : ℝ) ≤ partnerTarget 3 1 ∧
    (∀ i,i ≠ 0 → partnerTarget 2 i=0) ∧
    (∀ i,i ≠ 1 → partnerTarget 3 i=0) := by
  norm_num [partnerTarget,partnerOffer,Fin.sum_univ_succ]
  constructor <;> intro i hi <;> simp [hi]

variable (G : SharpPath 7 2 Unit Unit) {K : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (hd : G.data=nativeData 1 K epsilon he)

include hd in
/-- Every carrier, including the primary carriers, contributes to the
normalizing pool. The moving focus drive and the residual are paid. -/
theorem partner_target_error {t : ℝ} (kind : Fin 4)
    (hx : ∀ i,mindActivity (G.state t) i ∈ Icc (0 : ℝ) 2)
    (hr : ∀ i,mindTrace (G.state t) i () ∈ Icc (0 : ℝ) 2)
    (he6 : epsilon^6 ≤ tiny)
    (hW : ∀ i j,|mindRelation (G.state t) i j| ≤ tiny)
    (hu : ∀ i,|G.input t i-partnerOffer kind i| ≤ 1/1000000000) :
    ∀ i,|G.target i t-partnerTarget kind i| ≤ 1/1000000 := by
  have hJ (i : Fin 7) :
      |assembledInputs G.data (G.input t) (G.pulse t) (G.state t) i-partnerOffer kind i| ≤
        1/1000000000+19*tiny := by
    have hh := frozen_input_error G he hd partnerStart t hx hr
      (by simpa [mindRelation,partnerStart] using hW) (partnerOffer kind) hu i
    simp only [mindRelation,partnerStart,zero_mul,Finset.sum_const_zero,add_zero,
      max_eq_left (partnerOffer_nonneg kind i)] at hh
    exact hh.trans (by linarith)
  intro i
  have hh := normalizedTarget_lipschitz (g:=1/10000000000)
    (by norm_num : (0:ℝ) < 3/10)
    (assembledInputs G.data (G.input t) (G.pulse t) (G.state t)) (partnerOffer kind)
    (fun j ↦ by rw [hd,native_inputs]; exact le_max_right _ _)
    (partnerOffer_nonneg kind) i
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun j _ ↦ hJ j)
  norm_num only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hT : G.target i t=max (assembledInputs G.data (G.input t) (G.pulse t) (G.state t) i/
      (3/10+∑ j,assembledInputs G.data (G.input t) (G.pulse t) (G.state t) j)-1/10000000000) 0 := by
    unfold SharpPath.target normalizedTarget pool
    rw [hd,(native_parameters 1 K epsilon he).2.1,(native_parameters 1 K epsilon he).2.2.1]
  change |G.target i t-partnerTarget kind i| ≤ _
  rw [hT]
  change |max (_/((3:ℝ)/10+_) - 1/10000000000) 0-partnerTarget kind i| ≤ _ at hh
  norm_num [tiny] at hs
  norm_num only [one_div_div] at hh
  linarith

end
end MindFormal.A695GamesRoles.Learner
