import MindFormal.Example.A695LearningValue.HelpfulInvariant
import MindFormal.Run.A695LearningValue.FlatValueClock

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Helpful
noncomputable section
open Set MeasureTheory RetellingSeparation
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem trace_plateau (eps : ℝ) (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    1 / 10 ≤ r eps i t := by
  by_cases h : t ≤ 1/10
  · linarith [(early_lower eps i ht h).2]
  · exact (safe_global eps (le_of_not_ge h) i).2.1

theorem presence_rate_zero (eps : ℝ) (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    assembledPresenceRate (R eps).data ((R eps).state t) i = 0 := by
  have hd : (R eps).data.presenceDerivative =
      canonicalPresenceGradient (Holding.presence 10 10) := rfl
  have hr : 0 ≤ mindTrace ((R eps).state t) i := fun _ ↦ r_nonnegative eps i t
  have hp : 1 ≤ 10*mindTrace ((R eps).state t) i () := by
    change 1 ≤ 10*r eps i t
    linarith [trace_plateau eps i ht]
  unfold assembledPresenceRate
  rw [Fintype.sum_unique,hd]
  unfold canonicalPresenceGradient
  rw [Holding.presence_fderiv 10 10 _ hr]
  simp [Holding.presenceSlope,stepSlope,clip_of_one_le hp]

theorem initial_v (eps : ℝ) (i b : Fin 2) :
    v eps i b 0 = -2+(if b=0 then HoldingClock.offset i else -HoldingClock.offset i) := by
  rw [v,R_initial]
  rfl

theorem sum_initial_v (eps : ℝ) (b : Fin 2) : v eps 0 b 0+v eps 1 b 0 = -4 := by
  rw [initial_v,initial_v]
  by_cases hb : b=0 <;> norm_num [hb,HoldingClock.offset]

/-- HW18, obtained from full III on the invariant reference. The positive
rate is the printed scheduling rate, and both value elements continue. -/
theorem value_clock (eps : ℝ) (i b : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    v eps i b t = v eps i b 0+translation t := by
  have hv := flat_value_flow (R eps) rfl (P := 10) (eta := 1/7040) (by norm_num)
    (fun j z hz ↦ plateau_global eps j hz)
    (fun j z hz ↦ presence_rate_zero eps j hz)
    (by
      intro z _ c
      rw [R_input]
      change (∑ i : {i : Fin 2 // i ∈ data.primary}, (data.delivery c i.val:ℝ)*(0:ℝ))=0
      simp)
    (by norm_num [R,mind,Holding.withClock,data,RationalMind.toInstance,EquationInstance.drift])
    (by intro c; rfl)
    (by
      intro z c
      fin_cases c <;>
        norm_num [R,mind,Holding.withClock,data,RationalMind.toInstance,
          EquationInstance.drift,Fin.sum_univ_two]) b ht i
  simp only [Fin.sum_univ_two,Nat.cast_ofNat] at hv
  change v eps i b t=v eps i b 0+
    ((v eps 0 b 0+v eps 1 b 0)/2)*(Real.exp (-(2*(10^2*(1/7040)))*t)-1) at hv
  rw [sum_initial_v] at hv
  norm_num only [show (2:ℝ)*(10^2*(1/7040))=5/176 by norm_num] at hv
  dsimp [translation]
  linarith

end
end MindFormal.A695LearningValue.Helpful
