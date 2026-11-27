import MindFormal.Example.A695LearningValue.HarmfulBounds
import MindFormal.Run.A695LearningValue.FlatValueClock

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Harmful
noncomputable section
open Set MeasureTheory RetellingSeparation
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem presence_rate_zero (eps : ℝ) (ρ : SmallPause) (i : Fin 3) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 3 * (ρ : ℝ)) :
    assembledPresenceRate (R eps ρ).data ((R eps ρ).state t) i = 0 := by
  have hd : (R eps ρ).data.presenceDerivative =
      canonicalPresenceGradient (Holding.presence 1 100) := rfl
  have hr : 0 ≤ mindTrace ((R eps ρ).state t) i := fun _ ↦ r_nonnegative eps ρ i t
  have hp : 1 ≤ 100*mindTrace ((R eps ρ).state t) i () := by
    change 1 ≤ 100*r eps ρ i t
    linarith [(early_lower eps ρ i ht ht1).2]
  unfold assembledPresenceRate
  rw [Fintype.sum_unique,hd]
  unfold canonicalPresenceGradient
  rw [Holding.presence_fderiv 1 100 _ hr]
  simp [Holding.presenceSlope,stepSlope,clip_of_one_le hp]

theorem initial_v (eps : ℝ) (ρ : SmallPause) (i : Fin 3) (b : Fin 2) :
    v eps ρ i b 0 = -3+(if b=0 then HoldingClock.offset i else -HoldingClock.offset i) := by
  rw [v,R_initial]
  rfl

theorem sum_initial_v (eps : ℝ) (ρ : SmallPause) (b : Fin 2) :
    ∑ i,v eps ρ i b 0 = -9 := by
  rw [sum_three,initial_v,initial_v,initial_v]
  by_cases hb : b=0 <;> norm_num [hb,HoldingClock.offset]

theorem value_clock (eps : ℝ) (ρ : SmallPause) (i : Fin 3) (b : Fin 2) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 3 * (ρ : ℝ)) :
    v eps ρ i b t = v eps ρ i b 0+translation ρ t := by
  have hv := flat_value_flow_prefix (R eps ρ) rfl (P := 1) (eta := eta ρ)
    (eta_positive ρ).le ht
    (fun j z hz ↦ early_plateau eps ρ j hz.1 (hz.2.trans ht1))
    (fun j z hz ↦ presence_rate_zero eps ρ j hz.1 (hz.2.trans ht1))
    (by
      intro z _ c
      rw [R_input]
      change (∑ i : {i : Fin 3 // i ∈ data.primary},
        (data.delivery c i.val:ℝ)*input i.val)=0
      apply Finset.sum_eq_zero
      intro i _
      have hi : i.val=0 := Finset.mem_singleton.mp i.property
      simp [hi,input])
    (by norm_num [R,mind,Holding.withClock,data,RationalMind.toInstance,EquationInstance.drift])
    (by intro c; rfl)
    (by
      intro z c
      fin_cases c <;>
        norm_num [R,mind,Holding.withClock,data,RationalMind.toInstance,
          EquationInstance.drift,Fin.sum_univ_two]) b i
  simp only [Nat.cast_ofNat] at hv
  change v eps ρ i b t=v eps ρ i b 0+
    ((∑ j,v eps ρ j b 0)/3)*(Real.exp (-(3*(1^2*eta ρ))*t)-1) at hv
  rw [sum_initial_v] at hv
  norm_num only [one_pow,one_mul] at hv
  rw [show -(3*eta ρ)*t = -3*eta ρ*t by ring] at hv
  dsimp [translation]
  linarith

theorem translation_strictMono (ρ : SmallPause) : StrictMono (translation ρ) := by
  intro s t hst
  have hh : Real.exp (-3*eta ρ*t)<Real.exp (-3*eta ρ*s) :=
    Real.exp_lt_exp.mpr (by nlinarith [eta_positive ρ])
  dsimp [translation]
  linarith

theorem clock_bounds (ρ : SmallPause) (l : Fin 4) :
    0 ≤ clock ρ l ∧ clock ρ l ≤ 1/16 := by
  have hl : (l.val:ℝ) ≤ 3 := by exact_mod_cast (show l.val≤3 by omega)
  have hρ := ρ.property.1
  have he := eta_positive ρ
  have ht : 0 ≤ (l.val:ℝ)*(ρ:ℝ) := mul_nonneg (Nat.cast_nonneg _) hρ.le
  have ht1 : (l.val:ℝ)*(ρ:ℝ) ≤ 3 * (ρ : ℝ) := mul_le_mul_of_nonneg_right hl hρ.le
  have hex := Real.exp_le_one_iff.mpr
    (show -3*eta ρ*((l.val:ℝ)*(ρ:ℝ)) ≤ 0 by nlinarith)
  have hlin := Real.add_one_le_exp (-3*eta ρ*((l.val:ℝ)*(ρ:ℝ)))
  have hp : eta ρ*(1+3 * (ρ : ℝ))=1/144 := by
    unfold eta
    have hn : (1+3 * (ρ : ℝ)) ≠ 0 := by linarith
    field_simp
  dsimp [clock,translation]
  constructor
  · linarith
  · have hh := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ 9*eta ρ by positivity)
    nlinarith

theorem clock_strictMono (ρ : SmallPause) : StrictMono (clock ρ) := by
  intro l k hlk
  apply translation_strictMono ρ
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hlk) ρ.property.1

theorem score_at_release (eps : ℝ) (ρ : SmallPause) (l : Fin 4) (i : Fin 3) :
    (R eps ρ).reads.scores true ((R eps ρ).realPath ((l.val:ℝ)*(ρ:ℝ))) i =
      HoldingClock.score choose (l,i) := by
  have ht : 0 ≤ (l.val:ℝ)*(ρ:ℝ) := mul_nonneg (Nat.cast_nonneg _) ρ.property.1.le
  have ht1 : (l.val:ℝ)*(ρ:ℝ) ≤ 3 * (ρ : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show l.val≤3 by omega)) ρ.property.1.le
  have hp : (fun b ↦ v eps ρ i b ((l.val:ℝ)*(ρ:ℝ))) =
      HoldingClock.point (clock ρ) (l,i) := by
    ext b
    rw [value_clock eps ρ i b ht ht1,initial_v]
    norm_num [HoldingClock.point,clock]
  change HoldingClock.read (clock ρ) choose (fun b ↦ v eps ρ i b ((l.val:ℝ)*(ρ:ℝ))) = _
  rw [hp,HoldingClock.read_data _ (clock_bounds ρ) (clock_strictMono ρ)]

theorem guard_formula (eps : ℝ) (ρ : SmallPause) (t : ℝ) (i : Fin 3) :
    (R eps ρ).reads.guards true ((R eps ρ).realPath t) i =
      min (x eps ρ i t-1/40) ((R eps ρ).reads.scores true ((R eps ρ).realPath t) i+7) := by
  change min (x eps ρ i t-((1/40:ℚ):ℝ))
    ((R eps ρ).reads.scores true ((R eps ρ).realPath t) i-(-7)) = _
  norm_num

end
end MindFormal.A695LearningValue.Harmful
