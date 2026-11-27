import MindFormal.Example.A641Practice.PreparationFields
import MindFormal.Run.A641Practice.CoordinateBound
import MindFormal.Tools.RationalExpr

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Preparation
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def relationBank (s : State) : Fin 6 × Fin 6 → ℝ := fun ij ↦ mindRelation s ij.1 ij.2
def valueBank (s : State) : Fin 6 × Fin 2 → ℝ := fun ib ↦ mindValue s ib.1 ib.2 ()

theorem beta_eq (ε noise : ℝ) : (mind ε noise).drift.β=1/2 := by
  norm_num [mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
    A595Carried.Source.withGain,scaledPresence,pageDrive,EquationInstance.drift,RationalMind.toInstance,data]

theorem tau_eq (ε noise : ℝ) : (mind ε noise).drift.τ ()=1 := by
  norm_num [mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
    A595Carried.Source.withGain,scaledPresence,pageDrive,EquationInstance.drift,RationalMind.toInstance,data]

theorem eta_bound (ε noise : ℝ) (b : Fin 2) : |(mind ε noise).drift.η b| ≤ 2 := by
  fin_cases b <;> norm_num [mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
    A595Carried.Source.withGain,scaledPresence,pageDrive,EquationInstance.drift,RationalMind.toInstance,data]

theorem prediction_bound (s : State)
    (hx : ∀ i,mindActivity s i∈Icc (0:ℝ) (1001/1000)) (i : Fin 6) :
    |∑ j,mindRelation s i j*mindActivity s j| ≤ (3003/500)*‖relationBank s‖ := by
  have hb := TaskPreparations.sum_bound (fun j ↦ mindRelation s i j*mindActivity s j)
    (fun j ↦ by
      rw [abs_mul,abs_of_nonneg (hx j).1]
      exact mul_le_mul (show |mindRelation s i j| ≤ ‖relationBank s‖ by
        simpa only [relationBank,Real.norm_eq_abs] using norm_le_pi_norm (relationBank s) (i,j))
        (hx j).2 (hx j).1 (norm_nonneg _))
  norm_num at hb
  nlinarith

/-- Every self and cross relation, with the complete prediction and live gain. -/
theorem relation_field_bound {ε : ℝ} (hε : 0 ≤ ε) (he : ε ≤ 1/1000000)
    (noise : ℝ) (s : State) (u q : Fin 6 → ℝ)
    (hx : ∀ i,mindActivity s i∈Icc (0:ℝ) (1001/1000))
    (hr : ∀ i,mindTrace s i ()∈Icc (0:ℝ) (1001/1000))
    (hu : ∀ i,u i∈Icc (0:ℝ) 10) (hq : ∀ i,q i∈({0,1}:Set ℝ)) (i j : Fin 6) :
    |assembledDrift (mind ε noise).drift u q s (.inl (i,j))| ≤
      12*ε+(501/500)*‖relationBank s‖ := by
  let d := (mind ε noise).drift
  have hp : |d.presence (mindTrace s j)| ≤ ε := by
    have h := presence_bounds hε noise (mindTrace s j) (fun l ↦ by cases l;exact (hr j).1)
    exact (abs_of_nonneg h.1).trans_le h.2
  have hdrive : |d.drive (u i) (q i) (mindValue s i)| ≤ 10+3*ε := by
    change |PageFamily.drive ε (u i) (q i) (mindValue s i)| ≤ _
    have hb := PageFamily.drive_bounds hε (hu i).1 (hq i) (mindValue s i)
    rw [abs_of_nonneg ((hu i).1.trans hb.1)]
    exact hb.2.trans (by linarith [(hu i).2])
  have hw : |mindRelation s i j| ≤ ‖relationBank s‖ := by
    simpa only [relationBank,Real.norm_eq_abs] using norm_le_pi_norm (relationBank s) (i,j)
  have hpred := prediction_bound s hx i
  have hb : d.β=1/2 := beta_eq ε noise
  have h1 : |(1-d.β)*d.presence (mindTrace s j)*
      (d.drive (u i) (q i) (mindValue s i)-∑ k,mindRelation s i k*mindActivity s k)| ≤
      (1/2)*ε*(10+3*ε+(3003/500)*‖relationBank s‖) := by
    rw [abs_mul,abs_mul,hb]
    norm_num only [show (1-(1/2:ℝ))=1/2 by norm_num,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num))
      ((abs_sub _ _).trans (add_le_add hdrive hpred)) (abs_nonneg _) (by positivity)
  have h2 : |d.β*mindActivity s i*(d.presence (mindTrace s j)-mindRelation s i j)| ≤
      (1/2)*(1001/1000)*(ε+‖relationBank s‖) := by
    rw [abs_mul,abs_mul,hb,abs_of_nonneg (hx i).1]
    norm_num only [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    have ha := mul_le_mul_of_nonneg_left (hx i).2 (by norm_num : (0:ℝ) ≤ 1/2)
    norm_num at ha
    exact mul_le_mul ha
      ((abs_sub _ _).trans (add_le_add hp hw)) (abs_nonneg _) (by norm_num)
  have hg := gain_bounds ε noise s u
  have hgain : |d.gain (fun a b ↦ |assembledResidual d u s a b|)| ≤ 2 :=
    (abs_of_nonneg (by linarith [hg.1])).trans_le hg.2.le
  have hsum := (abs_add_le _ _).trans (add_le_add h1 h2)
  have hall := mul_le_mul hsum hgain (abs_nonneg _) (by positivity)
  change |(_+_)*_| ≤ _
  rw [abs_mul]
  have hn := norm_nonneg (relationBank s)
  have hsq := mul_nonneg hε (sub_nonneg.mpr he)
  have hsmall := mul_nonneg (sub_nonneg.mpr he) hn
  nlinarith

/-- Full III, including both signed values at every content. -/
theorem residual_bound {ε : ℝ} (hε : 0 ≤ ε) (noise : ℝ) (s : State) (u : Fin 6 → ℝ)
    (hx : ∀ i,mindActivity s i∈Icc (0:ℝ) (1001/1000))
    (hr : ∀ i,mindTrace s i ()∈Icc (0:ℝ) (1001/1000))
    (hu : ∀ b,|u (if b=(0:Fin 2) then 4 else 5)| ≤ 1/5) (b : Fin 2) :
    |assembledResidual (mind ε noise).drift u s () b| ≤
      1/5+(3303/50)*ε*‖valueBank s‖ := by
  let d := (mind ε noise).drift
  have hh (j : Fin 6) : |assembledPresenceRate d s j-d.presence (mindTrace s j)/d.τ ()| ≤ (1101/100)*ε := by
    have hp := presence_bounds hε noise (mindTrace s j) (fun l ↦ by cases l;exact (hr j).1)
    rw [tau_eq,div_one]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg hp.1]
      dsimp only [d]
      linarith [presence_rate_bound hε noise s hx hr j,hp.2])
  have hs := TaskPreparations.sum_bound
    (fun j ↦ (assembledPresenceRate d s j-d.presence (mindTrace s j)/d.τ ())*mindValue s j b ())
    (fun j ↦ by
      rw [abs_mul]
      exact mul_le_mul (hh j) (show |mindValue s j b ()| ≤ ‖valueBank s‖ by
        simpa only [valueBank,Real.norm_eq_abs] using norm_le_pi_norm (valueBank s) (j,b))
        (abs_nonneg _) (by positivity))
  have hrew : |d.reward u b| ≤ 1/5 := by rw [reward_eq]; exact hu b
  have he := (abs_add_le _ _).trans (add_le_add hrew hs)
  change |d.reward u b+∑ j,_| ≤ _
  norm_num at he
  nlinarith

theorem value_field_bound {ε : ℝ} (hε : 0 ≤ ε) (noise : ℝ) (s : State) (u q : Fin 6 → ℝ)
    (hx : ∀ i,mindActivity s i∈Icc (0:ℝ) (1001/1000))
    (hr : ∀ i,mindTrace s i ()∈Icc (0:ℝ) (1001/1000))
    (hu : ∀ b,|u (if b=(0:Fin 2) then 4 else 5)| ≤ 1/5) (i : Fin 6) (b : Fin 2) :
    |assembledDrift (mind ε noise).drift u q s (.inr (.inr (.inl (i,b,()))))| ≤
      (2/5)*ε+(3303/25)*ε^2*‖valueBank s‖ := by
  have hp := presence_bounds hε noise (mindTrace s i) (fun l ↦ by cases l;exact (hr i).1)
  have hδ := residual_bound hε noise s u hx hr hu b
  change |(mind ε noise).drift.presence _*(mind ε noise).drift.η _*(mind ε noise).drift.response _ _| ≤ _
  rw [response_eq,abs_mul,abs_mul,abs_of_nonneg hp.1]
  have hm := mul_le_mul hp.2 (eta_bound ε noise b) (abs_nonneg _) hε
  have ha := mul_le_mul hm hδ (abs_nonneg _) (by positivity : (0:ℝ) ≤ ε*2)
  nlinarith

end
end MindFormal.A641Practice.Preparation
