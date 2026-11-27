import MindFormal.Example.A640Arithmetic.HistoryStart

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Arithmetic.History
noncomputable section
open Set MeasureTheory TaskPreparations
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def relationBank (s : State) (p : Fin 8×Fin 8) := mindRelation s p.1 p.2
def valueBank (s : State) (p : Fin 8×Fin 2) := mindValue s p.1 p.2 ()

theorem presence (r : Unit → ℝ) : sourceMind.drift.presence r=r () := by
  unfold sourceMind sourceData
  rw [table_presence]
theorem residue (r : Unit → ℝ) : sourceMind.drift.residue r=tiny*r () := by
  unfold sourceMind sourceData
  rw [table_residue]
theorem rate : sourceMind.drift.rate ()=tiny := by
  unfold sourceMind sourceData
  rw [table_rate]
theorem derivative (r : Unit → ℝ) (hr : 0 ≤ r) : sourceMind.drift.presenceDerivative r ()=1 := by
  unfold sourceMind sourceData
  rw [table_derivative _ _ _ _ _ _ _ _ _ _ r hr]
theorem reward (u : Fin 8 → ℝ) (b : Fin 2) :
    sourceMind.drift.reward u b=u (if b=0 then 6 else 7)/tiny := by
  unfold sourceMind sourceData
  rw [table_reward]
  rfl
theorem response (z : Fin 2 → ℝ) (b : Fin 2) : sourceMind.drift.response z b=z b := by
  unfold sourceMind sourceData
  rw [table_response]
theorem eta (b : Fin 2) : |sourceMind.drift.η b| ≤ 2*tiny := by
  fin_cases b <;> norm_num [sourceMind,TaskPreparations.mind,EquationInstance.drift,
    RationalMind.toInstance,sourceData,TaskPreparations.data,tinyQ_cast,tiny]
theorem beta : sourceMind.drift.β=1/2 := by
  norm_num [sourceMind,TaskPreparations.mind,EquationInstance.drift,RationalMind.toInstance,sourceData,TaskPreparations.data]
theorem tau : sourceMind.drift.τ ()=1 := by
  norm_num [sourceMind,TaskPreparations.mind,EquationInstance.drift,RationalMind.toInstance,sourceData,TaskPreparations.data]
theorem nu : sourceMind.drift.activity.ν=1 := by
  norm_num [sourceMind,TaskPreparations.mind,EquationInstance.drift,RationalMind.toInstance,sourceData,TaskPreparations.data]

theorem gain (s : State) (u : Fin 8 → ℝ) :
    |sourceMind.drift.gain (fun a b ↦ |assembledResidual sourceMind.drift u s a b|)| ≤ 2*tiny := by
  have hh := TaskPreparations.gain_bounds (fun a b ↦ |assembledResidual sourceMind.drift u s a b|)
    (fun _ _ ↦ abs_nonneg _)
  dsimp only [sourceMind,TaskPreparations.mind,EquationInstance.drift] at hh ⊢
  rw [abs_of_pos (tiny_pos.trans_le hh.1)]
  exact hh.2.le

/-- A global preliminary envelope for the entire staged history. Its large
teaching input is offset by the actual small gain, before any sharp link
estimate or phase-boundary value is derived. -/
theorem relation_field (s : State) (u q : Fin 8 → ℝ)
    (hx : ∀ i,mindActivity s i∈Icc (0:ℝ) (1001/1000))
    (hr : ∀ i,mindTrace s i ()∈Icc (0:ℝ) 2)
    (hu : ∀ i,u i∈Icc (0:ℝ) (164/tiny)) (hq : ∀ i,q i∈({0,1}:Set ℝ)) (i j : Fin 8) :
    |assembledDrift sourceMind.drift u q s (.inl (i,j))| ≤ 331+20*tiny*‖relationBank s‖ := by
  let d := sourceMind.drift
  have heps := tiny_pos
  have hp : |d.presence (mindTrace s j)| ≤ 2 := by
    rw [presence,abs_of_nonneg (hr j).1]
    exact (hr j).2
  have he : |d.drive (u i) (q i) (mindValue s i)| ≤ 165/tiny := by
    change |TaskPreparations.drive (u i) (q i) (mindValue s i)| ≤ _
    have hb := TaskPreparations.drive_bounds (hu i).1 (hq i) (mindValue s i)
    rw [abs_of_nonneg ((hu i).1.trans hb.1)]
    have hm := mul_le_mul_of_nonneg_left (hu i).2
      (show 0 ≤ 1+2*tiny by norm_num [tiny])
    norm_num [tiny] at hb hm ⊢
    linarith
  have hw : |mindRelation s i j| ≤ ‖relationBank s‖ := by
    simpa only [relationBank,Real.norm_eq_abs] using norm_le_pi_norm (relationBank s) (i,j)
  have hpred : |∑ k,mindRelation s i k*mindActivity s k| ≤ (1001/125)*‖relationBank s‖ := by
    have hh := sum_bound (fun k ↦ mindRelation s i k*mindActivity s k) (A:=‖relationBank s‖*(1001/1000))
      (fun k ↦ by
        rw [abs_mul,abs_of_nonneg (hx k).1]
        exact mul_le_mul (show |mindRelation s i k| ≤ ‖relationBank s‖ by
          simpa only [relationBank,Real.norm_eq_abs] using norm_le_pi_norm (relationBank s) (i,k))
          (hx k).2 (hx k).1 (norm_nonneg _))
    nlinarith
  have h1 : |(1-d.β)*d.presence (mindTrace s j)*
      (d.drive (u i) (q i) (mindValue s i)-∑ k,mindRelation s i k*mindActivity s k)| ≤
      165/tiny+(1001/125)*‖relationBank s‖ := by
    rw [abs_mul,abs_mul,beta]
    norm_num only [show (1-(1/2:ℝ))=1/2 by norm_num,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 1/2))
      ((abs_sub _ _).trans (add_le_add he hpred)) (abs_nonneg _) (by norm_num)
    norm_num at hh
    exact hh
  have h2 : |d.β*mindActivity s i*(d.presence (mindTrace s j)-mindRelation s i j)| ≤
      (1001/2000)*(2+‖relationBank s‖) := by
    rw [abs_mul,abs_mul,beta,abs_of_nonneg (hx i).1]
    norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    convert mul_le_mul (mul_le_mul_of_nonneg_left (hx i).2 (by norm_num : (0:ℝ) ≤ 1/2))
      ((abs_sub _ _).trans (add_le_add hp hw)) (abs_nonneg _) (by norm_num) using 1;norm_num
  have hh := mul_le_mul ((abs_add_le _ _).trans (add_le_add h1 h2)) (gain s u)
    (abs_nonneg _) (by positivity)
  change |(_+_)*_| ≤ _
  rw [abs_mul]
  dsimp only [d] at hh
  norm_num [tiny] at hh ⊢
  nlinarith [norm_nonneg (relationBank s)]

theorem residual_field (s : State) (u : Fin 8 → ℝ)
    (hx : ∀ i,mindActivity s i∈Icc (0:ℝ) (1001/1000))
    (hr : ∀ i,mindTrace s i ()∈Icc (0:ℝ) 2)
    (hu : ∀ b,|sourceMind.drift.reward u b| ≤ 2) (b : Fin 2) :
    |assembledResidual sourceMind.drift u s () b| ≤ 2+17*‖valueBank s‖ := by
  let d := sourceMind.drift
  have hc (j : Fin 8) : |assembledPresenceRate d s j-d.presence (mindTrace s j)/d.τ ()| ≤ 17/8 := by
    have hdiff : |mindActivity s j-mindTrace s j ()| ≤ 2 :=
      abs_le.mpr ⟨by linarith [(hx j).1,(hr j).2],by linarith [(hx j).2,(hr j).1]⟩
    have hp : |d.presence (mindTrace s j)| ≤ 2 := by
      rw [presence,abs_of_nonneg (hr j).1]
      exact (hr j).2
    have hrate : |assembledPresenceRate d s j| ≤ 2*tiny := by
      unfold assembledPresenceRate
      rw [Fintype.sum_unique,derivative _ (fun _ ↦ (hr j).1),rate]
      simpa only [one_mul,mul_one,abs_mul,abs_of_pos tiny_pos,abs_one,mul_comm] using
        mul_le_mul_of_nonneg_left hdiff tiny_pos.le
    have hh := abs_sub (assembledPresenceRate d s j) (d.presence (mindTrace s j)/d.τ ())
    rw [tau,div_one] at hh ⊢
    norm_num [tiny] at hrate
    linarith
  have hs := sum_bound (fun j ↦ (assembledPresenceRate d s j-d.presence (mindTrace s j)/d.τ ())*mindValue s j b ())
    (A:=(17/8)*‖valueBank s‖) (fun j ↦ by
      rw [abs_mul]
      exact mul_le_mul (hc j) (show |mindValue s j b ()| ≤ ‖valueBank s‖ by
        simpa only [valueBank,Real.norm_eq_abs] using norm_le_pi_norm (valueBank s) (j,b))
        (abs_nonneg _) (by norm_num))
  have hh := (abs_add_le _ _).trans (add_le_add (hu b) hs)
  change |d.reward u b+∑ j,(_-_) *_| ≤ _
  nlinarith

theorem value_field (s : State) (u q : Fin 8 → ℝ)
    (hx : ∀ i,mindActivity s i∈Icc (0:ℝ) (1001/1000))
    (hr : ∀ i,mindTrace s i ()∈Icc (0:ℝ) 2)
    (hu : ∀ b,|sourceMind.drift.reward u b| ≤ 2) (i : Fin 8) (b : Fin 2) :
    |assembledDrift sourceMind.drift u q s (.inr (.inr (.inl (i,b,()))))| ≤
      8*tiny+70*tiny*‖valueBank s‖ := by
  have heps := tiny_pos
  change |sourceMind.drift.presence (mindTrace s i)*sourceMind.drift.η b*
    sourceMind.drift.response (assembledResidual sourceMind.drift u s ()) b| ≤ _
  rw [abs_mul,abs_mul,presence,abs_of_nonneg (hr i).1,response]
  have hh := mul_le_mul (mul_le_mul (hr i).2 (eta b) (abs_nonneg _) (by norm_num))
    (residual_field s u hx hr hu b) (abs_nonneg _) (by positivity)
  nlinarith [tiny_pos,norm_nonneg (valueBank s)]

end
end MindFormal.A640Arithmetic.History
