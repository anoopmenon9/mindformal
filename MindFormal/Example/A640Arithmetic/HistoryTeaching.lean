import MindFormal.Example.A640Arithmetic.HistoryCorridor

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Arithmetic.History
noncomputable section
open Set MeasureTheory TaskPreparations
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

namespace Corridor
variable {G : PhysicalGlobalData 8 2 Unit Unit} {taught : Bool} (C : Corridor G taught)
include C

theorem relation_coordinate {t : ℝ} (ht : t∈Icc (0:ℝ) 111) (i j : Fin 8) :
    |mindRelation (G.state t) i j| ≤ 120000 := by
  exact (show |mindRelation (G.state t) i j| ≤ ‖relationBank (G.state t)‖ by
    simpa only [relationBank,Real.norm_eq_abs] using norm_le_pi_norm (relationBank (G.state t)) (i,j)).trans
      (C.relation t ht).le

theorem prediction {t : ℝ} (ht : t∈Icc (0:ℝ) 111) (i : Fin 8) :
    |∑ k,mindRelation (G.state t) i k*mindActivity (G.state t) k| ≤ 1000000 := by
  have hh := sum_bound (fun k ↦ mindRelation (G.state t) i k*mindActivity (G.state t) k)
    (A:=120000*(1001/1000)) (fun k ↦ by
      rw [abs_mul,abs_of_nonneg (C.activity t ht k).1]
      exact mul_le_mul (C.relation_coordinate ht i k) (C.activity t ht k).2
        (C.activity t ht k).1 (by norm_num))
  norm_num at hh
  linarith

theorem reward_error {t : ℝ} (ht : t∈Icc (0:ℝ) 111) (b : Fin 2) :
    |sourceMind.drift.reward (G.input t) b-(if b=0 then 1 else 1/2)| ≤ 2*tiny := by
  obtain ⟨mark,hm⟩ := C.input t ht
  have hb := bonus_bounds 6 checkingCode checking_code mark (if b=0 then 6 else 7)
  rw [reward,hm]
  change |(baseline taught t (if b=0 then 6 else 7)+bonus 6 checkingCode mark
    (if b=0 then 6 else 7))/tiny-_| ≤ _
  rw [baseline_primary]
  fin_cases b <;> norm_num [tiny] at hb ⊢ <;> exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem forecast_error {t : ℝ} (ht : t∈Icc (0:ℝ) 111) (b : Fin 2) :
    |assembledResidual sourceMind.drift (G.input t) (G.state t) () b-
      sourceMind.drift.reward (G.input t) b| ≤ 170000*tiny := by
  let d := sourceMind.drift
  have hc (j : Fin 8) : |assembledPresenceRate d (G.state t) j-
      d.presence (mindTrace (G.state t) j)/d.τ ()| ≤ 17/8 := by
    have hr := C.trace t ht j
    have hx := C.activity t ht j
    have hdiff : |mindActivity (G.state t) j-mindTrace (G.state t) j ()| ≤ 2 :=
      abs_le.mpr ⟨by linarith [hx.1,hr.2],by linarith [hx.2,hr.1]⟩
    have hrate : |assembledPresenceRate d (G.state t) j| ≤ 2*tiny := by
      unfold assembledPresenceRate
      rw [Fintype.sum_unique,History.derivative _ (fun _ ↦ hr.1),History.rate]
      simpa only [one_mul,mul_one,abs_mul,abs_of_pos tiny_pos,abs_one,mul_comm] using
        mul_le_mul_of_nonneg_left hdiff tiny_pos.le
    have hp : |d.presence (mindTrace (G.state t) j)| ≤ 2 := by
      rw [History.presence,abs_of_nonneg hr.1]
      exact hr.2
    have hh := abs_sub (assembledPresenceRate d (G.state t) j)
      (d.presence (mindTrace (G.state t) j)/d.τ ())
    rw [History.tau,div_one] at hh ⊢
    norm_num [tiny] at hrate
    linarith
  have hs := sum_bound (fun j ↦ (assembledPresenceRate d (G.state t) j-
    d.presence (mindTrace (G.state t) j)/d.τ ())*mindValue (G.state t) j b ())
    (A:=(17/8)*(10000*tiny)) (fun j ↦ by
      rw [abs_mul]
      exact mul_le_mul (hc j) (C.value_coordinate ht j b).le (abs_nonneg _) (by norm_num))
  change |(_+_)-_| ≤ _
  rw [add_sub_cancel_left]
  dsimp only [d] at hs
  nlinarith

theorem residual_error {t : ℝ} (ht : t∈Icc (0:ℝ) 111) (b : Fin 2) :
    |assembledResidual sourceMind.drift (G.input t) (G.state t) () b-
      (if b=0 then 1 else 1/2)| ≤ 200000*tiny := by
  have hh := (abs_sub_le (assembledResidual sourceMind.drift (G.input t) (G.state t) () b)
    (sourceMind.drift.reward (G.input t) b) (if b=0 then 1 else 1/2)).trans
      (add_le_add (C.forecast_error ht b) (C.reward_error ht b))
  nlinarith [tiny_pos]

/-- The gain is not frozen. Its complete two-kind residual differs from
the teaching value 1.6 epsilon by a proved quadratic remainder. -/
theorem teaching_gain {t : ℝ} (ht : t∈Icc (0:ℝ) 111) :
    |sourceMind.drift.gain (fun a b ↦ |assembledResidual sourceMind.drift (G.input t) (G.state t) a b|)-
      (8/5)*tiny| ≤ 400000*tiny^2 := by
  let r := assembledResidual sourceMind.drift (G.input t) (G.state t) ()
  have h0 : abs (abs (r 0)-1) ≤ 200000*tiny := by
    simpa only [r,show (if (0:Fin 2)=0 then (1:ℝ) else 1/2)=1 from rfl,abs_one] using
      (abs_abs_sub_abs_le_abs_sub (r 0) 1).trans (C.residual_error ht 0)
  have h1 : abs (abs (r 1)-1/2) ≤ 200000*tiny := by
    simpa only [r,show (if (1:Fin 2)=0 then (1:ℝ) else 1/2)=1/2 by norm_num,
      abs_of_pos (by norm_num : (0:ℝ)<1/2)] using
      (abs_abs_sub_abs_le_abs_sub (r 1) (1/2)).trans (C.residual_error ht 1)
  have hs : abs (abs (r 0)+abs (r 1)-3/2) ≤ 400000*tiny := by
    have hh := abs_add_le (|r 0|-1) (|r 1|-1/2)
    rw [show |r 0|-1+(|r 1|-1/2)=|r 0|+|r 1|-3/2 by ring] at hh
    linarith
  have hl := Saturation.ratio_lipschitz.dist_le_mul (|r 0|+|r 1|)
    (by change 0 ≤ |r 0|+|r 1|;positivity) (3/2) (by norm_num)
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hl
  have hb := mul_le_mul_of_nonneg_left (hl.trans hs) tiny_pos.le
  change |tiny*(1+Saturation.ratio (|r 0|+|r 1|))-(8/5)*tiny| ≤ _
  rw [show tiny*(1+Saturation.ratio (|r 0|+|r 1|))-(8/5)*tiny=
    tiny*(Saturation.ratio (|r 0|+|r 1|)-Saturation.ratio (3/2)) by
      norm_num [Saturation.ratio];ring,abs_mul,abs_of_pos tiny_pos]
  nlinarith

end Corridor
end
end MindFormal.A640Arithmetic.History
