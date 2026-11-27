import MindFormal.Example.A640SharedReports.HeldStage

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def privateWord (right:Fin 3) (active:Bool) (i:Fin 3):ℝ:=
  if active ∧ i=right then 1/10 else 0
def privateTarget (right:Fin 3) (active:Bool) (i:Fin 3):ℝ:=
  if active ∧ i=right then 1/11-1/10000000 else 0

theorem private_normalized (right:Fin 3) (active:Bool) (i:Fin 3):
    normalizedTarget 1 (1/10000000) (privateWord right active) i=privateTarget right active i:=by
  fin_cases right <;> fin_cases i <;> cases active <;>
    norm_num [normalizedTarget,pool,privateWord,privateTarget,Fin.sum_univ_three]

theorem private_target_bounds (right:Fin 3) (active:Bool) (i:Fin 3):
    privateTarget right active i∈Icc (0:ℝ) (1/10):=by
  unfold privateTarget
  split_ifs <;> norm_num

variable {H:ℝ≥0} (R:LearningReference (comparisonData false) H)

/-- The first two microseconds derive the private send margin from the
full moving pool and the acquired bank, before any returned word arrives. -/
theorem private_reference (hstart:R.start.val=0) {a:ℝ} (ha:0≤a)
    (hH:a+1/500000≤H) (right:Fin 3) (active:Bool)
    (hxstart:∀ i,refX R a i≤(1:ℝ)/10^12)
    (hu:∀ s∈Ioo a (a+1/500000),R.input s=privateWord right active)
    (hW:∀ s∈Ioo a (a+1/500000),∀ i j,|refW R s i j|≤3/100000):
    (∀ t∈Icc (0:ℝ) (1/500000),∀ i,(i≠right ∨ active=false) →
      refX R (a+t) i≤361/1000000) ∧
    (active=true → 7/100<refX R (a+1/500000) right):=by
  have hT:∀ s∈Ioo a (a+1/500000),∀ i,
      |R.target i s-privateTarget right active i|≤36/100000:=by
    intro s hs i
    have hh:=held_target_error R hstart ⟨by linarith [hs.1],hs.2.le.trans hH⟩
      (by norm_num : (0:ℝ)≤3/100000) (privateWord right active) (hu s hs) (hW s hs) i
    simpa only [Bool.false_eq_true,ite_false,private_normalized,div_one] using
      hh.trans_eq (by norm_num)
  have hcap:=ref_activity_cap R ha (by norm_num) hH
    (fun i ↦ privateTarget right active i+36/100000+(1:ℝ)/10^12)
    (fun i ↦ by linarith [(private_target_bounds right active i).1,hxstart i])
    (fun s hs i ↦ by linarith [(abs_le.mp (hT s hs i)).2])
  constructor
  · intro t ht i hi
    have hy:privateTarget right active i=0:=by
      rcases hi with hi | hi <;> simp [privateTarget,hi]
    have hh:=hcap t ht i
    rw [hy] at hh
    linarith
  · intro hactive
    have hlo:9/100≤privateTarget right active right:=by
      norm_num [privateTarget,hactive]
    have hhi:privateTarget right active right≤1/10:=
      (private_target_bounds right active right).2
    have hh:=(held_activity_bounds R ha (by norm_num) hH _ hT
      (1/500000) ⟨by norm_num,le_rfl⟩ right).1
    have hex:Real.exp (-(1000000:ℝ)*(1/500000))≤4/25:=by
      have he:Real.exp (-(1000000:ℝ)*(1/500000))=Real.exp (-1:ℝ)^2:=by
        rw [←Real.exp_nat_mul];norm_num
      rw [he]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le A617Judgment.exp_neg_one_upper 2).trans (by norm_num)
    have hprod:=mul_le_mul (show privateTarget right active right-36/100000≤1/10 by linarith)
      hex (Real.exp_pos _).le (by norm_num : (0:ℝ)≤1/10)
    have hpos:=mul_nonneg (ref_activity_nonnegative R a right)
      (Real.exp_pos (-(1000000:ℝ)*(1/500000))).le
    dsimp only [referenceActivity] at hh
    nlinarith

end
end MindFormal.A640SharedReports.Source
