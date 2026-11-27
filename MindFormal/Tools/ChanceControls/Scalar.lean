import MindFormal.Tools.ChanceControls.Arithmetic
set_option linter.style.header false

/-! A common additive monetary comparison, C(m,p)=m/100. This is a
separately prepared route, not expected money or acquisition from labels.
Its pairwise ordering is derived from the same printed prize amounts. -/
namespace MindFormal.ChanceControls.Arithmetic
noncomputable section

def additiveValue (m _p : ℝ) : ℝ := m/100
def scalarTarget (q : Fin 3) (i : Fin 2) : ℝ :=
  responseTargets (1/5) (1/100) 0 (1/10) (controlPool q)
    (![5,9/2,5] q) (![9/2,4,4] q) 0 i

theorem additive_comparison (ma pa mb pb : ℝ) :
    additiveValue mb pb < additiveValue ma pa ↔ mb < ma := by
  unfold additiveValue
  constructor <;> intro h <;> linarith

theorem additive_no_cycle {a c e pa pc pe : ℝ}
    (hac : additiveValue c pc < additiveValue a pa)
    (hce : additiveValue e pe < additiveValue c pc) :
    ¬ additiveValue a pa < additiveValue e pe := by linarith

theorem scalar_bounds (q : Fin 3) (i : Fin 2) :
    2/25 < scalarTarget q i ∧ scalarTarget q i < 3/25 := by
  fin_cases q <;> fin_cases i <;>
    norm_num [scalarTarget, responseTargets, controlPool]

theorem scalar_gap (q : Fin 3) : 1/1000 < scalarTarget q 0-scalarTarget q 1 := by
  fin_cases q <;> norm_num [scalarTarget, responseTargets, controlPool]

theorem scalar_margins (q : Fin 3) :
    1/20+scoreAllowance < curve 1 (scalarTarget q 0) 0 1 ∧
    ∀ i : Fin 2, i ≠ 0 → (1/20+scoreAllowance)*scalarTarget q i <
      (1/20-scoreAllowance)*scalarTarget q 0 := by
  have hw : 9/100 < scalarTarget q 0 := by
    fin_cases q <;> norm_num [scalarTarget, responseTargets, controlPool]
  have hu := (scalar_bounds q 0).2
  constructor
  · dsimp only [curve]
    norm_num only [mul_zero, zero_mul, sub_zero, mul_one, neg_one_mul]
    have he := exp_one_bound
    dsimp only [scoreAllowance]
    nlinarith
  · intro i hi
    have hg := scalar_gap q
    have hb := (scalar_bounds q i).2
    fin_cases i
    · contradiction
    · change scalarTarget q 1 < 3/25 at hb
      change (1/20+scoreAllowance)*scalarTarget q 1 <
        (1/20-scoreAllowance)*scalarTarget q 0
      dsimp only [scoreAllowance]
      nlinarith

end
end MindFormal.ChanceControls.Arithmetic
