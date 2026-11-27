import MindFormal.Run.A695LearningValue.LearningBounds

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open A595Carried
open scoped BigOperators

/-- Complete II minus its leading filtered-input coefficient. Both loss
terms are charged; the actual activities and traces may move in `[0,2]`. -/
theorem neutral_write_remainder {N : ℕ} (z : MindState (Fin N) 1 Unit Unit)
    (u xb rb : Fin N → ℝ) {m β K E : ℝ}
    (hm : 0 ≤ m) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hu : ∀ i, |u i| ≤ 1) (hx : ∀ i, |mindActivity z i| ≤ 2)
    (hr : ∀ i, |mindTrace z i ()| ≤ 2) (hrb : ∀ i, |rb i| ≤ 1)
    (hxe : ∀ i, |mindActivity z i - xb i| ≤ E)
    (hre : ∀ i, |mindTrace z i () - rb i| ≤ E)
    (hw : ∀ i j, |mindRelation z i j| ≤ K) (i j : Fin N) :
    |m*((1-β)*mindTrace z j ()*(u i-∑ l,mindRelation z i l*mindActivity z l)+
      β*mindActivity z i*(mindTrace z j ()-mindRelation z i j))-
      m*(rb j*((1-β)*u i+β*xb i))| ≤ m*(3*E+(4*N+2)*K) := by
  let x := mindActivity z i
  let r := mindTrace z j ()
  let p := ∑ l,mindRelation z i l*mindActivity z l
  have hb0 : 0 ≤ 1-β := by linarith
  have hc : |(1-β)*u i+β*x| ≤ 2 := by
    apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_of_nonneg hb0,abs_of_nonneg hβ]
    have h1 := mul_le_mul_of_nonneg_left (hu i) hb0
    have h2 := mul_le_mul_of_nonneg_left (hx i) hβ
    change (1-β)*|u i|+β*|mindActivity z i| ≤ 2
    nlinarith
  have h0 : |(r-rb j)*((1-β)*u i+β*x)| ≤ 2*E := by
    rw [abs_mul]
    exact (mul_le_mul (hre j) hc (abs_nonneg _) hE).trans (by ring_nf; rfl)
  have h1 : |rb j*β*(x-xb i)| ≤ E := by
    have hc1 : |rb j*β| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg hβ]
      exact (mul_le_mul_of_nonneg_right (hrb j) hβ).trans (by simpa using hβ1)
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hc1 (hxe i) (abs_nonneg _) (by norm_num)
  have hp : |p| ≤ 2*N*K := by
    have hh := neutral_prediction_bound z hK (by norm_num : (0 : ℝ) ≤ 2) hx hw i
    convert hh using 1; ring
  have hcr : |(1-β)*r| ≤ 2 := by
    rw [abs_mul,abs_of_nonneg hb0]
    exact (mul_le_mul_of_nonneg_left (hr j) hb0).trans (by nlinarith)
  have hcx : |β*x| ≤ 2 := by
    rw [abs_mul,abs_of_nonneg hβ]
    exact (mul_le_mul_of_nonneg_left (hx i) hβ).trans (by nlinarith)
  have hl0 : |(1-β)*r*p| ≤ 4*N*K := by
    rw [abs_mul]
    have hh := mul_le_mul hcr hp (abs_nonneg p) (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith
  have hl1 : |β*x*mindRelation z i j| ≤ 2*K := by
    rw [abs_mul]
    exact mul_le_mul hcx (hw i j) (abs_nonneg _) (by norm_num)
  have hd : |(r-rb j)*((1-β)*u i+β*x)+rb j*β*(x-xb i)| ≤ 3*E :=
    ((abs_add_le _ _).trans (add_le_add h0 h1)).trans (by ring_nf; rfl)
  have hl : |(1-β)*r*p+β*x*mindRelation z i j| ≤ (4*N+2)*K :=
    ((abs_add_le _ _).trans (add_le_add hl0 hl1)).trans (by ring_nf; rfl)
  have he : m*((1-β)*r*(u i-p)+β*x*(r-mindRelation z i j))-
      m*(rb j*((1-β)*u i+β*xb i))=
      m*((r-rb j)*((1-β)*u i+β*x)+rb j*β*(x-xb i))-
        m*((1-β)*r*p+β*x*mindRelation z i j) := by ring
  change |m*((1-β)*r*(u i-p)+β*x*(r-mindRelation z i j))-
    m*(rb j*((1-β)*u i+β*xb i))| ≤ _
  rw [he]
  apply (abs_sub _ _).trans
  simp only [abs_mul,abs_of_nonneg hm]
  have hh := add_le_add (mul_le_mul_of_nonneg_left hd hm)
    (mul_le_mul_of_nonneg_left hl hm)
  exact hh.trans (by ring_nf; rfl)

end
end MindFormal.A695LearningValue
