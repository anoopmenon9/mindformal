import MindFormal.Run.WritingVariation
import MindFormal.Run.PhysicalGlobalEquations
import MindFormal.Tools.ReceiptTiming.IntegralGronwall

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def relationRow (G : PhysicalGlobalData N n T Λ) (i : Fin N) (t : ℝ) : Fin N → ℝ :=
  fun j ↦ mindRelation (G.state t) i j

/-- Rowwise growth charges only the receiver's own input bound, all its
incoming coefficients and its original innovation. The activity and trace
rates do not enter the exponential coefficient. -/
theorem native_row_envelope (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {H M A C b : ℝ} (hH : 0≤H) (hM : 0≤M) (hA : 0≤A) (hC : 0≤C) (hb : 0≤b)
    (hstart : ∀ j,|mindRelation (G.state 0) i j|≤M)
    (hnoise : ∀ t∈Icc (0 : ℝ) H,∀ j,|G.driver t.toNNReal (.inl (i,j))|≤b)
    (hcoefficient : ∀ t∈Icc (0 : ℝ) H,∀ j,
      |assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,j))|≤
        A+C*‖relationRow G i t‖) :
    ∀ t∈Icc (0 : ℝ) H,∀ j,
      |mindRelation (G.state t) i j|≤(M+b+A*H)*Real.exp (C*t) := by
  let D : ℝ → ℝ := fun t ↦ ‖relationRow G i t‖
  have hrow : Continuous (relationRow G i) := by
    unfold relationRow mindRelation
    fun_prop
  have hD : Continuous D := hrow.norm
  have hineq : ∀ t∈Icc (0 : ℝ) H,D t≤M+b+A*H+∫ s in (0 : ℝ)..t,C*D s := by
    intro t ht
    have hI : 0≤∫ s in (0 : ℝ)..t,C*D s :=
      intervalIntegral.integral_nonneg ht.1 (fun s _ ↦ mul_nonneg hC (norm_nonneg _))
    apply (pi_norm_le_iff_of_nonneg (by positivity :
      0≤M+b+A*H+∫ s in (0 : ℝ)..t,C*D s)).mpr
    intro j
    have he := physicalGlobal_increment G (.inl (i,j)) rfl le_rfl ht.1
    have hd := physicalGlobal_drift_coordinate_integrable G (.inl (i,j)) le_rfl ht.1
    have hi : IntervalIntegrable (fun s ↦ A+C*D s) volume 0 t :=
      (continuous_const.add (continuous_const.mul hD)).intervalIntegrable _ _
    have hbound : |∫ s in (0 : ℝ)..t,
        assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i,j))|≤
        ∫ s in (0 : ℝ)..t,A+C*D s := by
      exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
        (intervalIntegral.integral_mono_on ht.1 hd.norm hi
          (fun s hs ↦ hcoefficient s ⟨hs.1,hs.2.trans ht.2⟩ j))
    have hn := hnoise t ht j
    have hz := congrFun G.driver_zero (.inl (i,j))
    have hdelta : |mindRelation (G.state t) i j-mindRelation (G.state 0) i j|≤
        (∫ s in (0 : ℝ)..t,A+C*D s)+b := by
      change |G.state t (.inl (i,j))-G.state 0 (.inl (i,j))|≤_
      rw [he,Real.toNNReal_zero,hz]
      simp only [Pi.zero_apply,sub_zero]
      exact (abs_add_le _ _).trans (add_le_add hbound hn)
    have htri := abs_sub_le (mindRelation (G.state t) i j)
      (mindRelation (G.state 0) i j) 0
    simp only [sub_zero] at htri
    have hCD : IntervalIntegrable (fun s ↦ C*D s) volume 0 t :=
      (continuous_const.mul hD).intervalIntegrable _ _
    rw [intervalIntegral.integral_add intervalIntegrable_const hCD,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hdelta
    change ‖relationRow G i t j‖≤_
    rw [Real.norm_eq_abs]
    change |mindRelation (G.state t) i j|≤_
    linarith [hstart j,mul_le_mul_of_nonneg_left ht.2 hA]
  have hg := ReceiptTiming.integral_gronwall hH (fun _ ↦ C) D continuous_const hD
    (fun _ _ ↦ hC) hineq
  intro t ht j
  have h := hg t ht
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  exact (norm_le_pi_norm (relationRow G i t) j).trans (by simpa only [mul_comm] using h)

end
end MindFormal.A695LogicPaper.TC7
