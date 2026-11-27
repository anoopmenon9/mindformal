import MindFormal.Tools.A640SharedReports.PairRisk
import MindFormal.Tools.A640SharedReports.Composition

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open scoped BigOperators

/-- Conditional four-state law of two independent fair-sign report channels.
The weights are the actual report masses and u,v their conditional means. -/
def reportCell (u v:ℝ) (p q:Bool) : ℝ := (1+sign p*u)*(1+sign q*v)/4

def cellLoss (z a b c u v f:ℝ) : ℝ :=
  ∑ p:Bool,∑ q:Bool,reportCell u v p q*(task z a b c p q-f)^2

def posteriorTask (z a b c u v:ℝ) : ℝ := z+a*u+b*v+c*u*v

theorem cell_loss (z a b c u v f:ℝ) :
    cellLoss z a b c u v f=
      a^2*(1-u^2)+b^2*(1-v^2)+c^2*(1-u^2*v^2)+
      2*a*c*v*(1-u^2)+2*b*c*u*(1-v^2)+
      (f-posteriorTask z a b c u v)^2 := by
  simp [cellLoss,reportCell,task,sign,posteriorTask]
  ring

theorem report_cell_probability {u v:ℝ} (hu:|u|≤1) (hv:|v|≤1) :
    (∀ p q,0≤reportCell u v p q) ∧ (∑ p:Bool,∑ q:Bool,reportCell u v p q)=1 := by
  obtain ⟨hul,huu⟩:=abs_le.mp hu
  obtain ⟨hvl,hvu⟩:=abs_le.mp hv
  constructor
  · intro p q
    cases p <;> cases q <;> simp only [reportCell,sign,Bool.false_eq_true,ite_false,ite_true,neg_one_mul,one_mul] <;>
      apply div_nonneg <;> first | apply mul_nonneg <;> linarith | norm_num
  · simp [reportCell,sign]
    ring

section Finite
variable {I J:Type*} [Fintype I] [Fintype J]

def finiteRisk (w:I→ℝ) (z:J→ℝ) (u:I→ℝ) (v:J→ℝ)
    (z0 a b c:ℝ) (f:I→J→ℝ) : ℝ :=
  ∑ i,∑ j,w i*z j*cellLoss z0 a b c (u i) (v j) (f i j)

def finiteExecution (w:I→ℝ) (z:J→ℝ) (u:I→ℝ) (v:J→ℝ)
    (z0 a b c:ℝ) (f:I→J→ℝ) : ℝ :=
  ∑ i,∑ j,w i*z j*(f i j-posteriorTask z0 a b c (u i) (v j))^2

def residualVariance (w:I→ℝ) (u:I→ℝ) : ℝ := ∑ i,w i*(1-u i^2)

/-- Independent calibrated report channels are centered. This expansion
integrates their actual conditional four-state squared losses. -/
theorem finite_projection (w:I→ℝ) (z:J→ℝ) (u:I→ℝ) (v:J→ℝ)
    (hw:(∑ i,w i)=1) (hz:(∑ j,z j)=1)
    (hu:(∑ i,w i*u i)=0) (hv:(∑ j,z j*v j)=0)
    (z0 a b c:ℝ) (f:I→J→ℝ) :
    finiteRisk w z u v z0 a b c f=
      missingRisk a b c (residualVariance w u) (residualVariance z v)+
        finiteExecution w z u v z0 a b c f := by
  have hcell (i:I) (j:J) :
      w i*z j*cellLoss z0 a b c (u i) (v j) (f i j)=
        w i*(a^2*(1-u i^2))*z j+
        w i*(b^2)*(z j*(1-v j^2))+
        c^2*(w i*z j-(w i*u i^2)*(z j*v j^2))+
        (2*a*c*(w i*(1-u i^2)))*(z j*v j)+
        (2*b*c*(w i*u i))*(z j*(1-v j^2))+
        w i*z j*(f i j-posteriorTask z0 a b c (u i) (v j))^2 := by
    rw [cell_loss]
    ring
  have hwu : (∑ i,w i*u i^2)=1-residualVariance w u := by
    simp only [residualVariance,mul_sub,mul_one,Finset.sum_sub_distrib,hw]
    ring
  have hzv : (∑ j,z j*v j^2)=1-residualVariance z v := by
    simp only [residualVariance,mul_sub,mul_one,Finset.sum_sub_distrib,hz]
    ring
  unfold finiteRisk finiteExecution
  simp_rw [hcell,mul_sub,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_mul]
  simp only [hw,hz,hv,hwu,hzv,mul_zero,add_zero,mul_one,one_mul]
  unfold missingRisk residualVariance
  ring_nf
  have hA : (∑ i,(w i*a^2-w i*a^2*u i^2))=a^2*(∑ i,(w i-w i*u i^2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hBC : (∑ i,b*c*w i*u i*2)=0 := by
    calc
      _=(2*b*c)*(∑ i,w i*u i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _=0 := by rw [hu,mul_zero]
  rw [hA,hBC]
  ring

theorem execution_nonnegative (w:I→ℝ) (z:J→ℝ) (u:I→ℝ) (v:J→ℝ)
    (hw:∀ i,0≤w i) (hz:∀ j,0≤z j) (z0 a b c:ℝ) (f:I→J→ℝ) :
    0≤finiteExecution w z u v z0 a b c f := by
  exact Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦
    mul_nonneg (mul_nonneg (hw i) (hz j)) (sq_nonneg _)))
end Finite
end
end MindFormal.A640SharedReports
