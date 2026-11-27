import MindFormal.Tools.ReceiptTiming.InnovationIdentification
import MindFormal.Tools.ReceiptTiming.ReferenceReflection

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {I : Type*} [Fintype I]

def vectorRead (ell v : I → ℝ) : ℝ := ∑ i,ell i*v i

def readAfter (ell : I → ℝ) (A : I → I → ℝ) : (I → ℝ) →L[ℝ] ℝ :=
  ∑ i,∑ j,(ell i*A i j) • ContinuousLinearMap.proj j

theorem readAfter_apply (ell : I → ℝ) (A : I → I → ℝ) (v : I → ℝ) :
    readAfter ell A v=vectorRead ell (matrixApply A v) := by
  simp only [readAfter,sum_apply,smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,vectorRead,matrixApply,Finset.mul_sum,mul_assoc]

def rewardKernel {H : ℝ} {L : ℝ → I → I → ℝ} (F : FundamentalPair H L)
    (η : ℝ) (C : ℝ → I → ℝ) (ell : I → ℝ) (t : ℝ) : ℝ :=
  readAfter ell (F.U H) (matrixApply (F.V t) (fun i ↦ η*C t i))

theorem rewardKernel_factor {H : ℝ} {L : ℝ → I → I → ℝ} (F : FundamentalPair H L)
    (η : ℝ) (C : ℝ → I → ℝ) (ell : I → ℝ) (K : ℝ → ℝ) (t : ℝ) :
    readAfter ell (F.U H) (matrixApply (F.V t) (fun i ↦ η*C t i*K t))=
      rewardKernel F η C ell t*K t := by
  have he : matrixApply (F.V t) (fun i ↦ η*C t i*K t)=
      K t • matrixApply (F.V t) (fun i ↦ η*C t i) := by
    ext i
    simp only [matrixApply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,map_smul]
  simp only [rewardKernel,smul_eq_mul,mul_comm]

/-- The full declared read has its actual cross-content kernel, entering
term and original-innovation term. This derives the matched-subclass
representation rather than assuming the desired scalar receipt identity. -/
theorem FundamentalPair.read_transport {H : ℝ} (hH : 0 ≤ H)
    {L : ℝ → I → I → ℝ} (F : FundamentalPair H L) (hL : Continuous L)
    (v f m : ℝ → I → ℝ) (hv : Continuous v) (hm : Continuous m)
    (hf : ∀ i,IntervalIntegrable (fun t ↦ f t i) volume 0 H)
    (heq : ∀ t ∈ Icc 0 H,∀ i,v t i-v 0 i=
      (∫ s in (0:ℝ)..t,matrixApply (L s) (v s) i+f s i)+(m t i-m 0 i))
    (ell : I → ℝ) :
    vectorRead ell (v H)=readAfter ell (F.U H) (v 0)+
      (∫ t in (0:ℝ)..H,readAfter ell (F.U H) (matrixApply (F.V t) (f t)))+
      readAfter ell (F.U H)
        (fun i ↦ ∑ j,transportedInnovation (fun t ↦ F.V t i j) (fun t ↦ m t j) H) := by
  have hVc := F.continuous_V
  have hg (i : I) : IntervalIntegrable (fun t ↦ matrixApply (F.V t) (f t) i) volume 0 H := by
    unfold matrixApply
    have hi := IntervalIntegrable.sum Finset.univ fun j _ ↦ (hf j).continuousOn_mul
      (show ContinuousOn (fun t ↦ F.V t i j) (uIcc 0 H) from by fun_prop)
    convert hi using 1
    ext t
    simp only [Finset.sum_apply]
  have hgvec : IntervalIntegrable (fun t ↦ matrixApply (F.V t) (f t)) volume 0 H :=
    intervalIntegrable_coordinates hg
  have hint : (fun i ↦ ∫ t in (0:ℝ)..H,matrixApply (F.V t) (f t) i)=
      ∫ t in (0:ℝ)..H,matrixApply (F.V t) (f t) := by
    ext i
    exact (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm hgvec
  rw [F.transport hH hL v f m hv hm hf heq,← readAfter_apply,hint,map_add,map_add]
  rw [← (readAfter ell (F.U H)).intervalIntegral_comp_comm hgvec]

end
end MindFormal.ReceiptTiming
