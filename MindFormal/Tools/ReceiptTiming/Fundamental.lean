import MindFormal.Tools.ReceiptTiming.LinearSystem
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped Topology BigOperators
attribute [local instance] Classical.decEq

variable {I : Type*} [Fintype I]

structure FundamentalPair (H : ℝ) (L : ℝ → I → I → ℝ) where
  U : ℝ → I → I → ℝ
  V : ℝ → I → I → ℝ
  continuous_U : Continuous U
  continuous_V : Continuous V
  initial_U : U 0=matrixIdentity
  initial_V : V 0=matrixIdentity
  ac_U : ∀ i j,AbsolutelyContinuousOnInterval (fun t ↦ U t i j) 0 H
  ac_V : ∀ i j,AbsolutelyContinuousOnInterval (fun t ↦ V t i j) 0 H
  ode_U : ∀ t ∈ Ioo 0 H,∀ i j,
    HasDerivAt (fun t ↦ U t i j) (matrixCompose (L t) (U t) i j) t
  ode_V : ∀ t ∈ Ioo 0 H,∀ i j,
    HasDerivAt (fun t ↦ V t i j) (-matrixCompose (V t) (L t) i j) t
  inverse_VU : ∀ t ∈ Icc 0 H,matrixCompose (V t) (U t)=matrixIdentity
  inverse_UV : ∀ t ∈ Icc 0 H,matrixCompose (U t) (V t)=matrixIdentity

/-- Full finite-content fundamental matrices exist and are two-sided
inverses. They have absolutely continuous, hence finite-variation entries.
No diagonal or commuting-coefficient restriction is imposed. -/
theorem fundamental_pair_exists {H : ℝ} (hH : 0≤H)
    (L : ℝ → I → I → ℝ) (hL : Continuous L) : Nonempty (FundamentalPair H L) := by
  let A := fun t i j ↦ -L t j i
  have hA : Continuous A := by unfold A; fun_prop
  choose u hu using fun j : I ↦ continuous_linear_system_exists hH L
    (fun _ ↦ (0 : I → ℝ)) hL continuous_const (fun i ↦ matrixIdentity i j)
  choose v hv using fun i : I ↦ continuous_linear_system_exists hH A
    (fun _ ↦ (0 : I → ℝ)) hA continuous_const (fun j ↦ matrixIdentity i j)
  let U := fun t i j ↦ (u j).IccExtend hH t i
  let V := fun t i j ↦ (v i).IccExtend hH t j
  have hUc : Continuous U := by unfold U; fun_prop
  have hVc : Continuous V := by unfold V; fun_prop
  have hU0 : U 0=matrixIdentity := by
    ext i j
    have he := congrFun (hu j ⟨0,le_rfl,hH⟩) i
    simp only [intervalIntegral.integral_same,add_zero] at he
    exact (congrFun (Set.IccExtend_val hH (u j) ⟨0,le_rfl,hH⟩) i).trans he
  have hV0 : V 0=matrixIdentity := by
    ext i j
    have he := congrFun (hv i ⟨0,le_rfl,hH⟩) j
    simp only [intervalIntegral.integral_same,add_zero] at he
    exact (congrFun (Set.IccExtend_val hH (v i) ⟨0,le_rfl,hH⟩) j).trans he
  have hdU (t : ℝ) (ht : t ∈ Ioo 0 H) (i j : I) :
      HasDerivAt (fun t ↦ U t i j) (matrixCompose (L t) (U t) i j) t := by
    have hd := continuous_linear_system_derivative hH L (fun _ ↦ (0 : I → ℝ))
      hL continuous_const (fun i ↦ matrixIdentity i j) (u j) (hu j) t
      ⟨ht.1.le,ht.2.le⟩
    have hi := hasDerivWithinAt_pi.mp hd i
    convert hi.hasDerivAt (Icc_mem_nhds ht.1 ht.2) using 1
    simp only [Pi.add_apply,Pi.zero_apply,add_zero,matrixApply,matrixCompose,U]
  have hdV (t : ℝ) (ht : t ∈ Ioo 0 H) (i j : I) :
      HasDerivAt (fun t ↦ V t i j) (-matrixCompose (V t) (L t) i j) t := by
    have hd := continuous_linear_system_derivative hH A (fun _ ↦ (0 : I → ℝ))
      hA continuous_const (fun j ↦ matrixIdentity i j) (v i) (hv i) t
      ⟨ht.1.le,ht.2.le⟩
    have hi := hasDerivWithinAt_pi.mp hd j
    convert hi.hasDerivAt (Icc_mem_nhds ht.1 ht.2) using 1
    simp only [Pi.add_apply,Pi.zero_apply,add_zero,matrixApply,matrixCompose,A,
      neg_mul,Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hVU (t : ℝ) (ht : t ∈ Icc 0 H) : matrixCompose (V t) (U t)=matrixIdentity := by
    ext i j
    let P := fun s ↦ matrixCompose (V s) (U s) i j
    have hPc : Continuous P := by unfold P matrixCompose; fun_prop
    have hdP (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt P 0 s := by
      have hs' : s ∈ Ioo 0 H := ⟨hs.1,hs.2.trans_le ht.2⟩
      have hh := HasDerivAt.sum (u:=Finset.univ)
        (fun k _ ↦ (hdV s hs' i k).mul (hdU s hs' k j))
      convert hh using 1
      · funext t
        simp [P,matrixCompose]
      · change (0:ℝ)=∑ k : I,((-matrixCompose (V s) (L s) i k)*U s k j+
          V s i k*matrixCompose (L s) (U s) k j)
        unfold matrixCompose
        simp only [Finset.sum_mul,Finset.mul_sum,neg_mul,Finset.sum_neg_distrib,
          Finset.sum_add_distrib]
        have he : (∑ k : I,∑ l : I,V s i l*L s l k*U s k j)=
            ∑ k : I,∑ l : I,V s i k*(L s k l*U s l j) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro l _
          ring
        rw [he]
        ring
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      hPc.continuousOn hdP intervalIntegrable_const
    have hP0 : P 0=matrixIdentity i j := by
      dsimp only [P]
      rw [hU0,hV0]
      simp [matrixCompose,matrixIdentity]
    simp only [intervalIntegral.integral_zero] at he
    change P t=matrixIdentity i j
    linarith
  have hUV (t : ℝ) (ht : t ∈ Icc 0 H) : matrixCompose (U t) (V t)=matrixIdentity := by
    let VM : Matrix I I ℝ := Matrix.of (V t)
    let UM : Matrix I I ℝ := Matrix.of (U t)
    have hm : VM*UM=1 := by
      ext i j
      simpa only [VM,UM,Matrix.of_apply,matrixCompose,matrixIdentity,
        Matrix.mul_apply,Matrix.one_apply] using
        congrFun (congrFun (hVU t ht) i) j
    have hm' : UM*VM=1 := mul_eq_one_comm.mp hm
    ext i j
    simpa only [VM,UM,Matrix.of_apply,matrixCompose,matrixIdentity,
      Matrix.mul_apply,Matrix.one_apply] using
      congrFun (congrFun hm' i) j
  refine ⟨⟨U,V,hUc,hVc,hU0,hV0,?_,?_,hdU,hdV,hVU,hUV⟩⟩
  · intro i j
    exact continuous_linear_system_ac hH L (fun _ ↦ (0 : I → ℝ)) hL continuous_const
      (fun i ↦ matrixIdentity i j) (u j) (hu j) i
  · intro i j
    exact continuous_linear_system_ac hH A (fun _ ↦ (0 : I → ℝ)) hA continuous_const
      (fun j ↦ matrixIdentity i j) (v i) (hv i) j

/-- W2.2 for the constructed full fundamental matrices. The original
aggregate innovation may have any source representation; only its continuous
version and the actual value integral equation enter this calculation. -/
theorem FundamentalPair.transport {H : ℝ} (hH : 0 ≤ H)
    {L : ℝ → I → I → ℝ} (F : FundamentalPair H L) (hL : Continuous L)
    (v f m : ℝ → I → ℝ) (hv : Continuous v) (hm : Continuous m)
    (hf : ∀ i,IntervalIntegrable (fun t ↦ f t i) volume 0 H)
    (heq : ∀ t ∈ Icc 0 H,∀ i,
      v t i-v 0 i=(∫ s in (0:ℝ)..t,matrixApply (L s) (v s) i+f s i)+
        (m t i-m 0 i)) :
    v H=matrixApply (F.U H)
      (v 0+(fun i ↦ ∫ t in (0:ℝ)..H,matrixApply (F.V t) (f t) i)+
        (fun i ↦ ∑ j,transportedInnovation (fun t ↦ F.V t i j) (fun t ↦ m t j) H)) := by
  apply matrix_transport (F.U H) (F.V H) (v 0) (v H)
    (fun i ↦ ∫ t in (0:ℝ)..H,matrixApply (F.V t) (f t) i)
    (fun i ↦ ∑ j,transportedInnovation (fun t ↦ F.V t i j) (fun t ↦ m t j) H)
    (F.inverse_UV H ⟨hH,le_rfl⟩)
  ext i
  have hi := inverse_transport hH F.V L v f m F.ac_V
    (fun i j ↦ by fun_prop) (fun i ↦ by fun_prop) hf (fun i ↦ by fun_prop)
    (fun t ht i j ↦ (F.ode_V t ht i j).deriv)
    (fun t ht i ↦ heq t (by simpa only [uIcc_of_le hH] using ht) i) i
  rw [F.initial_V,matrixApply_identity] at hi
  exact hi

end
end MindFormal.ReceiptTiming
