import MindFormal.Tools.ReceiptTiming.Fundamental

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory Filter Topology ReceiptTiming
open scoped BigOperators
attribute [local instance] Classical.decEq

variable {I : Type*} [Fintype I]

/-- Integral-equation regularity for bounded measurable matrix coefficients.
Jumps in the received stream are allowed; derivatives are time-a.e. -/
theorem homogeneous_regular {H B : ℝ} (hH : 0 ≤ H)
    (A : ℝ → I → I → ℝ) (hA : Measurable A) (hB : 0 ≤ B)
    (hAb : ∀ t ∈ Icc 0 H, ‖A t‖ ≤ B) (start : I → ℝ)
    (x : C(HorizonTime H,I → ℝ))
    (hx : ∀ t, x t = start + ∫ s in (0 : ℝ)..t, matrixApply (A s) (x.IccExtend hH s)) :
    (∀ i, AbsolutelyContinuousOnInterval (fun t ↦ x.IccExtend hH t i) 0 H) ∧
    ∀ᵐ t ∂volume, t ∈ Ioo 0 H → ∀ i,
      HasDerivAt (fun s ↦ x.IccExtend hH s i)
        (matrixApply (A t) (x.IccExtend hH t) i) t := by
  let g : ℝ → I → ℝ := fun s ↦ matrixApply (A s) (x.IccExtend hH s)
  have hgc : Continuous (x.IccExtend hH) := by fun_prop
  have hgm : Measurable g := by unfold g matrixApply; fun_prop
  have hgi : IntervalIntegrable g volume 0 H := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hH).mpr
    apply Integrable.of_bound hgm.aestronglyMeasurable.restrict ((Fintype.card I : ℝ)*B*‖x‖)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    apply (matrixApply_bound (A t) (x.IccExtend hH t)).trans
    have hxt : ‖x.IccExtend hH t‖ ≤ ‖x‖ := by
      calc
        _ = ‖x ⟨t,ht⟩‖ := congrArg norm (Set.IccExtend_val hH x ⟨t,ht⟩)
        _ ≤ ‖x‖ := x.norm_coe_le_norm _
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (hAb t ht) (Nat.cast_nonneg _)) hxt
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hB)
  have hge (t : ℝ) (ht : t ∈ Icc 0 H) :
      x.IccExtend hH t = start + ∫ s in (0 : ℝ)..t, g s :=
    (Set.IccExtend_val hH x ⟨t,ht⟩).trans (hx ⟨t,ht⟩)
  have hac (i : I) : AbsolutelyContinuousOnInterval (fun t ↦ x.IccExtend hH t i) 0 H := by
    have hi : IntervalIntegrable (fun s ↦ g s i) volume 0 H :=
      ⟨hgi.1.eval i,hgi.2.eval i⟩
    apply ((LipschitzWith.const (start i)).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr
    intro t ht
    have ht' : t ∈ Icc 0 H := by simpa only [uIcc_of_le hH] using ht
    have hc := (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm
      (hgi.mono_set (by
        rw [uIcc_of_le ht'.1,uIcc_of_le hH]
        exact Icc_subset_Icc le_rfl ht'.2))
    change start i + (∫ s in (0 : ℝ)..t, g s i) = x.IccExtend hH t i
    change (∫ s in (0 : ℝ)..t, g s i) = (∫ s in (0 : ℝ)..t,g s) i at hc
    rw [hc]
    exact (congrFun (hge t ht') i).symm
  refine ⟨hac,?_⟩
  filter_upwards [hgi.ae_hasDerivAt_integral] with t hd ht i
  have ht' : t ∈ uIcc 0 H := by
    rw [uIcc_of_le hH]
    exact ⟨ht.1.le,ht.2.le⟩
  have hi := hasDerivAt_pi.mp ((hd ht' 0 left_mem_uIcc).const_add start) i
  apply hi.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact congrFun (hge s ⟨hs.1.le,hs.2.le⟩) i

structure MeasurableFundamental (H : ℝ) (L : ℝ → I → I → ℝ) where
  U : ℝ → I → I → ℝ
  V : ℝ → I → I → ℝ
  continuous_U : Continuous U
  continuous_V : Continuous V
  initial_U : U 0=matrixIdentity
  initial_V : V 0=matrixIdentity
  ac_U : ∀ i j,AbsolutelyContinuousOnInterval (fun t ↦ U t i j) 0 H
  ac_V : ∀ i j,AbsolutelyContinuousOnInterval (fun t ↦ V t i j) 0 H
  ode_U : ∀ᵐ t ∂volume, t ∈ Ioo 0 H → ∀ i j,
    HasDerivAt (fun t ↦ U t i j) (matrixCompose (L t) (U t) i j) t
  ode_V : ∀ᵐ t ∂volume, t ∈ Ioo 0 H → ∀ i j,
    HasDerivAt (fun t ↦ V t i j) (-matrixCompose (V t) (L t) i j) t
  inverse_VU : ∀ t ∈ Icc 0 H,matrixCompose (V t) (U t)=matrixIdentity
  inverse_UV : ∀ t ∈ Icc 0 H,matrixCompose (U t) (V t)=matrixIdentity

/-- Full fundamental matrices for bounded measurable time coefficients.
The inverse is proved by the absolutely continuous product rule, so jumps
in a native received stream impose no continuity assumption on its gain. -/
theorem measurable_fundamental_exists {H B : ℝ} (hH : 0 ≤ H)
    (L : ℝ → I → I → ℝ) (hL : Measurable L) (hB : 0 ≤ B)
    (hLb : ∀ t ∈ Icc 0 H, ‖L t‖ ≤ B) :
    Nonempty (MeasurableFundamental H L) := by
  let A := fun t i j ↦ -L t j i
  have hA : Measurable A := by unfold A; fun_prop
  have hAb : ∀ t ∈ Icc 0 H, ‖A t‖ ≤ B := by
    intro t ht
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro j
    simpa only [A,norm_neg] using
      ((norm_le_pi_norm (L t j) i).trans (norm_le_pi_norm (L t) j)).trans (hLb t ht)
  have existence (K : ℝ → I → I → ℝ) (hm : Measurable K)
      (hb : ∀ t ∈ Icc 0 H, ‖K t‖ ≤ B) (start : I → ℝ) :
      ∃ x : C(HorizonTime H,I → ℝ), ∀ t,
        x t = start + ∫ s in (0 : ℝ)..t, matrixApply (K s) (x.IccExtend hH s) := by
    simpa only [add_zero] using linear_system_exists hH K (fun _ ↦ (0 : I → ℝ))
      hm measurable_const hB (le_refl 0) hb (fun _ _ ↦ by simp) start
  choose u hu using fun j : I ↦ existence L hL hLb (fun i ↦ matrixIdentity i j)
  choose v hv using fun i : I ↦ existence A hA hAb (fun j ↦ matrixIdentity i j)
  let U := fun t i j ↦ (u j).IccExtend hH t i
  let V := fun t i j ↦ (v i).IccExtend hH t j
  have hUc : Continuous U := by unfold U; fun_prop
  have hVc : Continuous V := by unfold V; fun_prop
  have hU0 : U 0 = matrixIdentity := by
    ext i j
    have he := congrFun (hu j ⟨0,le_rfl,hH⟩) i
    simp only [intervalIntegral.integral_same,add_zero] at he
    exact (congrFun (Set.IccExtend_val hH (u j) ⟨0,le_rfl,hH⟩) i).trans he
  have hV0 : V 0 = matrixIdentity := by
    ext i j
    have he := congrFun (hv i ⟨0,le_rfl,hH⟩) j
    simp only [intervalIntegral.integral_same,add_zero] at he
    exact (congrFun (Set.IccExtend_val hH (v i) ⟨0,le_rfl,hH⟩) j).trans he
  have hru (j : I) := homogeneous_regular hH L hL hB hLb
    (fun i ↦ matrixIdentity i j) (u j) (hu j)
  have hrv (i : I) := homogeneous_regular hH A hA hB hAb
    (fun j ↦ matrixIdentity i j) (v i) (hv i)
  have hacU (i j : I) : AbsolutelyContinuousOnInterval (fun t ↦ U t i j) 0 H :=
    (hru j).1 i
  have hacV (i j : I) : AbsolutelyContinuousOnInterval (fun t ↦ V t i j) 0 H :=
    (hrv i).1 j
  have hdU : ∀ᵐ t ∂volume, t ∈ Ioo 0 H → ∀ i j,
      HasDerivAt (fun t ↦ U t i j) (matrixCompose (L t) (U t) i j) t := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hru j).2] with t hd ht i j
    exact hd j ht i
  have hdV : ∀ᵐ t ∂volume, t ∈ Ioo 0 H → ∀ i j,
      HasDerivAt (fun t ↦ V t i j) (-matrixCompose (V t) (L t) i j) t := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hrv i).2] with t hd ht i j
    convert hd i ht j using 1
    simp only [matrixApply,matrixCompose,A,neg_mul,Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hVU (t : ℝ) (ht : t ∈ Icc 0 H) : matrixCompose (V t) (U t) = matrixIdentity := by
    ext i j
    let P := fun s ↦ matrixCompose (V s) (U s) i j
    have hac : AbsolutelyContinuousOnInterval P 0 H := by
      have hs (s : Finset I) : AbsolutelyContinuousOnInterval
          (fun t ↦ ∑ k ∈ s,V t i k*U t k j) 0 H := by
        induction s using Finset.induction_on with
        | empty => simpa using (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
        | @insert k s hk ih =>
          apply (((hacV i k).mul (hacU k j)).add ih).congr
          intro t _
          simp only [Pi.add_apply,Pi.mul_apply,Finset.sum_insert hk]
      exact hs Finset.univ
    have hdP : ∀ᵐ s ∂volume, s ∈ uIcc 0 H → HasDerivAt P 0 s := by
      have hn0 : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := ae_iff.mpr (by simp)
      have hnH : ∀ᵐ s ∂volume, s ≠ H := ae_iff.mpr (by simp)
      filter_upwards [hdU,hdV,hn0,hnH] with s hdu hdv hs0 hsH hs
      have hs' : s ∈ Ioo 0 H := by
        rw [uIcc_of_le hH] at hs
        exact ⟨lt_of_le_of_ne hs.1 hs0.symm,lt_of_le_of_ne hs.2 hsH⟩
      have hh := HasDerivAt.sum (u:=Finset.univ)
        (fun k _ ↦ (hdv hs' i k).mul (hdu hs' k j))
      convert hh using 1
      · funext s
        simp [P,matrixCompose]
      · change (0 : ℝ) = ∑ k : I,((-matrixCompose (V s) (L s) i k)*U s k j+
          V s i k*matrixCompose (L s) (U s) k j)
        unfold matrixCompose
        simp only [Finset.sum_mul,Finset.mul_sum,neg_mul,Finset.sum_neg_distrib,
          Finset.sum_add_distrib]
        have he : (∑ k : I,∑ l : I,V s i l*L s l k*U s k j) =
            ∑ k : I,∑ l : I,V s i k*(L s k l*U s l j) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro l _
          ring
        rw [he]
        ring
    obtain ⟨c,hc⟩ := hac.const_of_ae_hasDerivAt_zero hdP
    have hP0 : P 0 = matrixIdentity i j := by
      dsimp only [P]
      rw [hU0,hV0]
      simp [matrixCompose,matrixIdentity]
    change P t = matrixIdentity i j
    exact (hc t (by simpa only [uIcc_of_le hH] using ht)).trans
      ((hc 0 (by simp)).symm.trans hP0)
  have hUV (t : ℝ) (ht : t ∈ Icc 0 H) : matrixCompose (U t) (V t) = matrixIdentity := by
    let VM : Matrix I I ℝ := Matrix.of (V t)
    let UM : Matrix I I ℝ := Matrix.of (U t)
    have hm : VM*UM = 1 := by
      ext i j
      simpa only [VM,UM,Matrix.of_apply,matrixCompose,matrixIdentity,Matrix.mul_apply,
        Matrix.one_apply] using congrFun (congrFun (hVU t ht) i) j
    have hm' : UM*VM = 1 := mul_eq_one_comm.mp hm
    ext i j
    simpa only [VM,UM,Matrix.of_apply,matrixCompose,matrixIdentity,Matrix.mul_apply,
      Matrix.one_apply] using congrFun (congrFun hm' i) j
  exact ⟨⟨U,V,hUc,hVc,hU0,hV0,hacU,hacV,hdU,hdV,hVU,hUV⟩⟩

end
end MindFormal.A641Awareness
