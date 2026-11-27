import MindFormal.Example.ReceiptTiming.AcquisitionUniform
import MindFormal.Tools.ReceiptTiming.DiagonalPerturbation

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped Topology BigOperators

def acquisitionC (x r W t : ℝ) (i : Fin 2) : ℝ :=
  if i=0 then trainingC t else residualC x r (W+t)

def acquisitionCp (x r W t : ℝ) (i : Fin 2) : ℝ :=
  if i=0 then trainingX t-trainingC t
  else residualX x (W+t)-residualC x r (W+t)

def acquisitionMatrix (x r W t : ℝ) : Fin 2 → Fin 2 → ℝ :=
  contentTransport 1 1 (acquisitionC x r W t) (acquisitionCp x r W t)

def acquisitionForcing (x r W K t : ℝ) (i : Fin 2) : ℝ :=
  acquisitionC x r W t i*K

def acquisitionDiagonal (t : ℝ) (i : Fin 2) : ℝ :=
  if i=0 then trainingCoefficient 1 t else 0

def acquisitionReference (K bank t : ℝ) (i : Fin 2) : ℝ :=
  if i=0 then trainingValue 1 K t else bank

theorem acquisition_decomposition (x r W K t : ℝ) (v : Fin 2 → ℝ) (i : Fin 2) :
    matrixApply (acquisitionMatrix x r W t) v i+acquisitionForcing x r W K t i=
      acquisitionDiagonal t i*v i+(if i=0 then trainingC t*K else 0)+
        twoContentDefect (trainingC t) (trainingX t-trainingC t)
          (residualC x r (W+t)) (residualX x (W+t)-residualC x r (W+t)) K v i := by
  fin_cases i <;>
    norm_num [matrixApply,acquisitionMatrix,contentTransport,acquisitionC,
      acquisitionCp,acquisitionForcing,acquisitionDiagonal,twoContentDefect,
      Fin.sum_univ_two,trainingCoefficient]; ring

/-- The complete two-content value equation, with residual alternative
presence and every off-diagonal entry, has a constructed finite solution. -/
theorem acquisition_system_exists {H : ℝ} (hH : 0 ≤ H) (x r W K bank : ℝ) :
    ∃ v : ℝ → Fin 2 → ℝ,Continuous v ∧ v 0=acquisitionReference K bank 0 ∧
      ∀ t ∈ Ioo 0 H,∀ i,
        HasDerivAt (fun t ↦ v t i)
          (matrixApply (acquisitionMatrix x r W t) (v t) i+
            acquisitionForcing x r W K t i) t := by
  have hA : Continuous (acquisitionMatrix x r W) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    unfold acquisitionMatrix contentTransport acquisitionC acquisitionCp trainingC trainingX
      residualC residualX
    split_ifs <;> fun_prop
  have hf : Continuous (acquisitionForcing x r W K) := by
    apply continuous_pi
    intro i
    unfold acquisitionForcing acquisitionC trainingC residualC
    split_ifs <;> fun_prop
  obtain ⟨v,hv⟩ := continuous_linear_system_exists hH _ _ hA hf
    (acquisitionReference K bank 0)
  refine ⟨Set.IccExtend hH (fun t ↦ v t),by fun_prop,?_,?_⟩
  · have he := (Set.IccExtend_val hH v ⟨0,le_rfl,hH⟩).trans (hv ⟨0,le_rfl,hH⟩)
    simpa only [intervalIntegral.integral_same,add_zero] using he
  · intro t ht i
    have hd := continuous_linear_system_derivative hH _ _ hA hf
      (acquisitionReference K bank 0) v hv t ⟨ht.1.le,ht.2.le⟩
    convert (hasDerivWithinAt_pi.mp hd i).hasDerivAt (Icc_mem_nhds ht.1 ht.2) using 1 <;>
      simp only [ContinuousMap.IccExtend,ContinuousMap.coe_mk,Set.IccExtend,Pi.add_apply]

/-- An arbitrarily long a block changes the washed-out b bank by at most
the same L1 perturbation bill. The later horizon is not in the exponential. -/
theorem acquisition_coupled_bound {H x r W K bank B δ : ℝ}
    (hH : 0 ≤ H) (hx : 0 ≤ x) (hxb : x ≤ 2/5)
    (hr : 0 ≤ r) (hrb : r ≤ 2/5) (hW : 0 ≤ W)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hyb : ∀ t ∈ Icc 0 H,∀ i,|acquisitionReference K bank t i| ≤ B)
    (htail : residualTail x r W ≤ δ)
    (v : ℝ → Fin 2 → ℝ) (hv : Continuous v)
    (hv0 : v 0=acquisitionReference K bank 0)
    (hv' : ∀ t ∈ Ioo 0 H,∀ i,
      HasDerivAt (fun t ↦ v t i)
        (matrixApply (acquisitionMatrix x r W t) (v t) i+
          acquisitionForcing x r W K t i) t) :
    ∀ t ∈ Icc 0 H,‖v t-acquisitionReference K bank t‖ ≤
      (2*Real.exp (4/25))*(B+K/2)*δ*Real.exp ((2*Real.exp (4/25))*δ) := by
  let y := acquisitionReference K bank
  let z := fun t ↦ v t-y t
  let d := fun t i ↦ twoContentDefect (trainingC t) (trainingX t-trainingC t)
    (residualC x r (W+t)) (residualX x (W+t)-residualC x r (W+t)) K (v t) i
  let k := fun t ↦ |residualC x r (W+t)|+
    |residualX x (W+t)-residualC x r (W+t)|
  have htrain : Continuous (trainingValue 1 K) :=
    continuous_iff_continuousAt.mpr (fun t ↦ (trainingValue_deriv 1 K t).continuousAt)
  have hy : Continuous y := by
    apply continuous_pi
    intro i
    unfold y acquisitionReference
    split_ifs <;> fun_prop
  have hz : Continuous z := hv.sub hy
  have hd : Continuous d := by
    apply continuous_pi
    intro i
    unfold d twoContentDefect trainingC trainingX residualC residualX
    split_ifs <;> fun_prop
  have hk : Continuous k := by unfold k residualC residualX; fun_prop
  have ha : Continuous acquisitionDiagonal := by
    apply continuous_pi
    intro i
    unfold acquisitionDiagonal trainingCoefficient trainingC trainingX
    split_ifs <;> fun_prop
  suffices hh : ∀ t ∈ Icc 0 H,‖z t‖ ≤
      Real.exp (4/25)*(B+K/2)*(2*δ)*Real.exp (Real.exp (4/25)*(2*δ)) by
    intro t ht
    simpa only [z,y,mul_assoc,mul_left_comm,mul_comm] using hh t ht
  apply diagonal_perturbation (M:=Real.exp (4/25)) (B:=B+K/2) (δ:=2*δ)
    hH (by positivity) (by positivity) (by positivity)
    acquisitionDiagonal d z (fun t ↦ 2*k t) ha hd hz (hk.const_mul 2) _ _ _ _ _ _
  · dsimp only [z]
    rw [hv0]
    exact sub_self _
  · intro t ht i
    have hy' : HasDerivAt (fun t ↦ y t i)
        (acquisitionDiagonal t i*y t i+(if i=0 then trainingC t*K else 0)) t := by
      fin_cases i
      · convert trainingValue_deriv 1 K t using 1 <;>
          norm_num [y,acquisitionReference,acquisitionDiagonal,trainingCoefficient]; ring
      · convert hasDerivAt_const t bank using 1 <;>
          norm_num [y,acquisitionReference,acquisitionDiagonal]
    convert (hv' t ht i).sub hy' using 1
    dsimp only [z,d,Pi.sub_apply]
    rw [acquisition_decomposition]
    ring
  · intro s t hs hst ht i
    fin_cases i
    · simpa only [acquisitionDiagonal,Fin.mk_zero,ite_true] using
        training_kernel_bound hs hst
    · norm_num [acquisitionDiagonal]
  · intro t ht
    positivity
  · rw [intervalIntegral.integral_const_mul]
    have hi : (∫ t in (0:ℝ)..H,k t) ≤ residualTail x r W := by
      dsimp only [k]
      rw [intervalIntegral.integral_comp_add_left
        (fun t ↦ |residualC x r t|+|residualX x t-residualC x r t|) W]
      simp only [add_zero]
      exact residual_L1 hx hr hW (by linarith)
    linarith
  · intro t ht i
    have hCa := trainingC_bounds ht.1
    have hXa := trainingX_bounds ht.1
    have hCb := residual_bounds hx hxb hr hrb (add_nonneg hW ht.1)
    have hvb (j : Fin 2) : |v t j| ≤ ‖z t‖+B := by
      have he : v t j=z t j+y t j := by dsimp [z]; ring
      rw [he]
      exact (abs_add_le _ _).trans
        (add_le_add (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (z t) j)
          (hyb t ht j))
    have hh := twoContentDefect_bound (Ca:=trainingC t) (Cpa:=trainingX t-trainingC t)
      (Cb:=residualC x r (W+t))
      (Cpb:=residualX x (W+t)-residualC x r (W+t)) (K:=K) (V:=‖z t‖+B) (v t)
      (by rw [abs_of_nonneg hCa.1]; linarith)
      (abs_le.mpr ⟨by linarith,by linarith⟩)
      (by rw [abs_of_nonneg hCb.2.2.1]; linarith [hCb.2.2.2]) hK
      (add_nonneg (norm_nonneg _) hB) hvb i
    dsimp only [d,k] at hh ⊢
    convert hh using 1; ring

end
end MindFormal.ReceiptTiming
