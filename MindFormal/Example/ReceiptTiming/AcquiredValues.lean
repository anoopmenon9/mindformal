import MindFormal.Example.ReceiptTiming.AcquisitionCoupled

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped Topology

theorem residualTail_antitone {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) :
    AntitoneOn (residualTail x r) (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t _ ↦ (residualTail_deriv x r t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (residualTail_deriv x r t).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(residualTail_deriv x r t).deriv]
  have ht0 : 0 ≤ t := interior_subset ht
  apply neg_nonpos.mpr
  unfold residualX residualC
  have he := (Real.exp_pos (-t)).le
  positivity

theorem residual_pointwise_tail {x r W t : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r)
    (hW : 0 ≤ W) (ht : 0 ≤ t) :
    |residualX x (W+t)| ≤ residualTail x r W ∧
      |residualC x r (W+t)| ≤ residualTail x r W := by
  have hle := residualTail_antitone hx hr hW (add_nonneg hW ht) (by linarith : W ≤ W+t)
  have hp := Real.exp_pos (-(W+t))
  have hX : 0 ≤ residualX x (W+t) := by unfold residualX; positivity
  have hC : 0 ≤ residualC x r (W+t) := by unfold residualC; positivity
  rw [abs_of_nonneg hX,abs_of_nonneg hC]
  constructor <;> apply le_trans _ hle <;>
    dsimp [residualX,residualC,residualTail] <;>
    nlinarith [mul_nonneg hx (add_nonneg hW ht)]

/-- The positive perturbation allowance is selected before any training
length. This explicit bound avoids an implicit dependence on the a horizon. -/
theorem choose_acquisition_allowance {e M C : ℝ} (he : 0 < e)
    (hM : 0 < M) (hC : 0 < C) :
    ∃ δ : ℝ,0 < δ ∧ δ ≤ 1 ∧ δ < e/4 ∧
      M*C*δ*Real.exp (M*δ) < e/4 := by
  let δ := min (1/2) (min (e/8) (min (1/M) (e/(8*M*C*Real.exp 1))))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1/2 := min_le_left _ _
  have hδe : δ ≤ e/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hδM : δ ≤ 1/M := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hδC : δ ≤ e/(8*M*C*Real.exp 1) := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hmδ : M*δ ≤ 1 := by
    have hh := (le_div_iff₀ hM).mp hδM
    nlinarith
  have hcoef : M*C*δ ≤ e/(8*Real.exp 1) := by
    have hh := (le_div_iff₀ (by positivity : 0 < 8*M*C*Real.exp 1)).mp hδC
    apply (le_div_iff₀ (by positivity : 0 < 8*Real.exp 1)).mpr
    nlinarith
  have hbound : M*C*δ*Real.exp (M*δ) ≤ e/8 := by
    calc
      _ ≤ (e/(8*Real.exp 1))*Real.exp 1 :=
        mul_le_mul hcoef (Real.exp_le_exp.mpr hmδ) (Real.exp_pos _).le (by positivity)
      _ = e/8 := by field_simp
  exact ⟨δ,hδ,by linarith,by linarith,by linarith⟩

/-- From blank scalar banks, finite b training and finite washout are chosen
before finite a training. The resulting FULL coupled two-content solution
has both required banks and the activities/traces at the chosen endpoint.
The same washout bounds apply throughout every later a block. -/
theorem finite_coupled_acquisition {e : ℝ} (he : 0 < e) :
    ∃ nb nw na : ℕ,0 < nb ∧ 0 < nw ∧ 0 < na ∧
      let B := (10:ℝ)*nb
      let W := (10:ℝ)*nw
      let A := (10:ℝ)*na
      let x := trainingX B
      let r := trainingC B
      let bank := trainingValue 1 trainingReward B*finiteWashMultiplier 1 x r W
      ∃ v : ℝ → Fin 2 → ℝ,Continuous v ∧ v 0=acquisitionReference (8/25) bank 0 ∧
        (∀ t ∈ Ioo 0 A,∀ i,HasDerivAt (fun t ↦ v t i)
          (matrixApply (acquisitionMatrix x r W t) (v t) i+
            acquisitionForcing x r W (8/25) t i) t) ∧
        |v A 0-4/5| < e ∧ |v A 1-1| < e ∧
        |trainingX A-2/5| < e ∧ |trainingC A-2/5| < e ∧
        (∀ t : ℝ,0 ≤ t → |residualX x (W+t)| < e ∧
          |residualC x r (W+t)| < e) ∧
        (∀ t ∈ Icc 0 A,|v t 1-1| < e) := by
  obtain ⟨Ba,hBa,htrain⟩ := trainingValue_uniform 1 (8/25) (by norm_num)
  let Bv := max Ba 2
  have hBv : 0 ≤ Bv := (by norm_num : (0:ℝ) ≤ 2).trans (le_max_right _ _)
  let M := 2*Real.exp (4/25)
  obtain ⟨δ,hδ,hδ1,hδe,hpert⟩ := choose_acquisition_allowance
    (M:=M) (C:=Bv+((8/25:ℝ)/2)) he
    (by dsimp [M]; positivity) (by linarith)
  obtain ⟨nb,nw,hnb,hnw,hb,hxW,hrW,htail,hL1⟩ := finite_b_acquisition hδ
  obtain ⟨na,hna,hax,har,hav⟩ := finite_a_training (by positivity : 0 < e/4)
  let B := (10:ℝ)*nb
  let W := (10:ℝ)*nw
  let A := (10:ℝ)*na
  let x := trainingX B
  let r := trainingC B
  let bank := trainingValue 1 trainingReward B*finiteWashMultiplier 1 x r W
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hbank : |bank| ≤ Bv := by
    have hh := (abs_add_le (bank-1) 1)
    rw [sub_add_cancel] at hh
    have hb' : |bank-1| < δ := hb
    exact (show |bank| ≤ 2 by norm_num at hh; linarith).trans (le_max_right _ _)
  have hyb (t : ℝ) (ht : t ∈ Icc 0 A) (i : Fin 2) :
      |acquisitionReference (8/25) bank t i| ≤ Bv := by
    unfold acquisitionReference
    split_ifs
    · exact (htrain t ht.1).trans (le_max_left _ _)
    · exact hbank
  obtain ⟨v,hvc,hv0,hvd⟩ := acquisition_system_exists hA x r W (8/25) bank
  have hclose := acquisition_coupled_bound hA (trainingX_bounds hB).1
    (trainingX_bounds hB).2 (trainingC_bounds hB).1 (trainingC_bounds hB).2 hW
    (by norm_num : (0:ℝ) ≤ 8/25) hBv hδ.le hyb htail.le v hvc hv0 hvd
  have herr (t : ℝ) (ht : t ∈ Icc 0 A) (i : Fin 2) :
      |v t i-acquisitionReference (8/25) bank t i| < e/4 := by
    have hh := (norm_le_pi_norm (v t-acquisitionReference (8/25) bank t) i).trans
      (hclose t ht)
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using hh.trans_lt hpert
  refine ⟨nb,nw,na,hnb,hnw,hna,v,hvc,hv0,hvd,?_,?_,by linarith,by linarith,?_,?_⟩
  · have hh := abs_add_le (v A 0-trainingValue 1 (8/25) A)
      (trainingValue 1 (8/25) A-4/5)
    rw [sub_add_sub_cancel] at hh
    have hi := herr A ⟨hA,le_rfl⟩ 0
    norm_num only [acquisitionReference,ite_true] at hi
    exact hh.trans_lt (by linarith)
  · have hh := abs_add_le (v A 1-bank) (bank-1)
    rw [sub_add_sub_cancel] at hh
    have hi := herr A ⟨hA,le_rfl⟩ 1
    norm_num [acquisitionReference] at hi
    exact hh.trans_lt (by linarith)
  · intro t ht
    have hh := residual_pointwise_tail (trainingX_bounds hB).1
      (trainingC_bounds hB).1 hW ht
    exact ⟨hh.1.trans_lt (lt_trans htail (by linarith)),
      hh.2.trans_lt (lt_trans htail (by linarith))⟩
  · intro t ht
    have hh := abs_add_le (v t 1-bank) (bank-1)
    rw [sub_add_sub_cancel] at hh
    have hi := herr t ht 1
    norm_num [acquisitionReference] at hi
    exact hh.trans_lt (by linarith)

end
end MindFormal.ReceiptTiming
