import MindFormal.Example.ReceiptTiming.AcquiredValues

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A617Market.Acquired
noncomputable section
open Set MeasureTheory Filter MindFormal.ReceiptTiming
open scoped Topology

theorem finite_a_training_two {δ : ℝ} (hδ : 0<δ) :
    ∃ na : ℕ, 0<na ∧
      |trainingX ((10:ℝ)*na)-2/5|<δ ∧
      |trainingC ((10:ℝ)*na)-2/5|<δ ∧
      |trainingValue 1 (4/5) ((10:ℝ)*na)-2|<δ := by
  have hv : Tendsto (trainingValue 1 (4/5)) atTop (𝓝 2) := by
    convert trainingValue_limit (by norm_num : (0:ℝ)<1) (4/5) using 1; norm_num
  obtain ⟨n,hn,h⟩ := exists_ten_multiple
    (((Metric.tendsto_nhds.mp training_limits.1) δ hδ).and
      (((Metric.tendsto_nhds.mp training_limits.2) δ hδ).and
        ((Metric.tendsto_nhds.mp hv) δ hδ)))
  exact ⟨n,hn,by simpa only [Real.dist_eq] using h⟩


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
      ∃ v : ℝ → Fin 2 → ℝ,Continuous v ∧ v 0=acquisitionReference (4/5) bank 0 ∧
        (∀ t ∈ Ioo 0 A,∀ i,HasDerivAt (fun t ↦ v t i)
          (matrixApply (acquisitionMatrix x r W t) (v t) i+
            acquisitionForcing x r W (4/5) t i) t) ∧
        |v A 0-2| < e ∧ |v A 1-1| < e ∧
        |trainingX A-2/5| < e ∧ |trainingC A-2/5| < e ∧
        (∀ t : ℝ,0 ≤ t → |residualX x (W+t)| < e ∧
          |residualC x r (W+t)| < e) ∧
        (∀ t ∈ Icc 0 A,|v t 1-1| < e) := by
  obtain ⟨Ba,hBa,htrain⟩ := trainingValue_uniform 1 (4/5) (by norm_num)
  let Bv := max Ba 2
  have hBv : 0 ≤ Bv := (by norm_num : (0:ℝ) ≤ 2).trans (le_max_right _ _)
  let M := 2*Real.exp (4/25)
  obtain ⟨δ,hδ,hδ1,hδe,hpert⟩ := choose_acquisition_allowance
    (M:=M) (C:=Bv+((4/5:ℝ)/2)) he
    (by dsimp [M]; positivity) (by linarith)
  obtain ⟨nb,nw,hnb,hnw,hb,hxW,hrW,htail,hL1⟩ := finite_b_acquisition hδ
  obtain ⟨na,hna,hax,har,hav⟩ := finite_a_training_two (by positivity : 0 < e/4)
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
      |acquisitionReference (4/5) bank t i| ≤ Bv := by
    unfold acquisitionReference
    split_ifs
    · exact (htrain t ht.1).trans (le_max_left _ _)
    · exact hbank
  obtain ⟨v,hvc,hv0,hvd⟩ := acquisition_system_exists hA x r W (4/5) bank
  have hclose := acquisition_coupled_bound hA (trainingX_bounds hB).1
    (trainingX_bounds hB).2 (trainingC_bounds hB).1 (trainingC_bounds hB).2 hW
    (by norm_num : (0:ℝ) ≤ 4/5) hBv hδ.le hyb htail.le v hvc hv0 hvd
  have herr (t : ℝ) (ht : t ∈ Icc 0 A) (i : Fin 2) :
      |v t i-acquisitionReference (4/5) bank t i| < e/4 := by
    have hh := (norm_le_pi_norm (v t-acquisitionReference (4/5) bank t) i).trans
      (hclose t ht)
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using hh.trans_lt hpert
  refine ⟨nb,nw,na,hnb,hnw,hna,v,hvc,hv0,hvd,?_,?_,by linarith,by linarith,?_,?_⟩
  · have hh := abs_add_le (v A 0-trainingValue 1 (4/5) A)
      (trainingValue 1 (4/5) A-2)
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
end MindFormal.A617Market.Acquired
