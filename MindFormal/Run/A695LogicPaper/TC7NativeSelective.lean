import MindFormal.Run.A695LogicPaper.TC7SelectiveQuench

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- A receiver is charged only its own external drive. Other receivers'
instruction loads remain in their rows, not in this row's input budget. -/
theorem native_quench_row_box (G : PhysicalGlobalData 6 1 Unit Unit) (i : Fin 6)
    {H M m b E : ℝ} (hH : H∈Icc (0 : ℝ) 2) (hM : 0 ≤ M)
    (hm : m∈Icc (0 : ℝ) (1/1000000)) (hb : 0 ≤ b) (hE : 0 ≤ E)
    (hstart : ∀ j,|mindRelation (G.state 0) i j| ≤ M)
    (hnoise : ∀ t∈Icc (0 : ℝ) H,∀ j,|G.driver t.toNNReal (.inl (i,j))| ≤ b)
    (hβ : G.data.β=(1/2 : ℝ)) (hgain : ∀ t,actualGain G t=m)
    (hpresence : ∀ j t,actualPresence G j t=mindTrace (G.state t) j ())
    (hx : ∀ t∈Icc (0 : ℝ) H,∀ k,G.x t k ≤ 2)
    (hr : ∀ t∈Icc (0 : ℝ) H,∀ j,mindTrace (G.state t) j () ≤ 2)
    (he : ∀ t∈Icc (0 : ℝ) H,
      |G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i)| ≤ E) :
    ∀ t∈Icc (0 : ℝ) H,∀ j,
      |mindRelation (G.state t) i j| ≤ quenchMatrixCap m M b E := by
  intro t ht j
  have h := native_half_row_envelope G i () hH.1 hM hm.1 hE hb hstart hnoise
    hβ hgain hpresence hx hr he t ht j
  have hp : Real.exp (13*m*t) ≤ 3 := by
    apply (Real.exp_le_exp.mpr (show 13*m*t ≤ 1 by
      nlinarith [ht.1,ht.2,hH.2,hm.1,hm.2])).trans
    exact Real.exp_one_lt_three.le
  have hA : 0 ≤ M+b+m*(E+2)*H := by positivity [hH.1,hm.1]
  have hbnd : M+b+m*(E+2)*H ≤ M+b+2*(m*(E+2)) := by
    nlinarith [mul_nonneg (by positivity [hm.1] : 0 ≤ m*(E+2))
      (sub_nonneg.mpr hH.2)]
  apply h.trans
  unfold quenchMatrixCap
  exact (mul_le_mul_of_nonneg_left hp hA).trans (by nlinarith)

/-- An arbitrarily precise finite cue instruction follows from the full
native row enclosures and complete pool, retaining its own large write
budget and every rival receiver's separate smaller input budget. -/
theorem native_selective_quench (G : PhysicalGlobalData 6 1 Unit Unit)
    (control : Fin 6) {H p M m b Q E d R ε η : ℝ}
    (hH : H∈Icc (0 : ℝ) 2) (hp : 0 ≤ p) (hM : 0 ≤ M)
    (hm : m∈Icc (0 : ℝ) (1/1000000)) (hb : b∈Icc (0 : ℝ) (1/2))
    (hQ : 0 ≤ Q) (hE : 0 ≤ E) (hd : 0 ≤ d) (hR : 0 ≤ R)
    (hε : 0<ε) (hη : η∈Icc (0 : ℝ) (1/100))
    (hstartx : ∀ i,mindActivity (G.state 0) i ≤ 1)
    (hstartr : ∀ i,mindTrace (G.state 0) i () ≤ 2)
    (hstartW : ∀ i j,|mindRelation (G.state 0) i j| ≤ M)
    (hnoise : ∀ t∈Icc (0 : ℝ) H,∀ c,|G.driver t.toNNReal c| ≤ b)
    (hrate : 0<G.data.rate ()) (hβ : G.data.β=(1/2 : ℝ))
    (hgain : ∀ t,actualGain G t=m)
    (hpresence : ∀ j t,actualPresence G j t=mindTrace (G.state t) j ())
    (hσ : G.data.activity.σ=1) (hg : G.data.activity.g=(1/100 : ℝ))
    (htransform : G.data.transform.ψ=fun z ↦ ε*max z 0)
    (hresidue : ∀ t∈Icc (0 : ℝ) H,∀ i,|G.data.residue (mindTrace (G.state t) i)| ≤ R)
    (heall : ∀ t∈Icc (0 : ℝ) H,∀ i,
      |G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i)| ≤ Q+d)
    (heother : ∀ t∈Icc (0 : ℝ) H,∀ i,i≠control →
      |G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i)| ≤ E)
    (hcontrol : ∀ t∈Icc p H,
      Q ≤ G.data.drive (G.input t control) (G.pulse t control)
        (mindValue (G.state t) control))
    (hrival : ∀ t∈Icc p H,∀ i,i≠control →
      G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i) ≤ d)
    (hpaid : 1+6*ε*(d+R+12*quenchMatrixCap m M b E) ≤
      η*ε*(Q-R-12*quenchMatrixCap m M b (Q+d))) :
    ∀ t∈Icc p H,1-(1/100 : ℝ)-η ≤ G.target control t ∧
      ∀ i,i≠control → G.target i t=0 := by
  obtain ⟨hx,hr,hW⟩ := native_quench_matrix_box G hH hM hm hb (add_nonneg hQ hd)
    hstartx hstartr hstartW hnoise hrate hβ hgain hpresence heall
  have hWr (i : Fin 6) (hi : i≠control) := native_quench_row_box G i hH hM hm hb.1 hE
    (hstartW i) (fun t ht j ↦ hnoise t ht (.inl (i,j))) hβ hgain hpresence hx hr
    (fun t ht ↦ heother t ht i hi)
  have hMc := quenchMatrixCap_nonneg hm.1 hM hb.1 (add_nonneg hQ hd)
  have hMr := quenchMatrixCap_nonneg hm.1 hM hb.1 hE
  intro t ht
  have ht' : t∈Icc (0 : ℝ) H := ⟨hp.trans ht.1,ht.2⟩
  have hS : (∑ j,G.x t j) ≤ (12 : ℝ) := calc
    _ ≤ ∑ _ : Fin 6,(2 : ℝ) := Finset.sum_le_sum (fun j _ ↦ hx t ht' j)
    _ = _ := by norm_num
  have h := selective_quench (G.W t) (G.x t)
    (fun i ↦ G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i))
    (fun i ↦ G.data.residue (mindTrace (G.state t) i)) control
    (σ:=1) (g:=1/100) (ε:=ε) (η:=η) (Q:=Q) (R:=R) (d:=d)
    (Mc:=quenchMatrixCap m M b (Q+d)) (Mr:=quenchMatrixCap m M b E) (S:=12)
    (by norm_num) hε hη.1 hη.2 hMc hMr (hW t ht' control)
    (fun i hi j ↦ hWr i hi t ht' j) (G.realPath t).property.1 hS (hcontrol t ht)
    (abs_le.mp (hresidue t ht' control)).1
    (fun i hi ↦ by linarith [hrival t ht i hi,(abs_le.mp (hresidue t ht' i)).2])
    (by positivity) (by
      simpa only [Fintype.card_fin,Nat.cast_ofNat,mul_comm,mul_left_comm,mul_assoc] using hpaid)
  constructor
  · unfold PhysicalGlobalData.target assembledInputs
    rw [hσ,hg,htransform]
    exact h.1
  · intro i hi
    unfold PhysicalGlobalData.target assembledInputs
    rw [hσ,hg,htransform]
    exact h.2 i hi

end
end MindFormal.A695LogicPaper.TC7
