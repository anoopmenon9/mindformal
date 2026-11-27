import MindFormal.Run.A695LogicPaper.TC7QuenchTarget
import MindFormal.Run.A695LogicPaper.TC7StateBox
import Mathlib.Analysis.Complex.ExponentialBounds

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- A finite event enclosure, not a physical upper regulator. -/
def quenchMatrixCap (m M b E : ℝ) : ℝ := 3*(M+b+2*(m*(E+2)))

theorem quenchMatrixCap_nonneg {m M b E : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M) (hb : 0 ≤ b) (hE : 0 ≤ E) :
    0 ≤ quenchMatrixCap m M b E := by unfold quenchMatrixCap; positivity

/-- The complete original rows stay in a box whose leading dependence on
the instruction is proportional to the small positive gain. -/
theorem native_quench_matrix_box (G : PhysicalGlobalData 6 1 Unit Unit)
    {H M m b E : ℝ} (hH : H∈Icc (0 : ℝ) 2) (hM : 0 ≤ M)
    (hm : m∈Icc (0 : ℝ) (1/1000000))
    (hb : b∈Icc (0 : ℝ) (1/2)) (hE : 0 ≤ E)
    (hstartx : ∀ i,mindActivity (G.state 0) i ≤ 1)
    (hstartr : ∀ i,mindTrace (G.state 0) i () ≤ 2)
    (hstartW : ∀ i j,|mindRelation (G.state 0) i j| ≤ M)
    (hnoise : ∀ t∈Icc (0 : ℝ) H,∀ c,|G.driver t.toNNReal c| ≤ b)
    (hrate : 0<G.data.rate ()) (hβ : G.data.β=(1/2:ℝ))
    (hgain : ∀ t,actualGain G t=m)
    (hpresence : ∀ j t,actualPresence G j t=mindTrace (G.state t) j ())
    (he : ∀ t∈Icc (0 : ℝ) H,∀ i,
      |G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i)| ≤ E) :
    (∀ t∈Icc (0 : ℝ) H,∀ i,mindActivity (G.state t) i ≤ 2) ∧
    (∀ t∈Icc (0 : ℝ) H,∀ i,mindTrace (G.state t) i () ≤ 2) ∧
    ∀ t∈Icc (0 : ℝ) H,∀ i j,
      |mindRelation (G.state t) i j| ≤ quenchMatrixCap m M b E := by
  have hx := native_activity_box G hb.1 hb.2 hstartx
    (fun t ht i ↦ hnoise t ht (.inr (.inl i)))
  have hr := native_trace_box G (fun _ ↦ hrate) (fun i _ ↦ hstartr i) hx
  refine ⟨hx,fun t ht i ↦ hr t ht i (),?_⟩
  intro t ht i j
  have h := native_half_row_envelope G i () hH.1 hM hm.1 hE hb.1
    (hstartW i) (fun t ht j ↦ hnoise t ht (.inl (i,j))) hβ hgain hpresence hx
    (fun t ht j ↦ hr t ht j ()) (fun t ht ↦ he t ht i) t ht j
  have hp : Real.exp (13*m*t) ≤ 3 := by
    apply (Real.exp_le_exp.mpr (show 13*m*t ≤ 1 by nlinarith [ht.1,ht.2,hH.2,hm.1,hm.2])).trans
    exact Real.exp_one_lt_three.le
  have hA : 0 ≤ M+b+m*(E+2)*H := by positivity [hH.1,hb.1,hm.1]
  have hbnd : M+b+m*(E+2)*H ≤ M+b+2*(m*(E+2)) := by
    nlinarith [mul_nonneg (by positivity [hm.1] : 0 ≤ m*(E+2))
      (sub_nonneg.mpr hH.2)]
  apply h.trans
  unfold quenchMatrixCap
  calc
    _ ≤ (M+b+m*(E+2)*H)*3 :=
      mul_le_mul_of_nonneg_left hp hA
    _ ≤ _ := by nlinarith

/-- A single finite instruction dominates the complete pool throughout a
horizon of length at most two. The inequality accounts for its own writes. -/
theorem finite_quench_load {m M b d R : ℝ}
    (hm : m∈Icc (0 : ℝ) (1/1000000))
    (hM : 0 ≤ M) (hb : 0 ≤ b) (hd : 0 ≤ d) (hR : 0 ≤ R) :
    let Q := 10000*(R+M+b+d+1)
    let K := quenchMatrixCap m M b (Q+d)
    d+R+K*12 ≤ (1/100:ℝ)*(Q-R-K*12) := by
  dsimp only
  have hp := mul_le_mul_of_nonneg_right hm.2
    (show 0 ≤ 10000*(R+M+b+d+1)+d+2 by positivity)
  unfold quenchMatrixCap
  nlinarith

/-- Native quiet targets are derived from the primitive instruction,
initial state, complete coefficient bounds and original innovation event.
No desired activity, held pulse, winner or reset is a premise. -/
theorem native_quench_targets (G : PhysicalGlobalData 6 1 Unit Unit)
    {H p M m b d R ε : ℝ} (hH : H∈Icc (0 : ℝ) 2) (hp : 0 ≤ p)
    (hM : 0 ≤ M) (hm : m∈Icc (0 : ℝ) (1/1000000))
    (hb : b∈Icc (0 : ℝ) (1/2)) (hd : 0 ≤ d) (hR : 0 ≤ R)
    (hε : 0<ε) (control : Fin 6)
    (hstartx : ∀ i,mindActivity (G.state 0) i ≤ 1)
    (hstartr : ∀ i,mindTrace (G.state 0) i () ≤ 2)
    (hstartW : ∀ i j,|mindRelation (G.state 0) i j| ≤ M)
    (hnoise : ∀ t∈Icc (0 : ℝ) H,∀ c,|G.driver t.toNNReal c| ≤ b)
    (hrate : 0<G.data.rate ()) (hβ : G.data.β=(1/2:ℝ))
    (hgain : ∀ t,actualGain G t=m)
    (hpresence : ∀ j t,actualPresence G j t=mindTrace (G.state t) j ())
    (hσ : G.data.activity.σ=1) (hg : G.data.activity.g=(1/100:ℝ))
    (htransform : G.data.transform.ψ=fun z ↦ ε*max z 0)
    (hresidue : ∀ t∈Icc (0 : ℝ) H,∀ i,|G.data.residue (mindTrace (G.state t) i)| ≤ R)
    (he : ∀ t∈Icc (0 : ℝ) H,∀ i,
      |G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i)| ≤
        10000*(R+M+b+d+1)+d)
    (hcontrol : ∀ t∈Icc p H,
      10000*(R+M+b+d+1) ≤ G.data.drive (G.input t control) (G.pulse t control)
        (mindValue (G.state t) control))
    (hrival : ∀ t∈Icc p H,∀ i,i≠control →
      G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i) ≤ d) :
    ∀ t∈Icc p H,∀ i,i≠control → G.target i t=0 := by
  let Q := 10000*(R+M+b+d+1)
  let K := quenchMatrixCap m M b (Q+d)
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity [hb.1]
  obtain ⟨hx,_,hW⟩ := native_quench_matrix_box G hH hM hm hb (add_nonneg hQ hd)
    hstartx hstartr hstartW hnoise hrate hβ hgain hpresence he
  have hK : 0 ≤ K := quenchMatrixCap_nonneg hm.1 hM hb.1 (add_nonneg hQ hd)
  intro t ht i hi
  have ht' : t∈Icc (0 : ℝ) H := ⟨hp.trans ht.1,ht.2⟩
  have hS : ∑ j,G.x t j ≤ (12:ℝ) := calc
    _ ≤ ∑ _ : Fin 6,(2:ℝ) := Finset.sum_le_sum fun j _ ↦ hx t ht' j
    _ = _ := by norm_num
  have h := scaled_quench (mindRelation (G.state t)) (G.x t)
    (fun j ↦ G.data.drive (G.input t j) (G.pulse t j) (mindValue (G.state t) j))
    (fun j ↦ G.data.residue (mindTrace (G.state t) j)) control i
    (σ:=1) (g:=1/100) (ε:=ε) (M:=K) (S:=12) (E:=d) (R:=R) (Q:=Q)
    (by norm_num) (by norm_num) hε hK (hW t ht') (G.realPath t).property.1 hS
    (hcontrol t ht) (abs_le.mp (hresidue t ht' control)).1
    (hrival t ht i hi) (abs_le.mp (hresidue t ht' i)).2 (by positivity)
    (finite_quench_load hm hM hb.1 hd hR)
  unfold PhysicalGlobalData.target assembledInputs
  rw [hσ,hg,htransform]
  exact h

end
end MindFormal.A695LogicPaper.TC7
