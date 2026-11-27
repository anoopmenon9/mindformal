import MindFormal.Example.A630GameLearning.PathBounds
import MindFormal.Tools.A630GameLearning.Normalization

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning.Source
noncomputable section
open Set MeasureTheory CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem native_support_close {epsilon z : ℝ} (he : 0 ≤ epsilon)
    (hz : z ∈ Icc (-(1/10):ℝ) (1/10)) (q : Fin 4→ℝ) (s : State)
    (hq : ∀ i, q i ∈ ({0,1}:Set ℝ)) (hp : PhysicalMindState s)
    (hx : ∀ i, mindActivity s i ≤ 1) (hr : ∀ i, mindTrace s i () ≤ 1)
    (hW : ∀ i j, |mindRelation s i j| ≤ 4*epsilon) (i : Fin 4) :
    |assembledInputs (nativeData epsilon) (heldInput z) q s i-heldInput z i| ≤ 20*epsilon := by
  have hui := heldInput_bounds hz i
  have hu0 : 0 ≤ heldInput z i := le_trans (by norm_num) hui.1
  have hdrive := drive_bounds he hu0 (hq i) (mindValue s i)
  have hdriveabs : |nativeDrive epsilon (heldInput z) q s i-heldInput z i| ≤ 3*epsilon := by
    change |drive epsilon (heldInput z i) (q i) _-heldInput z i| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr hdrive.1)]
    linarith [hdrive.2]
  have hres : |epsilon*mindTrace s i ()| ≤ epsilon := by
    rw [abs_mul,abs_of_nonneg he,abs_of_nonneg (hp.2 i ())]
    nlinarith [hr i]
  have hrel : |∑ j,mindRelation s i j*mindActivity s j| ≤ 16*epsilon := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ j : Fin 4,4*epsilon := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul,abs_of_nonneg (hp.1 j)]
        nlinarith [hW i j,hx j,hp.1 j]
      _ = _ := by simp; ring
  rw [native_inputs]
  have hraw : |nativeDrive epsilon (heldInput z) q s i-epsilon*mindTrace s i ()+
      ∑ j,mindRelation s i j*mindActivity s j-heldInput z i| ≤ 20*epsilon := by
    have heq : nativeDrive epsilon (heldInput z) q s i-epsilon*mindTrace s i ()+
        ∑ j,mindRelation s i j*mindActivity s j-heldInput z i =
        (nativeDrive epsilon (heldInput z) q s i-heldInput z i)-epsilon*mindTrace s i ()+
          ∑ j,mindRelation s i j*mindActivity s j := by ring
    rw [heq]
    have hh0 := abs_sub (nativeDrive epsilon (heldInput z) q s i-heldInput z i) (epsilon*mindTrace s i ())
    exact (abs_add_le _ _).trans (by linarith)
  have hh := abs_max_sub_max_le_abs
    (nativeDrive epsilon (heldInput z) q s i-epsilon*mindTrace s i ()+
      ∑ j,mindRelation s i j*mindActivity s j) (heldInput z i) 0
  rw [max_eq_left hu0] at hh
  exact hh.trans hraw

variable (G : SharpPath 4 2 Unit Unit) {epsilon z : ℝ}
    (he : epsilon ∈ Ioc (0:ℝ) (1/10000000))
    (hz : z ∈ Icc (-(1/10):ℝ) (1/10))
    (hd : G.data = nativeData epsilon) (hs : G.state 0 = start z)
    (hξ : ∀ t ∈ Icc (0:ℝ) 1, ∀ c, |G.driver t.toNNReal c| ≤ epsilon)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, G.input t i ≤ 13/40)
    (hheld : ∀ t ∈ Ioo (0:ℝ) 1, G.input t = heldInput z)

include he hz hd hs hξ hu hheld in
theorem target_enclosure {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (i : Fin 4) :
    |G.target i t-Comparison.presence z i| ≤ 154*epsilon := by
  unfold SharpPath.target
  rw [hd,hheld t ht]
  rw [(native_parameters epsilon).2.1,(native_parameters epsilon).2.2.1]
  change |max (assembledInputs (nativeData epsilon) (heldInput z) (G.pulse t) (G.state t) i /
    ((3/10:ℝ)+∑ j,assembledInputs (nativeData epsilon) (heldInput z) (G.pulse t) (G.state t) j)-1/40) 0 -
      Comparison.presence z i| ≤ 154*epsilon
  apply fraction_target_bound hz he.1.le
    (assembledInputs (nativeData epsilon) (heldInput z) (G.pulse t) (G.state t))
    (fun j ↦ (nativeData epsilon).transform.nonneg _)
  exact native_support_close he.1.le hz (G.pulse t) (G.state t) (G.pulse_mem t)
    (G.physical t) (activity_unit G he hz hd hs hξ ⟨ht.1.le,ht.2.le⟩)
    (fun j ↦ trace_unit G he hz hd hs hξ ⟨ht.1.le,ht.2.le⟩ j ())
    (relation_enclosure G he hz hd hs hξ hu ⟨ht.1.le,ht.2.le⟩)

include he hz hd hs hξ hu hheld in
theorem activity_enclosure {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (i : Fin 4) :
    |mindActivity (G.state t) i-Comparison.presence z i| ≤ 160*epsilon := by
  have he0 := he.1.le
  have hn := G.activity_near_targetConv i (fun s hs ↦ hξ s hs _) t ht
  have hc := convolution_error (p:=Comparison.presence z i) (by positivity : 0 ≤ 154*epsilon)
    ht.1 (G.target i) (G.target_integrable i ht.1)
    (fun s hst ↦ target_enclosure G he hz hd hs hξ hu hheld
      ⟨hst.1,lt_of_lt_of_le hst.2 ht.2⟩ i)
  have hconv : G.targetConv i t = expConv 1 (Comparison.presence z i) (G.target i) t := by
    simp only [SharpPath.targetConv,hd,(native_parameters epsilon).1,hs,start,mindActivity]
  rw [hconv] at hn
  have hh := abs_sub_le (mindActivity (G.state t) i)
    (expConv 1 (Comparison.presence z i) (G.target i) t) (Comparison.presence z i)
  linarith [he.1]

end
end MindFormal.A630GameLearning.Source
