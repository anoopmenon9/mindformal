import MindFormal.Example.A695LearningValue.LearningMixedLeading
import MindFormal.Example.A695LearningValue.LearningCoefficientBound

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried A595Carried.Omission
open scoped NNReal BigOperators

variable {N : ℕ} (P : Parameters) (D : Display N) (s : Sources N → ℝ)
  (hs : ∀ j, 0 < s j) {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Sources N)) (hB : CompletedEquationGround B) (H : ℝ≥0) (z : Ω)

local notation "G" => (StateExperiment.supportHistory (mixedExperiment P D s hs B hB H) z)

variable {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1 / 2)
  (hnoise : ∀ t ∈ Icc (0 : ℝ) H, ∀ i : Fin N,
    |((mixedExperiment P D s hs B hB H).supportHistory z).driver t.toNNReal
      (.inr (.inl i))| ≤ b)
  (hg : (mixedExperiment P D s hs B hB H).own.data.toPhysicalNoiseData.Good z)

include hb hnoise hg

theorem mixed_blank_target {t K Y : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (hK : 0 ≤ K)
    (hu : D.input t = 0) (hx : ∀ i, mindActivity ((G).state t) i ≤ Y)
    (hw : ∀ i j, |mindRelation ((G).state t) i j| ≤ K) (i : Fin N) :
    (G).target i t ≤ N*K*Y := by
  have hx0 (j : Fin N) : 0 ≤ mindActivity ((G).state t) j := ((G).realPath t).property.1 j
  have hY : 0 ≤ Y := (hx0 i).trans (hx i)
  have hp := neutral_prediction_bound ((G).state t) hK hY
    (fun j ↦ by rw [abs_of_nonneg (hx0 j)]; exact hx j) hw i
  let J := neutralInputs (D.input t) ((G).state t)
  have hJ : ∀ j, 0 ≤ J j := neutral_inputs_nonnegative _ _
  have hi : J i ≤ N*K*Y := by
    dsimp [J,neutralInputs]
    rw [hu]
    simp only [Pi.zero_apply,zero_add]
    exact max_le ((le_abs_self _).trans hp) (by positivity)
  have hpool : 1 ≤ pool 1 J := by
    unfold pool
    linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) ↦ hJ j)]
  rw [mixed_target P D s hs B hB H z hb hnoise hg ht]
  change max (J i/pool 1 J-P.m^2) 0 ≤ N*K*Y
  apply max_le
  · have hd := div_le_self (hJ i) hpool
    nlinarith [sq_nonneg P.m]
  · positivity

include hb0

/-- During the blank, recurrent targets are retained as feedback. Its
finite bound derives from the full bank and original activity innovations. -/
theorem mixed_blank_decay {a t K : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htH : t ≤ H)
    (hK : 0 ≤ K) (hNK : N * K < 1) (hu : ∀ u ∈ Ioc a t, D.input u = 0)
    (hw : ∀ u ∈ Ioc a t, ∀ i j, |mindRelation ((G).state u) i j| ≤ K) :
    ∀ i, mindActivity ((G).state t) i ≤
      2*Real.exp (-(1-N*K)*(t-a))+8*b/(1-N*K) := by
  have hstart := (mixed_caps P D s hs B hB H z hb hnoise ⟨ha,hat.trans htH⟩).1
  have hn (u : ℝ) (hu' : u ∈ Icc a t) (i : Fin N) :
      |(G).driver u.toNNReal (.inr (.inl i))-
        (G).driver a.toNNReal (.inr (.inl i))| ≤ 2*b := by
    exact ((abs_sub _ _).trans (add_le_add
      (hnoise u ⟨ha.trans hu'.1,hu'.2.trans htH⟩ i)
      (hnoise a ⟨ha,hat.trans htH⟩ i))).trans (by ring_nf; rfl)
  have hh := activity_feedback_blank (G) ha hat (X := 2) (k := N*K) (c := 0)
    (b := 2*b) (by norm_num) (by positivity) hNK le_rfl (by positivity)
    (fun i ↦ (hstart i).2) hn (fun u hu' Y hY i ↦ by
      simpa only [add_zero] using mixed_blank_target P D s hs B hB H z hb hnoise hg
        ⟨ha.trans hu'.1.le,hu'.2.trans htH⟩ hK (hu u hu') hY (hw u hu') i)
  have hν : (G).data.activity.ν=1 := by rw [mixed_data]; rfl
  rw [hν] at hh
  simpa only [neg_mul,one_mul,zero_add,show (4 : ℝ)*(2*b)=8*b by ring] using hh

end
end MindFormal.A695LearningValue.LearningLeading
