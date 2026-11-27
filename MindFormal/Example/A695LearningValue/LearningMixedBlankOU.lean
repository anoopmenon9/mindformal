import MindFormal.Example.A695LearningValue.LearningMixedScaled
import MindFormal.Run.A695LearningValue.NativeOUComparison

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried A595Carried.Omission
open scoped NNReal

variable {N : ℕ} (P : Parameters) (D : Display N) (s : Sources N → ℝ)
  (hs : ∀ j, 0 < s j) {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Sources N)) (hB : CompletedEquationGround B) (H : ℝ≥0) (z : Ω)

local notation "G" => (StateExperiment.supportHistory (mixedExperiment P D s hs B hB H) z)

variable {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1 / 2)
  (hnoise : ∀ t ∈ Icc (0 : ℝ) H, ∀ i : Fin N,
    |((mixedExperiment P D s hs B hB H).supportHistory z).driver t.toNNReal
      (.inr (.inl i))| ≤ b)
  (hg : (mixedExperiment P D s hs B hB H).own.data.toPhysicalNoiseData.Good z)

include hb0 hb hnoise hg

/-- The first portion of a blank gives a common uniform activity bound
on every later point; recurrent feedback and original noise are retained. -/
theorem mixed_blank_late_activity {a c t K : ℝ}
    (ha : 0 ≤ a) (hac : a ≤ c) (hct : c ≤ t) (htH : t ≤ H)
    (hK : 0 ≤ K) (hNK : N * K ≤ 1 / 2)
    (hu : ∀ u ∈ Ioc a t, D.input u = 0)
    (hw : ∀ u ∈ Ioc a t, ∀ i j, |mindRelation ((G).state u) i j| ≤ K)
    (i : Fin N) :
    mindActivity ((G).state t) i ≤ 2*Real.exp (-(c-a)/2)+16*b := by
  have hden : 0 < 1-N*K := by linarith
  have hd := mixed_blank_decay P D s hs B hB H z hb0 hb hnoise hg ha (hac.trans hct)
    htH hK (by linarith) hu hw i
  have he : Real.exp (-(1-N*K)*(t-a)) ≤ Real.exp (-(c-a)/2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show 0 ≤ 1/2-N*K by linarith) (sub_nonneg.mpr (hac.trans hct))]
  have hf : 8*b/(1-N*K) ≤ 16*b := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  exact hd.trans (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) hf)

/-- The later part of the same native blank is coupled to zero-target OU
using its original row, with a vanishing recurrent-target and start bill. -/
theorem mixed_blank_ou {a c K : ℝ} (ha : 0 ≤ a) (hac : a < c)
    (L : ℝ≥0) (hcH : c + (L : ℝ) ≤ H) (hK : 0 ≤ K) (hNK : N * K ≤ 1 / 2)
    (hu : ∀ u ∈ Ioc a (c + L), D.input u = 0)
    (hw : ∀ u ∈ Ioc a (c + L), ∀ i j, |mindRelation ((G).state u) i j| ≤ K)
    (i : Fin N) (γ : ℝ) (w : C(Icc (0 : ℝ≥0) L, ℝ))
    (hrow : ∀ t : HorizonTime (L : ℝ),
      (G).driver (c+t : ℝ).toNNReal (.inr (.inl i))-
        (G).driver c.toNNReal (.inr (.inl i))=
        γ*(w (realTime L t)-w ⟨0,bot_le,bot_le⟩))
    (t : HorizonTime (L : ℝ)) :
    |mindActivity ((G).state (c+t)) i-centeredOU L 0 γ 0 w t| ≤
      (N*K+Real.exp (-(t : ℝ)))*(2*Real.exp (-(c-a)/2)+16*b) := by
  let U := 2*Real.exp (-(c-a)/2)+16*b
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hc : 0 ≤ c := ha.trans hac.le
  have hx (u : ℝ) (hu' : u ∈ Icc c (c+L)) (j : Fin N) :
      mindActivity ((G).state u) j ≤ U :=
    mixed_blank_late_activity P D s hs B hB H z hb0 hb hnoise hg ha hac.le hu'.1
      (hu'.2.trans hcH) hK hNK
      (fun v hv ↦ hu v ⟨hv.1,hv.2.trans hu'.2⟩)
      (fun v hv ↦ hw v ⟨hv.1,hv.2.trans hu'.2⟩) j
  have hν : (G).data.activity.ν=1 := by rw [mixed_data]; rfl
  have he := activity_window_ou_comparison (G) i hc L γ w hν hrow
    (c := N*K*U) (by positivity) (fun u ↦ by
      apply mixed_blank_target P D s hs B hB H z hb hnoise hg
        ⟨by linarith [u.property.1],by linarith [u.property.2]⟩ hK
        (hu (c+u) ⟨by linarith [u.property.1],by linarith [u.property.2]⟩)
      · exact fun j ↦ hx (c+u) ⟨by linarith [u.property.1],by linarith [u.property.2]⟩ j
      · exact hw (c+u) ⟨by linarith [u.property.1],by linarith [u.property.2]⟩) t
  have hs0 := hx c ⟨le_rfl,le_add_of_nonneg_right L.coe_nonneg⟩ i
  calc
    _ ≤ N*K*U+Real.exp (-(t : ℝ))*mindActivity ((G).state c) i := he
    _ ≤ N*K*U+Real.exp (-(t : ℝ))*U :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hs0 (Real.exp_pos _).le)
    _ = _ := by dsimp only [U]; ring

end
end MindFormal.A695LearningValue.LearningLeading
