import MindFormal.Example.A695LearningValue.LearningProbeTarget

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried A595Carried.Omission
open scoped NNReal

variable (P : Parameters) (D : Display 2) (s : Sources 2 → ℝ)
  (hs : ∀ j, 0 < s j) {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Sources 2)) (hB : CompletedEquationGround B) (H : ℝ≥0) (z : Ω)
  {a d L b K w : ℝ}

local notation "Q" => probeDisplay D (a+d)
local notation "G" => (StateExperiment.supportHistory (mixedExperiment P Q s hs B hB H) z)

/-- The learned link remains close to its complete training coefficient
through the finite blank and the actual probe. The bound retains the original
structural innovation and the probe's binding writes. -/
theorem mixed_probe_link (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hH : a + d + L ≤ H) (hb0 : 0 ≤ b) (hb : b < 1 / 2) (hK : 0 ≤ K)
    (hblank : ∀ u ∈ Ioo a (a + d), D.input u = 0)
    (hnoise : ∀ u ∈ Icc (0 : ℝ) H, ∀ i : Fin 2,
      |(G).driver u.toNNReal (.inr (.inl i))| ≤ b)
    (hg : (mixedExperiment P Q s hs B hB H).own.data.toPhysicalNoiseData.Good z)
    (hw : ∀ u ∈ Icc (0 : ℝ) H, ∀ i j, |mindRelation ((G).state u) i j| ≤ K)
    (hwn : ∀ u ∈ Icc (0 : ℝ) H, |(G).driver u.toNNReal (.inl (1,0))| ≤ w)
    (t : HorizonTime L) :
    |mindRelation ((G).state (a+d+t)) 1 0-P.m*fullCoefficient P D 1 0 a| ≤
      probeLinkBill P K b w d L H := by
  have ht : a+d+(t : ℝ) ∈ Icc (0 : ℝ) H :=
    ⟨by linarith [t.property.1],by linarith [t.property.2]⟩
  have hpast : ∀ u ∈ Icc 0 (a+d+(t : ℝ)), ∀ i j,
      |mindRelation ((G).state u) i j| ≤ K :=
    fun u hu ↦ hw u ⟨hu.1,hu.2.trans ht.2⟩
  have hl := mixed_relation_error P Q s hs B hB H z hb0 hb hnoise hg ht hK hpast 1 0
    (hwn _ ht)
  norm_num only [Nat.cast_ofNat] at hl
  have hc := probe_coefficient_error P D ha hd t.property.1 hblank
  have hscale : |P.m*coefficient P Q 1 0 (a+d+t)-P.m*fullCoefficient P D 1 0 a| ≤
      P.m*((d+2)*Real.exp (-2*d)+L*Real.exp (-d)) := by
    rw [← mul_sub,abs_mul,abs_of_pos P.m_pos]
    apply mul_le_mul_of_nonneg_left _ P.m_pos.le
    exact hc.trans (by nlinarith [Real.exp_pos (-d),t.property.2])
  have hcoef : 0 ≤ P.m*(3*(8*K+P.m^2+2*b)+10*K) := by
    have hm := P.m_pos.le
    positivity
  have hh := (abs_sub_le _ (P.m*coefficient P Q 1 0 (a+d+t)) _).trans
    (add_le_add hl hscale)
  exact hh.trans (by
    dsimp only [probeLinkBill]
    nlinarith [mul_le_mul_of_nonneg_left ht.2 hcoef])

end
end MindFormal.A695LearningValue.LearningLeading
