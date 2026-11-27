import MindFormal.Example.A695LearningValue.LearningProbeFilters
import MindFormal.Example.A695LearningValue.LearningMixedLeading
import MindFormal.Example.A695LearningValue.LearningCoefficientBound
import MindFormal.Example.A695LearningValue.LearningMixedBlank
import MindFormal.Run.A695LearningValue.NeutralProbe

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried A595Carried.Omission
open scoped NNReal

def probeStateBill (P : Parameters) (K b d : ℝ) : ℝ :=
  8*K+P.m^2+2*b+Real.exp (-d)

def probeLinkBill (P : Parameters) (K b w d L H : ℝ) : ℝ :=
  P.m*(3*(8*K+P.m^2+2*b)+10*K)*H+w+
    P.m*((d+2)*Real.exp (-2*d)+L*Real.exp (-d))

def probeTargetBill (P : Parameters) (C K b w d L H : ℝ) : ℝ :=
  2*probeLinkBill P K b w d L H+
    P.m*C*probeStateBill P K b d+2*K*probeStateBill P K b d+4*P.m*C*K+P.m^2

theorem fullCoefficient_nonnegative {N : ℕ} (P : Parameters) (D : Display N)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) : 0 ≤ fullCoefficient P D i j t := by
  unfold fullCoefficient
  have hx := (base_bounds D i ht).1.1
  have hy := (base_bounds D j ht).1.1
  have hr := (base_bounds D j ht).2.1
  have hc := coefficient_nonnegative P D ht i j
  have hβ := P.β_pos.le
  positivity

variable (P : Parameters) (D : Display 2) (s : Sources 2 → ℝ)
  (hs : ∀ j, 0 < s j) {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Sources 2)) (hB : CompletedEquationGround B) (H : ℝ≥0) (z : Ω)
  {a d L b K w : ℝ}

local notation "Q" => probeDisplay D (a+d)
local notation "G" => (StateExperiment.supportHistory (mixedExperiment P Q s hs B hB H) z)

/-- The native probe target is expanded on the original finite run.
The bill includes the whole training and blank, the probe's own binding
write, the carried activity, the target self-link and the full cue pool. -/
theorem mixed_probe_target (ha : 0 ≤ a) (hd : 0 < d)
    (hH : a + d + L ≤ H) (hb0 : 0 ≤ b) (hb : b < 1 / 2) (hK : 0 ≤ K)
    (hblank : ∀ u ∈ Ioc a (a + d), D.input u = 0)
    (hnoise : ∀ u ∈ Icc (0 : ℝ) H, ∀ i : Fin 2,
      |((mixedExperiment P (probeDisplay D (a+d)) s hs B hB H).supportHistory z).driver
        u.toNNReal (.inr (.inl i))| ≤ b)
    (hg : (mixedExperiment P (probeDisplay D (a+d)) s hs B hB H).own.data.toPhysicalNoiseData.Good
      z)
    (hw : ∀ u ∈ Icc (0 : ℝ) H, ∀ i j, |mindRelation ((G).state u) i j| ≤ K)
    (hwn : ∀ u ∈ Icc (0 : ℝ) H, |(G).driver u.toNNReal (.inl (1,0))| ≤ w)
    (t : HorizonTime L) :
    |(G).target 1 (a+d+t)-P.m*fullCoefficient P D 1 0 a*(1-Real.exp (-(t : ℝ)))/4| ≤
      probeTargetBill P (fullCoefficient P D 1 0 a) K b w d L H := by
  have hm := P.m_pos.le
  have ht : a+d+(t : ℝ) ∈ Icc (0 : ℝ) H :=
    ⟨by linarith [t.property.1],by linarith [t.property.2]⟩
  have hpast : ∀ u ∈ Icc 0 (a+d+(t : ℝ)), ∀ i j,
      |mindRelation ((G).state u) i j| ≤ K :=
    fun u hu ↦ hw u ⟨hu.1,hu.2.trans ht.2⟩
  have he (i : Fin 2) := mixed_activity_error P Q s hs B hB H z hb hnoise hg ht hK hpast i
  norm_num only [Nat.cast_ofNat] at he
  have hblank' : ∀ u ∈ Ioo a (a+d), D.input u=0 :=
    fun u hu ↦ hblank u ⟨hu.1,hu.2.le⟩
  have hf := probe_base_bounds D ha hd.le t.property.1 hblank'
  have hcue : |mindActivity ((G).state (a+d+t)) 0-(1-Real.exp (-(t : ℝ)))/2| ≤
      probeStateBill P K b d :=
    (abs_sub_le _ (baseX Q 0 (a+d+t)) _).trans (by
      dsimp only [probeStateBill]
      nlinarith [he 0,hf.1])
  have htarget : mindActivity ((G).state (a+d+t)) 1 ≤ probeStateBill P K b d := by
    have hh := (abs_le.mp (he 1)).2
    dsimp only [probeStateBill]
    nlinarith [hf.2]
  have hl := mixed_relation_error P Q s hs B hB H z hb0 hb hnoise hg ht hK hpast 1 0
    (hwn _ ht)
  norm_num only [Nat.cast_ofNat] at hl
  have hc := probe_coefficient_error P D ha hd.le t.property.1 hblank'
  have hscale : |P.m*coefficient P Q 1 0 (a+d+t)-P.m*fullCoefficient P D 1 0 a| ≤
      P.m*((d+2)*Real.exp (-2*d)+L*Real.exp (-d)) := by
    rw [← mul_sub,abs_mul,abs_of_pos P.m_pos]
    apply mul_le_mul_of_nonneg_left _ P.m_pos.le
    exact hc.trans (by nlinarith [Real.exp_pos (-d),t.property.2])
  have hlink : |mindRelation ((G).state (a+d+t)) 1 0-P.m*fullCoefficient P D 1 0 a| ≤
      probeLinkBill P K b w d L H := by
    have hcoef : 0 ≤ P.m*(3*(8*K+P.m^2+2*b)+10*K) := by positivity
    have hh := (abs_sub_le _ (P.m*coefficient P Q 1 0 (a+d+t)) _).trans
      (add_le_add hl hscale)
    exact hh.trans (by
      dsimp only [probeLinkBill]
      nlinarith [mul_le_mul_of_nonneg_left ht.2 hcoef])
  have hu : 0 ≤ (1-Real.exp (-(t : ℝ)))/2 ∧ (1-Real.exp (-(t : ℝ)))/2 ≤ 1 := by
    have hx := Real.exp_pos (-(t : ℝ))
    have hy := Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.property.1)
    constructor <;> linarith
  have hC := fullCoefficient_nonnegative P D ha 1 0
  have hE : 0 ≤ probeStateBill P K b d := (abs_nonneg _).trans hcue
  have hδ : 0 ≤ probeLinkBill P K b w d L H := (abs_nonneg _).trans hlink
  by_cases ht0 : (t : ℝ)=0
  · have hcut : (Q).input (a+d)=0 := by
      rw [probe_before_le D le_rfl]
      exact hblank _ ⟨by linarith,le_rfl⟩
    have hx (i : Fin 2) : mindActivity ((G).state (a+d)) i ≤
        probeStateBill P K b d := by
      fin_cases i
      · change mindActivity ((G).state (a+d)) 0 ≤ _
        have hh : |mindActivity ((G).state (a+d)) 0| ≤ probeStateBill P K b d := by
          simpa only [ht0,neg_zero,Real.exp_zero,sub_self,zero_div,sub_zero,add_zero]
            using hcue
        exact (le_abs_self _).trans hh
      · change mindActivity ((G).state (a+d)) 1 ≤ _
        simpa only [ht0,add_zero] using htarget
    have hcuth : a+d ∈ Icc (0 : ℝ) H := ⟨by linarith,by linarith [t.property.2]⟩
    have hh := mixed_blank_target P Q s hs B hB H z hb hnoise hg hcuth hK hcut hx
      (hw _ hcuth) 1
    have hnonneg : 0 ≤ (G).target 1 (a+d) := by
      rw [mixed_target P Q s hs B hB H z hb hnoise hg hcuth]
      exact le_max_right _ _
    simp only [ht0,add_zero,neg_zero,Real.exp_zero,sub_self,mul_zero,zero_div,
      sub_zero,abs_of_nonneg hnonneg]
    unfold probeTargetBill
    norm_num only [Nat.cast_ofNat] at hh
    nlinarith [mul_nonneg (mul_nonneg hm hC) hE,
      mul_nonneg (mul_nonneg (mul_nonneg hm hC) hK) (by norm_num : (0 : ℝ) ≤ 4),
      sq_nonneg P.m]
  have hinputs : oneInput (0 : Fin 2) = ![1,0] := by
    funext i
    fin_cases i <;> norm_num [oneInput]
  have hnum := neutral_probe_target ((G).state (a+d+t)) P.m_pos.le
    hC hK (sq_nonneg P.m) hu
    (mixed_caps P Q s hs B hB H z hb hnoise ht).1 hcue htarget (hw _ ht) hlink
  rw [mixed_target P Q s hs B hB H z hb hnoise hg ht,
    probe_after D (by linarith [lt_of_le_of_ne t.property.1 (Ne.symm ht0)]),hinputs]
  have heq : P.m*fullCoefficient P D 1 0 a*(1-Real.exp (-(t : ℝ)))/4=
      P.m*fullCoefficient P D 1 0 a*((1-Real.exp (-(t : ℝ)))/2)/2 := by ring
  rw [heq]
  exact hnum.trans (by
    unfold probeTargetBill
    nlinarith [mul_nonneg hK hE])

end
end MindFormal.A695LearningValue.LearningLeading
