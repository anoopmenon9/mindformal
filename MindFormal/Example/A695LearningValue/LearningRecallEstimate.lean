import MindFormal.Example.A695LearningValue.LearningProbeTarget
import MindFormal.Example.A695LearningValue.LearningMixedBlankOU
import MindFormal.Tools.A695LearningValue.OUScale
import MindFormal.Run.A695LearningValue.NativeRecallComparison

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried A595Carried.Omission
open scoped NNReal

variable (P : Parameters) (D : Display 2) (s : Sources 2 → ℝ)
  (hs : ∀ j, 0 < s j) {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Sources 2)) (hB : CompletedEquationGround B) (H : ℝ≥0) (z : Ω)
  {a d b K w γ : ℝ}

local notation "Q" => probeDisplay D (a+d)
local notation "G" => (StateExperiment.supportHistory (mixedExperiment P Q s hs B hB H) z)

/-- The blank and probe use consecutive windows of the original activity
row. The entering OU coordinate is constructed from the second half of
the blank; the actual carried state and all probe writes are charged. -/
theorem mixed_recall_error (ha : 0 ≤ a) (hd : 0 < d)
    (c R L : ℝ≥0) (hac : a < c) (hcut : (c : ℝ) + R = a + d)
    (hH : a + d + L ≤ H) (hb0 : 0 ≤ b) (hb : b < 1 / 2)
    (hK : 0 ≤ K) (hsmall : 2 * K ≤ 1 / 2)
    (hblank : ∀ u ∈ Ioc a (a + d), D.input u = 0)
    (hnoise : ∀ u ∈ Icc (0 : ℝ) H, ∀ i : Fin 2,
      |((mixedExperiment P (probeDisplay D (a+d)) s hs B hB H).supportHistory z).driver
        u.toNNReal (.inr (.inl i))| ≤ b)
    (hg : (mixedExperiment P (probeDisplay D (a+d)) s hs B hB H).own.data.toPhysicalNoiseData.Good
      z)
    (hw : ∀ u ∈ Icc (0 : ℝ) H, ∀ i j, |mindRelation ((G).state u) i j| ≤ K)
    (hwn : ∀ u ∈ Icc (0 : ℝ) H, |(G).driver u.toNNReal (.inl (1,0))| ≤ w)
    (wb : C(Icc (0 : ℝ≥0) R, ℝ)) (wp : C(Icc (0 : ℝ≥0) L, ℝ))
    (hrowb : ∀ t : HorizonTime (R : ℝ),
      (G).driver ((c : ℝ)+t).toNNReal (.inr (.inl 1))-
        (G).driver c (.inr (.inl 1))=
        (P.m*γ)*(wb (realTime R t)-wb ⟨0,bot_le,bot_le⟩))
    (hrowp : ∀ t : HorizonTime (L : ℝ),
      (G).driver (a+d+t : ℝ).toNNReal (.inr (.inl 1))-
        (G).driver (a+d).toNNReal (.inr (.inl 1))=
        (P.m*γ)*(wp (realTime L t)-wp ⟨0,bot_le,bot_le⟩))
    (t : HorizonTime (L : ℝ)) :
    |mindActivity ((G).state (a+d+t)) 1-
      P.m*centeredOU L (centeredOU R 0 γ 0 wb ⟨R,R.coe_nonneg,le_rfl⟩) γ
        (fullCoefficient P D 1 0 a • recallForcing (L : ℝ)) wp t| ≤
      probeTargetBill P (fullCoefficient P D 1 0 a) K b w d L H+
        (2*K+Real.exp (-(R : ℝ)))*(2*Real.exp (-((c : ℝ)-a)/2)+16*b) := by
  have hcH : (c : ℝ)+R ≤ H := by linarith [L.coe_nonneg]
  have hqb : ∀ u ∈ Ioc a ((c : ℝ)+R),(Q).input u=0 := by
    intro u hu
    rw [probe_before_le D (hu.2.trans_eq hcut)]
    exact hblank u ⟨hu.1,hu.2.trans_eq hcut⟩
  have hbw : ∀ u ∈ Ioc a ((c : ℝ)+R), ∀ i j,
      |mindRelation ((G).state u) i j| ≤ K :=
    fun u hu ↦ hw u ⟨ha.trans hu.1.le,hu.2.trans hcH⟩
  have he := mixed_blank_ou P Q s hs B hB H z hb0 hb hnoise hg ha hac R hcH hK
    (by simpa only [Nat.cast_ofNat] using hsmall) hqb hbw 1 (P.m*γ) wb
    (by simpa only [Real.toNNReal_coe] using hrowb) ⟨R,R.coe_nonneg,le_rfl⟩
  have hbs : centeredOU R 0 (P.m*γ) 0 wb=P.m • centeredOU R 0 γ 0 wb := by
    simpa only [mul_zero,smul_zero] using centeredOU_scale R P.m_pos.le 0 γ 0 wb
  rw [hcut,hbs] at he
  norm_num only [Nat.cast_ofNat,ContinuousMap.smul_apply,smul_eq_mul] at he
  have htarg := mixed_probe_target P D s hs B hB H z ha hd hH hb0 hb hK hblank
    hnoise hg hw hwn
  have hδ : 0 ≤ probeTargetBill P (fullCoefficient P D 1 0 a) K b w d L H :=
    (abs_nonneg _).trans (htarg ⟨0,le_rfl,L.coe_nonneg⟩)
  have hν : (G).data.activity.ν=1 := by rw [mixed_data]; rfl
  have hp := activity_window_recall_comparison (G) 1 (add_nonneg ha hd.le) L
    (P.m*γ) (P.m*fullCoefficient P D 1 0 a) wp hν hrowp hδ htarg
    (a₀ := P.m*centeredOU R 0 γ 0 wb ⟨R,R.coe_nonneg,le_rfl⟩) t
  have hps : centeredOU L
      (P.m*centeredOU R 0 γ 0 wb ⟨R,R.coe_nonneg,le_rfl⟩) (P.m*γ)
      ((P.m*fullCoefficient P D 1 0 a) • recallForcing (L : ℝ)) wp=
      P.m • centeredOU L (centeredOU R 0 γ 0 wb ⟨R,R.coe_nonneg,le_rfl⟩) γ
        (fullCoefficient P D 1 0 a • recallForcing (L : ℝ)) wp := by
    rw [mul_smul]
    exact centeredOU_scale L P.m_pos.le _ γ _ wp
  rw [hps] at hp
  have hexp : Real.exp (-(t : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.property.1)
  exact hp.trans (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans
      (mul_le_of_le_one_left ((abs_nonneg _).trans he) hexp)))

end
end MindFormal.A695LearningValue.LearningLeading
