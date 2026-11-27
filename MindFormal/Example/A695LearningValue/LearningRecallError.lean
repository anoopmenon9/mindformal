import MindFormal.Example.A695LearningValue.LearningRecallSequence
import MindFormal.Example.A695LearningValue.LearningProbeLink

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology A595Carried A595Carried.Omission
open scoped NNReal

def trainedCoefficient (D : Display 2) (a : ℝ) : ℝ :=
  fullCoefficient (recallParameters 0) D 1 0 a

def sequenceError (a L γ C : ℝ) (n : ℕ) : ℝ :=
  (probeTargetBill (recallParameters n) C (recallK a L n)
    (γ*recallM n*recallRadius a L n) ((recallM n)^3*recallRadius a L n)
    (4*recallStep n) L (recallH a L n)+
    (2*recallK a L n+Real.exp (-(2*recallStep n)))*
      (2*Real.exp (-recallStep n)+16*(γ*recallM n*recallRadius a L n)))/recallM n

def sequenceLinkError (a L γ : ℝ) (n : ℕ) : ℝ :=
  probeLinkBill (recallParameters n) (recallK a L n)
    (γ*recallM n*recallRadius a L n) ((recallM n)^3*recallRadius a L n)
    (4*recallStep n) L (recallH a L n)/recallM n

variable {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Sources 2)) (hB : CompletedEquationGround B)
  (D : Display 2) (a L : ℝ≥0) {γ : ℝ} (hγ : 0 < γ)

set_option maxHeartbeats 800000 in
-- The original-driver fields unfold through the complete native experiment.
/-- The complete native scaled maximum and its consecutive-window OU
comparison differ by a numerical bill outside one priced original-row
excursion. The rows, relation enclosure and quiet native records are derived. -/
theorem sequence_estimates (hblank : ∀ u : ℝ, (a : ℝ) < u → D.input u=0) :
    ∀ᶠ n in atTop, ∀ᵐ z ∂B.μ, z ∉ sequenceBad B hB D a L hγ n →
      |sequenceMaximum B hB D a L hγ n z-
        windowProbeMaximum (mixedSourceGround B) (recallMid a n) (recallLast n) L
          γ (trainedCoefficient D a) (.inr (.inl 1)) z| ≤
        sequenceError a L γ (trainedCoefficient D a) n ∧
      |mindRelation (((mixedExperiment (recallParameters n)
          (probeDisplay D (recallCut a n)) (sequenceLoading γ n)
          (sequenceLoading_pos hγ n) B hB (recallAll a L n)).supportHistory z).state
        (recallCut a n)) 1 0/recallM n-trainedCoefficient D a| ≤
        sequenceLinkError a L γ n := by
  have hb : Tendsto (fun n ↦ γ*recallM n*recallRadius a L n) atTop (𝓝 0) := by
    simpa only [mul_assoc,zero_mul,mul_zero] using (recallM_radius a L).const_mul γ
  have hbe : ∀ᶠ n in atTop, γ*recallM n*recallRadius a L n < 1/2 :=
    (tendsto_order.1 hb).2 _ (by norm_num)
  have hke : ∀ᶠ n in atTop, recallK a L n < 1/10 :=
    (tendsto_order.1 (recallK_tendsto a L)).2 _ (by norm_num)
  filter_upwards [hbe,hke] with n hbn hkn
  let P := recallParameters n
  let Q := probeDisplay D (recallCut a n)
  let s := sequenceLoading γ n
  let hs := sequenceLoading_pos hγ n
  let H := recallAll a L n
  let K := recallK a L n
  let b := γ*recallM n*recallRadius a L n
  let w := (recallM n)^3*recallRadius a L n
  have hm : 0 < recallM n := Real.exp_pos _
  have hKb : 0 ≤ K := by
    dsimp only [K,recallK]
    have hh := (recallH_pos a.coe_nonneg L.coe_nonneg n).le
    have hr := (recallRadius_pos a.coe_nonneg L.coe_nonneg n).le
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm.le) hh)
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hm.le 3)) hr)
  have hb0 : 0 ≤ b := by
    dsimp only [b]
    exact (mul_pos (mul_pos hγ (Real.exp_pos _))
      (recallRadius_pos a.coe_nonneg L.coe_nonneg n)).le
  have hmargin : 8*P.m*(H : ℝ)+w < K := by
    dsimp only [P,K,w]
    rw [show (recallParameters n).m=recallM n from rfl,recallAll_coe]
    unfold recallK
    have hh := mul_pos hm (recallH_pos a.coe_nonneg L.coe_nonneg n)
    have hr := mul_pos (pow_pos hm 3) (recallRadius_pos a.coe_nonneg L.coe_nonneg n)
    nlinarith
  have hcut : (a : ℝ)+4*recallStep n=recallCut a n := (recallCut_coe a n).symm
  have hmid : (a : ℝ)<recallMid a n := by rw [recallMid_coe]; linarith [recallStep_pos n]
  have hend : (recallMid a n : ℝ)+recallLast n=(a : ℝ)+4*recallStep n := by
    rw [recallMid_coe,recallLast_coe]
    ring
  have hH : (a : ℝ)+4*recallStep n+L ≤ H := by
    dsimp only [H]
    rw [recallAll_coe,recallH]
  have hinput : ∀ u ∈ Ioc (a : ℝ) ((a : ℝ)+4*recallStep n),D.input u=0 :=
    fun u hu ↦ hblank u hu.1
  filter_upwards [mixed_noise_window P Q s hs B hB H,
    physicalBrownian_good_ae (mixedExperiment P Q s hs B hB H).own.data.toPhysicalNoiseData,
    mixed_window_rows P Q s hs B hB H (recallMid a n) (recallLast n)
      (by
        dsimp only [H,recallAll,recallCut]
        exact le_add_of_nonneg_right (show 0 ≤ L from bot_le)),
    mixed_window_rows P Q s hs B hB H (recallCut a n) L le_rfl]
    with z hz hg hrb hrp hbad
  have hn := hz hbad
  let G := (mixedExperiment P Q s hs B hB H).supportHistory z
  have hnoise : ∀ u ∈ Icc (0 : ℝ) H, ∀ i : Fin 2,
      |G.driver u.toNNReal (.inr (.inl i))| ≤ b := by
    intro u hu i
    have hh : |G.driver u.toNNReal (.inr (.inl i))| ≤
        (recallM n*γ)*recallRadius a L n := hn u hu (.inr (.inl i))
    change _ ≤ γ*recallM n*recallRadius a L n
    nlinarith
  have hwn : ∀ u ∈ Icc (0 : ℝ) H, ∀ i j : Fin 2,
      |G.driver u.toNNReal (.inl (i,j))| ≤ w := by
    intro u hu i j
    exact hn u hu (.inl (i,j))
  have hw := mixed_relation_cap P Q s hs B hB H z hbn hnoise hg hKb
    (by norm_num only [Nat.cast_ofNat]; dsimp only [K]; linarith) hmargin hwn
  have hw' : ∀ u ∈ Icc (0 : ℝ) H, ∀ i j,
      |mindRelation (G.state u) i j| ≤ K := fun u hu i j ↦ (hw u hu i j).le
  have hcoeff : fullCoefficient P D 1 0 a=trainedCoefficient D a := rfl
  constructor
  · have he0 := mixed_recall_error P D s hs B hB H z
      (a := a) (d := 4*recallStep n) (w := w) (γ := γ) a.coe_nonneg
      (mul_pos (by norm_num) (recallStep_pos n))
      (recallMid a n) (recallLast n) L hmid hend hH hb0 hbn hKb
      (by dsimp only [K]; linarith) hinput
    rw [hcut] at he0
    have hrowb := hrb 1
    have hrowp := hrp 1
    change ∀ t : HorizonTime (recallLast n : ℝ),
      G.driver ((recallMid a n : ℝ)+t).toNNReal (.inr (.inl 1))-
        G.driver (recallMid a n) (.inr (.inl 1))=
        (P.m*γ)*(_-_) at hrowb
    change ∀ t : HorizonTime (L : ℝ),
      G.driver ((recallCut a n : ℝ)+t).toNNReal (.inr (.inl 1))-
        G.driver (recallCut a n) (.inr (.inl 1))=
        (P.m*γ)*(_-_) at hrowp
    have he := he0 hnoise hg hw' (fun u hu ↦ hwn u hu 1 0)
      (sourceWindow (mixedSourceGround B) (recallMid a n) (recallLast n) z (.inr (.inl 1)))
      (sourceWindow (mixedSourceGround B) (recallCut a n) L z (.inr (.inl 1)))
      hrowb (by simpa only [Real.toNNReal_coe] using hrowp)
    have hmax := pathMaximum_scaled_error L.coe_nonneg P.m_pos
      (nativeProbePath P Q s hs B hB H L (recallCut a n) z)
      (centeredOU L (windowOUStart (mixedSourceGround B) (recallMid a n) (recallLast n)
        γ (.inr (.inl 1)) z) γ (trainedCoefficient D a • recallForcing (L : ℝ))
        (sourceWindow (mixedSourceGround B) (recallCut a n) L z (.inr (.inl 1))))
      (fun t ↦ by
        simpa only [hcoeff,windowOUStart,nativeProbePath,A617Settling.activityBlock,
          ContinuousMap.coe_mk] using he t)
    convert hmax using 1
    · rfl
    · have hexp : -((recallMid a n : ℝ)-a)/2 = -recallStep n := by
        rw [recallMid_coe]
        ring
      dsimp only [sequenceError,P,K,b,w,H]
      rw [recallLast_coe,recallAll_coe,hexp]
      rfl
  · have hl0 := mixed_probe_link P D s hs B hB H z (a := a) (d := 4*recallStep n)
      (L := L) (w := w) a.coe_nonneg
      (mul_pos (by norm_num) (recallStep_pos n)).le
      hH hb0 hbn hKb (fun u hu ↦ hblank u hu.1)
    rw [hcut] at hl0
    have hl := hl0 hnoise hg hw' (fun u hu ↦ hwn u hu 1 0)
      ⟨0,le_rfl,L.coe_nonneg⟩
    simp only [hcoeff,add_zero] at hl
    have hdiv := div_le_div_of_nonneg_right hl hm.le
    have habs (v : ℝ) : |v|/recallM n=|v/recallM n| := by
      rw [abs_div,abs_of_pos hm]
    rw [habs] at hdiv
    have heq (v : ℝ) : (v-P.m*trainedCoefficient D a)/recallM n=
        v/recallM n-trainedCoefficient D a := by
      change (v-recallM n*trainedCoefficient D a)/recallM n=_
      field_simp [hm.ne']
    rw [heq] at hdiv
    simpa only [sequenceLinkError,H,recallAll_coe] using hdiv

/-- The maximum component of the complete native comparison. -/
theorem sequence_maximum_error (hblank : ∀ u : ℝ, (a : ℝ) < u → D.input u=0) :
    ∀ᶠ n in atTop, ∀ᵐ z ∂B.μ, z ∉ sequenceBad B hB D a L hγ n →
      |sequenceMaximum B hB D a L hγ n z-
        windowProbeMaximum (mixedSourceGround B) (recallMid a n) (recallLast n) L
          γ (trainedCoefficient D a) (.inr (.inl 1)) z| ≤
        sequenceError a L γ (trainedCoefficient D a) n := by
  filter_upwards [sequence_estimates B hB D a L hγ hblank] with n hn
  filter_upwards [hn] with z hz hb
  exact (hz hb).1

/-- The learned-link component of the same comparison, on the same event. -/
theorem sequence_link_error (hblank : ∀ u : ℝ, (a : ℝ) < u → D.input u=0) :
    ∀ᶠ n in atTop, ∀ᵐ z ∂B.μ, z ∉ sequenceBad B hB D a L hγ n →
      |mindRelation (((mixedExperiment (recallParameters n)
          (probeDisplay D (recallCut a n)) (sequenceLoading γ n)
          (sequenceLoading_pos hγ n) B hB (recallAll a L n)).supportHistory z).state
        (recallCut a n)) 1 0/recallM n-trainedCoefficient D a| ≤
        sequenceLinkError a L γ n := by
  filter_upwards [sequence_estimates B hB D a L hγ hblank] with n hn
  filter_upwards [hn] with z hz hb
  exact (hz hb).2

end
end MindFormal.A695LearningValue.LearningLeading
