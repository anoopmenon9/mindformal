import MindFormal.Example.A617Market.Acquired.NativeStreams
import MindFormal.Example.ReceiptTiming.MainReference

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A617Market.Acquired
noncomputable section
open Set MeasureTheory MindFormal.ReceiptTiming
attribute [local instance] Classical.decEq Classical.propDecidable

theorem past_window_label {h : FiniteActionHistory Content} {s t : ℝ}
    {i : Content} {k : ℕ} (ht : 0 ≤ t) (hst : s < t)
    (he : h.val k=(s,Sum.inl i)) :
    ConditionalRoutes.windowLabel s s i (inputPast h t).2 := by
  refine ⟨k,?_,?_⟩ <;>
    simp only [inputPast,max_eq_left ht,actionPast,he,hst,ite_true,mem_Icc,le_refl,and_self]

theorem streamU_error (P : Preparation) (ε : ℝ)
    (p : ℝ × FiniteActionHistory Content) (u₀ : Content → ℝ)
    (hc : ∀ i,receiptCue P p i=u₀ i) : ‖streamU P ε p-u₀‖ ≤ 2*ε^2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ 2*ε^2)).mpr
  intro i
  have hp := preparationPacket_bounds ε P.S p i
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  simp only [Pi.sub_apply,streamU,hc]
  split_ifs <;> constructor <;> linarith [sq_nonneg ε]

theorem preparation_stream_match (P : Preparation) (arm : Arm) {γ : ℝ}
    (hγ : 0 ≤ γ) (h : FiniteActionHistory Content) (he : h.val 0=(0,Sum.inl b))
    {t : ℝ} (ht0 : 0 < t) (htS : t < P.S)
    (htB : t≠P.Hb) (htBW : t≠P.Hb+P.Hw) :
    ‖streamK P arm γ (inputPast h t)-preparationDelivery P.Hb P.Hw t‖ ≤ γ ∧
      ∀ i,receiptCue P (inputPast h t) i=referenceCue P.Hb P.Hw t i := by
  have hd := first_opens_demonstration P h he ht0 htS
  have hnmain : ¬mainWindow P (inputPast h t) := by
    simp only [mainWindow,inputPast,max_eq_left ht0.le]
    exact not_and_of_not_left _ (not_le.mpr htS)
  have hW : 0 ≤ P.Hw := by unfold Preparation.Hw; positivity
  have hc : receiptCost P γ (inputPast h t)=γ := by
    simp only [receiptCost,hnmain,false_and,ite_false]
  have hr : receiptReward P arm γ (inputPast h t)=preparationReward P γ t := by
    rw [receiptReward,ite_eq_left hd]
    simp only [inputPast,max_eq_left ht0.le]
  have hcue (i : Content) : receiptCue P (inputPast h t) i=preparationCue P t i := by
    rw [receiptCue,ite_eq_left hd]
    simp only [inputPast,max_eq_left ht0.le]
  by_cases hb : t < P.Hb
  · have hb' : t ≤ P.Hb := hb.le
    have hw' : t ≤ P.Hb+P.Hw := by linarith
    have hnotw : ¬P.Hb+P.Hw ≤ t := by linarith
    constructor
    · apply (pi_norm_le_iff_of_nonneg hγ).mpr
      intro d
      rw [Real.norm_eq_abs]
      fin_cases d <;> simp [streamK,hr,hc,preparationReward,preparationDelivery,join,
        hb,hb',hw',rewardPair,abs_of_nonneg hγ,hγ]
    · intro i
      simp [hcue,preparationCue,referenceCue,join,hb,hb',hw',singleCue]
  · have hb' : ¬t ≤ P.Hb := by exact not_le.mpr (lt_of_le_of_ne (le_of_not_gt hb) (Ne.symm htB))
    by_cases hw : t ≤ P.Hb+P.Hw
    · have hnotw : ¬P.Hb+P.Hw ≤ t := by exact not_le.mpr (lt_of_le_of_ne hw htBW)
      constructor
      · apply (pi_norm_le_iff_of_nonneg hγ).mpr
        intro d
        rw [Real.norm_eq_abs]
        fin_cases d <;> simp [streamK,hr,hc,preparationReward,preparationDelivery,join,
          hb,hb',hw,hnotw,abs_of_nonneg hγ]
      · intro i
        simp [hcue,preparationCue,referenceCue,join,hb,hb',hw,hnotw]
    · have hw' : P.Hb+P.Hw ≤ t := (lt_of_not_ge hw).le
      constructor
      · apply (pi_norm_le_iff_of_nonneg hγ).mpr
        intro d
        rw [Real.norm_eq_abs]
        fin_cases d <;> simp [streamK,hr,hc,preparationReward,preparationDelivery,join,
          hb,hw,hw',rewardPair,abs_of_nonneg hγ,hγ]
      · intro i
        simp [hcue,preparationCue,referenceCue,join,hb,hw,hw',singleCue]

theorem main_stream_match (P : Preparation) (arm : Arm) (ε γ : ℝ)
    (h : FiniteActionHistory Content) {k : ℕ}
    (he : h.val k=(P.S,Sum.inl a)) {t : ℝ} (ht : t ∈ Ioo 0 (10:ℝ)) :
    streamK P arm γ (inputPast h (P.S+t))=mainDelivery arm t ∧
      ‖streamU P ε (inputPast h (P.S+t))-singleCue a‖ ≤ 2*ε^2 := by
  have hS : 0 ≤ P.S := by
    unfold Preparation.S Preparation.Hb Preparation.Hw Preparation.Ha; positivity
  have hst : P.S < P.S+t := by linarith [ht.1]
  have htime : 0 ≤ P.S+t := by linarith [ht.1]
  have hu : ownUse P (inputPast h (P.S+t)) := past_window_label htime hst he
  have hm : mainWindow P (inputPast h (P.S+t)) := by
    simp only [mainWindow,inputPast,max_eq_left htime]
    constructor <;> linarith [ht.1,ht.2]
  have hd : ¬demonstration P (inputPast h (P.S+t)) := by
    intro hh
    have hn := hh.2.1
    simp only [inputPast,max_eq_left htime] at hn
    linarith
  have hsub : P.S+t-P.S=t := by ring
  refine ⟨?_,streamU_error P ε _ _ ?_⟩
  · have hr : receiptReward P arm γ (inputPast h (P.S+t))=mainReward arm t := by
      rw [receiptReward,ite_eq_right hd,ite_eq_left (And.intro hm hu)]
      simp only [inputPast,max_eq_left htime,hsub]
    have hc : receiptCost P γ (inputPast h (P.S+t))=1/100 := by
      rw [receiptCost,ite_eq_left (And.intro hm hu)]
    ext d
    simp only [streamK,mainDelivery,hr,hc]
  · intro i
    simp [receiptCue,hd,hm,hu,singleCue]

theorem preparation_stream_ae (P : Preparation) (arm : Arm) (ε : ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) (h : FiniteActionHistory Content) (he : h.val 0=(0,Sum.inl b)) :
    ∀ᵐ t : ℝ,∀ _ht : t ∈ Icc 0 P.S,
      ‖streamK P arm γ (inputPast h t)-preparationDelivery P.Hb P.Hw t‖+
        ‖streamU P ε (inputPast h t)-referenceCue P.Hb P.Hw t‖ ≤ γ+2*ε^2 := by
  filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne P.Hb,
    volume.ae_ne (P.Hb+P.Hw),volume.ae_ne P.S] with t ht0 htB htBW htS ht
  have hm := preparation_stream_match P arm hγ h he
    (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (lt_of_le_of_ne ht.2 htS) htB htBW
  exact add_le_add hm.1 (streamU_error P ε _ _ hm.2)

theorem main_stream_ae (P : Preparation) (arm : Arm) (ε γ : ℝ)
    (h : FiniteActionHistory Content) {k : ℕ} (he : h.val k=(P.S,Sum.inl a)) :
    ∀ᵐ t : ℝ,∀ _ht : t ∈ Icc 0 (10:ℝ),
      ‖streamK P arm γ (inputPast h (P.S+t))-mainDelivery arm t‖+
        ‖streamU P ε (inputPast h (P.S+t))-singleCue a‖ ≤ 2*ε^2 := by
  filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne (10:ℝ)] with t ht0 ht10 ht
  have hm := main_stream_match P arm ε γ h he
    ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),lt_of_le_of_ne ht.2 ht10⟩
  simpa only [hm.1,sub_self,norm_zero,zero_add] using hm.2

end
end MindFormal.A617Market.Acquired
