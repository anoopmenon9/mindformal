import MindFormal.Example.ReceiptTiming.PreparationCertificate
import MindFormal.Example.ReceiptTiming.MainReference

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.decEq Classical.propDecidable

structure AcquiredPreparation (e : ℝ) where
  P : Preparation
  v : ℝ → Fin 2 → ℝ
  continuous_v : Continuous v
  continuous_state : Continuous (preparationState P.Hb P.Hw v)
  blank : preparationState P.Hb P.Hw v 0=0
  integrable : IntervalIntegrable (preparationForcing P.Hb P.Hw v) volume 0 P.S
  equation : ∀ t ∈ Icc 0 P.S,preparationState P.Hb P.Hw v t=
    ∫ s in (0:ℝ)..t,preparationForcing P.Hb P.Hw v s
  endpoint : ‖preparationState P.Hb P.Hw v P.S-enteringState‖ < e
  activity_nonnegative : ∀ t ∈ Icc 0 P.S,∀ i,
    0 ≤ mindActivity (preparationState P.Hb P.Hw v t) i
  b_score : ∀ t ∈ Icc 0 P.S,-e ≤ mindActivity (preparationState P.Hb P.Hw v t) b+
    mindValue (preparationState P.Hb P.Hw v t) b 0 ()-
    mindValue (preparationState P.Hb P.Hw v t) b 1 ()

theorem acquired_preparation_exists {e : ℝ} (he : 0 < e) : Nonempty (AcquiredPreparation e) := by
  obtain ⟨P,v,hv,hc,hz,hi,heq,hend,hn,hb⟩ := finite_preparation_reference he
  exact ⟨⟨P,v,hv,hc,hz,hi,heq,hend,hn,hb⟩⟩

theorem Preparation.S_positive (P : Preparation) : 0 < P.S := by
  have hn : (0:ℝ) < P.nb := by exact_mod_cast P.nb_pos
  unfold Preparation.S Preparation.Hb Preparation.Hw Preparation.Ha
  positivity

def AcquiredPreparation.path {e : ℝ} (A : AcquiredPreparation e) :
    C(HorizonTime A.P.S,MindState Content 2 Unit Unit) :=
  ⟨fun t ↦ preparationState A.P.Hb A.P.Hw A.v t,
    A.continuous_state.comp continuous_subtype_val⟩

def AcquiredPreparation.forcing {e : ℝ} (A : AcquiredPreparation e) :
    ℝ → MindState Content 2 Unit Unit :=
  fun t ↦ factoredDrift (0,preparationDelivery A.P.Hb A.P.Hw t,
    referenceCue A.P.Hb A.P.Hw t,0,A.path.IccExtend A.P.S_positive.le t)

theorem AcquiredPreparation.forcing_eq {e : ℝ} (A : AcquiredPreparation e)
    {t : ℝ} (ht : t ∈ Icc 0 A.P.S) :
    A.forcing t=preparationForcing A.P.Hb A.P.Hw A.v t := by
  dsimp only [AcquiredPreparation.forcing]
  rw [show A.path.IccExtend A.P.S_positive.le t=A.path ⟨t,ht⟩ from
    Set.IccExtend_val A.P.S_positive.le A.path ⟨t,ht⟩,preparationForcing_eq]
  rfl

theorem AcquiredPreparation.forcing_integrable {e : ℝ} (A : AcquiredPreparation e) :
    IntervalIntegrable A.forcing volume 0 A.P.S :=
  A.integrable.congr (by
    intro t ht
    rw [uIoc_of_le A.P.S_positive.le] at ht
    exact (A.forcing_eq ⟨ht.1.le,ht.2⟩).symm)

theorem AcquiredPreparation.reflected {e : ℝ} (A : AcquiredPreparation e) :
    reflectedForcing A.P.S_positive.le mindFloor A.forcing A.forcing_integrable 0 0=A.path := by
  apply integral_reference_reflected
  · intro t
    change preparationState A.P.Hb A.P.Hw A.v t=_
    rw [zero_add,A.equation t t.property]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.property.1] at hs
    exact (A.forcing_eq ⟨hs.1,hs.2.trans t.property.2⟩).symm
  · intro t c hc
    rcases c with ij | (i | (idt | il)) <;> simp only [mindFloor,Sum.elim_inr,Sum.elim_inl] at hc
    · cases hc
    · exact A.activity_nonnegative t t.property i
    · cases hc
    · cases hc

theorem preparation_inputs_bound (P : Preparation) (t : ℝ) :
    ‖preparationDelivery P.Hb P.Hw t‖ ≤ 3+trainingReward ∧
      ‖referenceCue P.Hb P.Hw t‖ ≤ 3+trainingReward := by
  have hR := trainingReward_pos
  have hM : (0:ℝ) ≤ 3+trainingReward := by linarith
  have hrp (K : ℝ) (hK : |K| ≤ 3+trainingReward) :
      ‖rewardPair K‖ ≤ 3+trainingReward := by
    apply (pi_norm_le_iff_of_nonneg hM).mpr
    intro d
    change ‖if d=0 then K else 0‖ ≤ _
    split_ifs
    · simpa only [Real.norm_eq_abs] using hK
    · simpa only [Pi.zero_apply,norm_zero] using hM
  have hcue (i : Content) : ‖singleCue i‖ ≤ 3+trainingReward := by
    apply (pi_norm_le_iff_of_nonneg hM).mpr
    intro j
    change ‖if j=i then (1:ℝ) else 0‖ ≤ _
    split_ifs <;> norm_num <;> linarith
  constructor
  · unfold preparationDelivery join
    split_ifs
    · exact hrp trainingReward (by rw [abs_of_pos hR]; linarith)
    · simpa only [Pi.zero_apply,norm_zero] using hM
    · exact hrp (8/25) (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 8/25)]; linarith)
  · unfold referenceCue join
    split_ifs
    · exact hcue b
    · simpa only [Pi.zero_apply,norm_zero] using hM
    · exact hcue a

theorem heldState_entering (v : ℝ → Fin 2 → ℝ) (hv : v 0=mainStart) :
    heldState v 0=enteringState := by
  ext c
  rcases c with ij | (i | (⟨i,d,s⟩ | il)) <;>
    simp only [heldState,enteringState,referenceState,Sum.elim_inl,Sum.elim_inr]
  cases s
  fin_cases i <;> fin_cases d <;> norm_num [hv,mainStart,a,b]

end
end MindFormal.ReceiptTiming
