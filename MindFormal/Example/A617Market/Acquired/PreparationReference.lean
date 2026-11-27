import MindFormal.Example.A617Market.Acquired.Training
import MindFormal.Example.ReceiptTiming.AcquisitionState

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A617Market.Acquired
noncomputable section
open Set MeasureTheory MindFormal.ReceiptTiming
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def rewardPair (K : ℝ) : Fin 2 → ℝ := fun d ↦ if d=0 then K else 0

def preparationState (B W : ℝ) (v : ℝ → Fin 2 → ℝ) :
    ℝ → MindState Content 2 Unit Unit :=
  join (B+W)
    (join B (trainingState b trainingReward)
      (washState b (trainingX B) (trainingC B) (trainingValue 1 trainingReward B)))
    (acquisitionState (trainingX B) (trainingC B) W v)

def preparationDelivery (B W : ℝ) : ℝ → Fin 2 → ℝ :=
  join (B+W) (join B (fun _ ↦ rewardPair trainingReward) 0) (fun _ ↦ rewardPair (4/5))

def referenceCue (B W : ℝ) : ℝ → Content → ℝ :=
  join (B+W) (join B (fun _ ↦ singleCue b) 0) (fun _ ↦ singleCue a)

def preparationForcing (B W : ℝ) (v : ℝ → Fin 2 → ℝ) :
    ℝ → MindState Content 2 Unit Unit :=
  join (B+W)
    (join B
      (fun t ↦ factoredDrift (0,rewardPair trainingReward,singleCue b,0,
        trainingState b trainingReward t))
      (fun t ↦ factoredDrift (0,0,0,0,
        washState b (trainingX B) (trainingC B) (trainingValue 1 trainingReward B) t)))
    (fun t ↦ factoredDrift (0,rewardPair (4/5),singleCue a,0,
      acquisitionState (trainingX B) (trainingC B) W v t))

theorem preparation_wash_acquisition_match (B W : ℝ) (v : ℝ → Fin 2 → ℝ)
    (hv0 : v 0=acquisitionReference (4/5)
      (trainingValue 1 trainingReward B*finiteWashMultiplier 1 (trainingX B) (trainingC B) W) 0) :
    washState b (trainingX B) (trainingC B) (trainingValue 1 trainingReward B) W=
      acquisitionState (trainingX B) (trainingC B) W v 0 := by
  apply wash_acquisition_match _ _ _ _ _ v _ rfl
  rw [hv0]
  funext i
  fin_cases i <;> simp [acquisitionReference,trainingValue,scalarSolution]

theorem preparationState_continuous {B W : ℝ} (hW : 0 ≤ W)
    (v : ℝ → Fin 2 → ℝ) (hv : Continuous v)
    (hv0 : v 0=acquisitionReference (4/5)
      (trainingValue 1 trainingReward B*finiteWashMultiplier 1 (trainingX B) (trainingC B) W) 0) :
    Continuous (preparationState B W v) := by
  apply join_continuous
  · exact join_continuous (trainingState_continuous b (by decide) trainingReward)
      (washState_continuous _ _ _ _) (training_wash_match _ _ _)
  · exact acquisitionState_continuous _ _ _ v hv
  · have he := preparation_wash_acquisition_match B W v hv0
    by_cases hW0 : W=0
    · subst W
      simpa only [join,add_zero,le_refl,ite_true] using
        (training_wash_match b trainingReward B).trans he
    · have hWpos : 0 < W := lt_of_le_of_ne hW (Ne.symm hW0)
      have hn : ¬B+W ≤ B := by linarith
      simpa only [join,hn,ite_false,add_sub_cancel_left] using he

theorem preparationState_zero {B W : ℝ} (hB : 0 ≤ B) (hW : 0 ≤ W)
    (v : ℝ → Fin 2 → ℝ) : preparationState B W v 0=0 := by
  simp only [preparationState,join,ite_eq_left (add_nonneg hB hW),ite_eq_left hB,
    trainingState_zero]

theorem preparationForcing_eq (B W t : ℝ) (v : ℝ → Fin 2 → ℝ) :
    preparationForcing B W v t=factoredDrift
      (0,preparationDelivery B W t,referenceCue B W t,0,preparationState B W v t) := by
  unfold preparationForcing preparationDelivery referenceCue preparationState join
  split_ifs <;> rfl

/-- The complete finite preparation reference solves I--III/D4 from blank
banks. All three blocks are joined through their actual preceding state. -/
theorem preparationState_equation {B W A : ℝ} (hB : 0 ≤ B) (hW : 0 ≤ W) (hA : 0 ≤ A)
    (v : ℝ → Fin 2 → ℝ) (hv : Continuous v)
    (hv0 : v 0=acquisitionReference (4/5)
      (trainingValue 1 trainingReward B*finiteWashMultiplier 1 (trainingX B) (trainingC B) W) 0)
    (hd : ∀ t ∈ Ioo 0 A,∀ i,HasDerivAt (fun t ↦ v t i)
      (matrixApply (acquisitionMatrix (trainingX B) (trainingC B) W t) (v t) i+
        acquisitionForcing (trainingX B) (trainingC B) W (4/5) t i) t) :
    IntervalIntegrable (preparationForcing B W v) volume 0 (B+W+A) ∧
      ∀ t ∈ Icc 0 (B+W+A),preparationState B W v t=
        ∫ s in (0:ℝ)..t,preparationForcing B W v s := by
  let sb := trainingState b trainingReward
  let sw := washState b (trainingX B) (trainingC B) (trainingValue 1 trainingReward B)
  let sa := acquisitionState (trainingX B) (trainingC B) W v
  let fb := fun t ↦ factoredDrift (0,rewardPair trainingReward,singleCue b,0,sb t)
  let fw := fun t ↦ factoredDrift (0,0,0,0,sw t)
  let fa := fun t ↦ factoredDrift (0,rewardPair (4/5),singleCue a,0,sa t)
  have hbc := trainingState_continuous b (by decide) trainingReward
  have hwc := washState_continuous b (trainingX B) (trainingC B) (trainingValue 1 trainingReward B)
  have hac := acquisitionState_continuous (trainingX B) (trainingC B) W v hv
  have hfb : Continuous fb := factoredDrift_regular.continuous.comp
    (continuous_const.prodMk (continuous_const.prodMk
      (continuous_const.prodMk (continuous_const.prodMk hbc))))
  have hfw : Continuous fw := factoredDrift_regular.continuous.comp
    (continuous_const.prodMk (continuous_const.prodMk
      (continuous_const.prodMk (continuous_const.prodMk hwc))))
  have hfa : Continuous fa := factoredDrift_regular.continuous.comp
    (continuous_const.prodMk (continuous_const.prodMk
      (continuous_const.prodMk (continuous_const.prodMk hac))))
  have hfbw := join_integrable hB hW fb fw (hfb.intervalIntegrable _ _) (hfw.intervalIntegrable _ _)
  have hbw := join_equation hB hW sb sw fb fw (hfb.intervalIntegrable _ _)
    (hfw.intervalIntegrable _ _) (training_wash_match _ _ _)
    (by
      intro t _
      dsimp only [sb,fb]
      rw [trainingState_zero,zero_add]
      exact trainingState_equation b (by decide) trainingReward t)
    (fun t _ ↦ washState_equation _ _ _ _ t)
  have hmatch : join B sb sw (B+W)=sa 0 := by
    have he := preparation_wash_acquisition_match B W v hv0
    by_cases hW0 : W=0
    · subst W
      simpa only [join,add_zero,le_refl,ite_true] using
        (training_wash_match b trainingReward B).trans he
    · have hWpos : 0 < W := lt_of_le_of_ne hW (Ne.symm hW0)
      have hn : ¬B+W ≤ B := by linarith
      simpa only [join,hn,ite_false,add_sub_cancel_left] using he
  refine ⟨join_integrable (add_nonneg hB hW) hA _ _ hfbw
    (hfa.intervalIntegrable _ _),?_⟩
  have he := join_equation (add_nonneg hB hW) hA (join B sb sw) sa (join B fb fw) fa
    hfbw (hfa.intervalIntegrable _ _) hmatch
    (by intro t ht; simpa only [join,ite_eq_left hB,sb,trainingState_zero,zero_add] using hbw t ht)
    (acquisitionState_equation hA _ _ _ _ v hv hd)
  intro t ht
  simpa only [preparationState,preparationForcing,join,ite_eq_left hB,
    sb,sw,sa,fb,fw,fa,trainingState_zero,zero_add] using he t ht

end
end MindFormal.A617Market.Acquired
