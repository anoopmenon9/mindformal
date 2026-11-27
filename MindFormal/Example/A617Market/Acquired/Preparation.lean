import MindFormal.Example.A617Market.Acquired.PreparationReference
import MindFormal.Tools.ReceiptTiming.ReferenceReflection

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A617Market.Acquired
noncomputable section
open Set MeasureTheory MindFormal.ReceiptTiming
attribute [local instance] Classical.decEq Classical.propDecidable

def enteringState : MindState Content 2 Unit Unit :=
  referenceState (fun i ↦ if i=a then 2/5 else 0)
    (fun i ↦ if i=a then 2/5 else 0)
    (fun i d ↦ if d=0 then if i=a then 2 else if i=b then 1 else 0 else 0)

theorem preparation_b_score {e B W A : ℝ} (he : 0 ≤ e) (hB : 0 ≤ B)
    (v : ℝ → Fin 2 → ℝ) (hkeep : ∀ t ∈ Icc 0 A,|v t 1-1| < e)
    {t : ℝ} (ht : t ∈ Icc 0 (B+W+A)) :
    -e ≤ mindActivity (preparationState B W v t) b+
      mindValue (preparationState B W v t) b 0 ()-
      mindValue (preparationState B W v t) b 1 () := by
  unfold preparationState join
  split_ifs with htBW htB
  · have hx := (trainingX_bounds ht.1).1
    have hv := trainingValue_nonneg (by norm_num : (0:ℝ) ≤ 1) trainingReward_pos.le ht.1
    simp only [trainingState,referenceState,mindActivity,mindValue,Sum.elim_inr,Sum.elim_inl,
      ite_true,and_self,show (1:Fin 2)≠0 from by decide,ite_false,and_false,
      sub_zero]
    linarith
  · have hx : 0 ≤ residualX (trainingX B) (t-B) := by
      unfold residualX; exact mul_nonneg (trainingX_bounds hB).1 (Real.exp_pos _).le
    have hv : 0 ≤ trainingValue 1 trainingReward B*
        finiteWashMultiplier 1 (trainingX B) (trainingC B) (t-B) :=
      mul_nonneg (trainingValue_nonneg (by norm_num) trainingReward_pos.le hB)
        (Real.exp_pos _).le
    simp only [washState,referenceState,mindActivity,mindValue,Sum.elim_inr,Sum.elim_inl,
      ite_true,and_self,show (1:Fin 2)≠0 from by decide,ite_false,and_false,
      sub_zero]
    linarith
  · have hk := abs_lt.mp (hkeep (t-(B+W)) ⟨by linarith,by linarith [ht.2]⟩)
    have hx : 0 ≤ residualX (trainingX B) (W+(t-(B+W))) := by
      unfold residualX; exact mul_nonneg (trainingX_bounds hB).1 (Real.exp_pos _).le
    simp [acquisitionState,referenceState,mindActivity,mindValue,a,b]
    linarith

theorem preparation_activity_nonnegative {B W : ℝ} (hB : 0 ≤ B)
    (v : ℝ → Fin 2 → ℝ) {t : ℝ} (ht : 0 ≤ t) (i : Content) :
    0 ≤ mindActivity (preparationState B W v t) i := by
  unfold preparationState join
  split_ifs with htBW htB
  · change 0 ≤ if i=b then trainingX t else 0
    split_ifs
    · exact (trainingX_bounds ht).1
    · exact le_rfl
  · change 0 ≤ if i=b then residualX (trainingX B) (t-B) else 0
    split_ifs
    · unfold residualX
      exact mul_nonneg (trainingX_bounds hB).1 (Real.exp_pos _).le
    · exact le_rfl
  · change 0 ≤ if i=a then trainingX (t-(B+W)) else
      if i=b then residualX (trainingX B) (W+(t-(B+W))) else 0
    split_ifs
    · exact (trainingX_bounds (by linarith : 0 ≤ t-(B+W))).1
    · unfold residualX
      exact mul_nonneg (trainingX_bounds hB).1 (Real.exp_pos _).le
    · exact le_rfl

theorem preparation_endpoint_close {e B W A : ℝ} (he : 0 < e) (_hW : 0 < W)
    (hA : 0 < A) (v : ℝ → Fin 2 → ℝ)
    (hv0 : |v A 0-2| < e) (hv1 : |v A 1-1| < e)
    (hx : |trainingX A-2/5| < e) (hr : |trainingC A-2/5| < e)
    (hbx : |residualX (trainingX B) (W+A)| < e)
    (hbr : |residualC (trainingX B) (trainingC B) (W+A)| < e) :
    ‖preparationState B W v (B+W+A)-enteringState‖ < e := by
  have hn : ¬B+W+A ≤ B+W := by linarith
  simp only [preparationState,join,ite_eq_right hn,add_sub_cancel_left]
  apply (pi_norm_lt_iff he).mpr
  intro c
  rw [Real.norm_eq_abs]
  rcases c with ij | (i | (⟨i,d,s⟩ | ⟨i,l⟩))
  · simpa [acquisitionState,enteringState,referenceState] using he
  · fin_cases i <;> first
    | simpa [acquisitionState,enteringState,referenceState,a,b] using hx
    | simpa [acquisitionState,enteringState,referenceState,a,b] using hbx
    | simpa [acquisitionState,enteringState,referenceState,a,b] using he
  · cases s
    fin_cases i <;> fin_cases d <;> first
    | simpa [acquisitionState,enteringState,referenceState,a,b] using hv0
    | simpa [acquisitionState,enteringState,referenceState,a,b] using hv1
    | simpa [acquisitionState,enteringState,referenceState,a,b] using he
  · cases l
    fin_cases i <;> first
    | simpa [acquisitionState,enteringState,referenceState,a,b] using hr
    | simpa [acquisitionState,enteringState,referenceState,a,b] using hbr
    | simpa [acquisitionState,enteringState,referenceState,a,b] using he

/-- The preparation starts at zero, is joined without resets, and reaches
the acquired full state at finite multiples of ten. Gamma and epsilon are
not yet chosen anywhere in this theorem. -/
theorem finite_preparation_reference {e : ℝ} (he : 0 < e) :
    ∃ (P : Preparation) (v : ℝ → Fin 2 → ℝ) (_hv : Continuous v),
      Continuous (preparationState P.Hb P.Hw v) ∧
      preparationState P.Hb P.Hw v 0=0 ∧
      IntervalIntegrable (preparationForcing P.Hb P.Hw v) volume 0 P.S ∧
      (∀ t ∈ Icc 0 P.S,preparationState P.Hb P.Hw v t=
        ∫ s in (0:ℝ)..t,preparationForcing P.Hb P.Hw v s) ∧
      ‖preparationState P.Hb P.Hw v P.S-enteringState‖ < e ∧
      (∀ t ∈ Icc 0 P.S,∀ i,0 ≤ mindActivity (preparationState P.Hb P.Hw v t) i) ∧
      (∀ t ∈ Icc 0 P.S,-e ≤ mindActivity (preparationState P.Hb P.Hw v t) b+
        mindValue (preparationState P.Hb P.Hw v t) b 0 ()-
        mindValue (preparationState P.Hb P.Hw v t) b 1 ()) := by
  obtain ⟨nb,nw,na,hnb,hnw,hna,v,hv,hv0,hd,hvA,hvb,hx,hr,hres,hkeep⟩ :=
    finite_coupled_acquisition he
  let P : Preparation := ⟨nb,nw,na,hnb,hnw,hna⟩
  have hB : 0 ≤ P.Hb := by dsimp [P,Preparation.Hb]; positivity
  have hW : 0 < P.Hw := by dsimp [P,Preparation.Hw]; positivity
  have hA : 0 < P.Ha := by dsimp [P,Preparation.Ha]; positivity
  have hi := preparationState_equation hB hW.le hA.le v hv hv0 hd
  refine ⟨P,v,hv,preparationState_continuous hW.le v hv hv0,
    preparationState_zero hB hW.le v,hi.1,hi.2,?_,?_,?_⟩
  · apply preparation_endpoint_close he hW hA v hvA hvb hx hr
    · exact (hres P.Ha hA.le).1
    · exact (hres P.Ha hA.le).2
  · intro t ht i
    exact preparation_activity_nonnegative hB v ht.1 i
  · intro t ht
    exact preparation_b_score he.le hB v hkeep ht

end
end MindFormal.A617Market.Acquired
