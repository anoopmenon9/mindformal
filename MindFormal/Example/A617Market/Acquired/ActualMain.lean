import MindFormal.Example.A617Market.Acquired.ActualPreparation
import MindFormal.Example.A617Market.Acquired.ComparisonReference

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A617Market.Acquired
noncomputable section
open Set MeasureTheory MindFormal.ReceiptTiming
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

theorem comparisonState_entering (v : ℝ → Fin 2 → ℝ)
    (hv : v 0=comparisonStart 2) : ReceiptTiming.heldState v 0=enteringState := by
  ext c
  rcases c with ij | (i | (⟨i,d,s⟩ | il)) <;>
    simp only [ReceiptTiming.heldState,enteringState,referenceState,Sum.elim_inl,Sum.elim_inr]
  cases s
  fin_cases i <;> fin_cases d <;> norm_num [hv,comparisonStart,a,b]

/-- The main stopped-set constant depends only on the held reference, before
any preparation length or positive noise amplitude is selected. Its actual
segment restarts from the acquired state, with twice the original tube bill. -/
theorem main_native_tube {δ : ℝ} (hδ : 0 < δ) (arm : Arm)
    (v : ℝ → Fin 2 → ℝ) (hv : Continuous v) (hv0 : v 0=comparisonStart 2)
    (href : reflectedForcing (by norm_num) mindFloor (comparisonVelocity (1/25) v)
      (comparisonVelocity_integrable (1/25) v hv) (ReceiptTiming.heldState v 0) 0=
      (⟨fun t ↦ ReceiptTiming.heldState v t,
        (ReceiptTiming.heldState_continuous v hv).comp continuous_subtype_val⟩ :
        C(HorizonTime (10:ℝ),MindState Content 2 Unit Unit))) :
    ∃ L : ℝ≥0,∀ (P : Preparation) (ε γ b : ℝ) (hε : 0 < ε) (hγ : 0 < γ),
      ε ≤ 1 → γ ≤ 1 → 0 ≤ b →
      ∀ (G : EquationGround Ω Source) (hG : CompletedEquationGround G) (ω : Ω),
      (experiment P arm hε hγ G hG).own.data.toPhysicalNoiseData.Good ω →
      ∀ (k : ℕ),
      ((actualFinite P arm hε hγ G hG ω).coupledHistory false).val.val k=(P.S,Sum.inl a) →
      ‖(actualFinite P arm hε hγ G hG ω).driver‖ ≤ b →
      ‖((experiment P arm hε hγ G hG).supportHistory ω).state P.S-enteringState‖ < δ →
      2*(‖((experiment P arm hε hγ G hG).supportHistory ω).state P.S-enteringState‖+
        10*(L*(ε+γ+2*ε^2))+2*b)*Real.exp (2*L*10) < δ →
      ∀ t ∈ Icc 0 (10:ℝ),
        ‖((experiment P arm hε hγ G hG).supportHistory ω).state (P.S+t)-
          ReceiptTiming.heldState v t‖ < δ := by
  let M := 3+trainingReward
  let y : C(HorizonTime (10:ℝ),MindState Content 2 Unit Unit) :=
    ⟨fun t ↦ ReceiptTiming.heldState v t,
      (ReceiptTiming.heldState_continuous v hv).comp continuous_subtype_val⟩
  have hM : 0 ≤ M := by dsimp [M]; have := trainingReward_pos; positivity
  have hK (t : ℝ) : ‖mainDelivery arm t‖ ≤ M := by
    apply (pi_norm_le_iff_of_nonneg hM).mpr
    intro d
    rw [Real.norm_eq_abs]
    have hh := mainReward_bounds arm t
    unfold mainDelivery
    split_ifs <;> apply abs_le.mpr <;> constructor <;> dsimp [M] <;>
      linarith [trainingReward_pos]
  have hu : ‖singleCue a‖ ≤ M := by
    apply (pi_norm_le_iff_of_nonneg hM).mpr
    intro i
    rw [Real.norm_eq_abs]
    unfold singleCue
    split_ifs <;> norm_num <;> dsimp [M] <;> linarith [trainingReward_pos]
  let g := fun t ↦ factoredDrift (0,mainDelivery arm t,singleCue a,0,y.IccExtend (by norm_num) t)
  have hge : EqOn g (comparisonVelocity (1/25) v) (Icc 0 (10:ℝ)) := by
    intro t ht
    dsimp only [g]
    rw [show y.IccExtend (by norm_num) t=y ⟨t,ht⟩ from
      Set.IccExtend_val (by norm_num) y ⟨t,ht⟩]
    change factoredDrift (0,comparisonDelivery (1/25) t,singleCue a,0,
      ReceiptTiming.heldState v t)=comparisonVelocity (1/25) v t
    exact comparisonVelocity_drift (1/25) v t
  have hg : IntervalIntegrable g volume 0 10 :=
    (comparisonVelocity_integrable (1/25) v hv).congr (by
      intro t ht
      rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 10)] at ht
      exact (hge ⟨ht.1.le,ht.2⟩).symm)
  have hy : reflectedForcing (by norm_num) mindFloor g hg enteringState 0=y := by
    rw [← comparisonState_entering v hv0]
    exact (reflectedForcing_congr_on (by norm_num) mindFloor g (comparisonVelocity (1/25) v)
      hg (comparisonVelocity_integrable (1/25) v hv) (ReceiptTiming.heldState v 0) 0 hge).trans href
  obtain ⟨L,hL⟩ := path_tube_constant (by norm_num : (0:ℝ) ≤ 10) hδ hM y
    (mainDelivery arm) (fun _ ↦ singleCue a) (fun t _ ↦ hK t) (fun _ _ ↦ hu)
  refine ⟨L,fun P ε γ b hε hγ hε1 hγ1 hb G hG ω hgood k hact hw hstart hbudget t ht ↦ ?_⟩
  let D := actualFinite P arm hε hγ G hG ω
  let K := fun t ↦ streamK P arm γ (inputPast (D.coupledHistory false).val (P.S+t))
  let u := fun t ↦ streamU P ε (inputPast (D.coupledHistory false).val (P.S+t))
  let q := historyPulse (D.pause true) (D.coupledHistory true).val
  let x := D.response D.coupledHistory
  have h10 : P.S+10 ≤ P.H := by unfold Preparation.H; linarith
  have hSH : P.S ≤ P.H := le_trans (by linarith : P.S ≤ P.S+10) h10
  have hp := physical_interval P.horizon_positive.le P.S_positive.le (by norm_num : (0:ℝ) ≤ 10)
    h10 (mind ε).drift _ q D.start.val D.driver x
    (actual_physical_factored P arm hε hγ G hG ω hgood)
  have hw' := intervalDriver_bound P.S_positive.le (by norm_num : (0:ℝ) ≤ 10) h10 D.driver hb hw
  have hs : x ⟨P.S,P.S_positive.le,hSH⟩=
      ((experiment P arm hε hγ G hG).supportHistory ω).state P.S :=
    (actualFinite_state P arm hε hγ G hG ω ⟨P.S,P.S_positive.le,hSH⟩).symm
  have hclose := hL ε γ (2*b) hε hε1 hγ.le (by positivity) K u (fun t ↦ q (P.S+t))
    (x ⟨P.S,P.S_positive.le,hSH⟩)
    (intervalDriver P.S_positive.le (by norm_num) h10 D.driver)
    (intervalPath P.S_positive.le h10 x) hp
    (fun s _ ↦ streamK_bound P arm hγ.le hγ1 _)
    (fun s _ ↦ streamU_bound P hε.le hε1 _)
    (fun s _ ↦ historyPulse_norm D (P.S+s))
    (by
      filter_upwards [main_stream_ae P arm ε γ (D.coupledHistory false).val hact] with s hs ht
      exact (hs ht).trans (by linarith))
    enteringState hg hy (comparisonState_entering v hv0)
    (by simpa only [hs] using hstart) hw'
    (by simpa only [hs] using hbudget)
  have he := hclose ⟨t,ht⟩
  rw [actualFinite_state P arm hε hγ G hG ω
    ⟨P.S+t,add_nonneg P.S_positive.le ht.1,by linarith [ht.2]⟩]
  exact he

end
end MindFormal.A617Market.Acquired
