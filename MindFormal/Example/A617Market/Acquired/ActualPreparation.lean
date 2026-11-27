import MindFormal.Example.A617Market.Acquired.Certificate
import MindFormal.Example.A617Market.Acquired.StreamComparison
import MindFormal.Example.ReceiptTiming.PathTube
import MindFormal.Run.ReceiptTiming.Segments

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A617Market.Acquired
noncomputable section
open Set MeasureTheory MindFormal.ReceiptTiming
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

theorem actual_physical_factored (P : Preparation) (arm : Arm) {ε γ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (G : EquationGround Ω Source)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hgood : (experiment P arm hε hγ G hG).own.data.toPhysicalNoiseData.Good ω) :
    let D := actualFinite P arm hε hγ G hG ω
    let p := fun t ↦ inputPast (D.coupledHistory false).val t
    PhysicalFixedSolution P.horizon_positive.le (mind ε).drift
      (fun t ↦ factoredInput ε (streamK P arm γ (p t)) (streamU P ε (p t)))
      (historyPulse (D.pause true) (D.coupledHistory true).val) D.start.val D.driver
      (D.response D.coupledHistory) := by
  let D := actualFinite P arm hε hγ G hG ω
  have hx := physical_response_spec D D.coupledHistory
  rw [actualFinite_data] at hx
  exact physical_input_congr P.horizon_positive.le (mind ε).drift _ _ _ _ _ _ hx
    (fun t _ ↦ actual_input_factored P arm hε hγ G hG ω hgood t)

theorem historyPulse_norm {H : ℝ} (D : PhysicalCouplingData H 4 2 Unit Unit) (t : ℝ) :
    ‖historyPulse (D.pause true) (D.coupledHistory true).val t‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro i
  have hh := historyPulse_binary (D.pause true) (D.coupledHistory true).val t i
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hh
  rcases hh with h | h <;> simp [h]

/-- Finite acquisition is transferred to the actual native state, uniformly
over every focus history and every preparation return. All constants are
selected before the positive gamma and epsilon. -/
theorem acquired_native_tube {e δ : ℝ} (A : AcquiredPreparation e) (hδ : 0 < δ) :
    ∃ L : ℝ≥0,∀ (ε γ b : ℝ) (hε : 0 < ε) (hγ : 0 < γ),
      ε ≤ 1 → γ ≤ 1 → 0 ≤ b →
      ∀ (G : EquationGround Ω Source) (hG : CompletedEquationGround G) (ω : Ω),
      ∀ (arm : Arm),
      (experiment A.P arm hε hγ G hG).own.data.toPhysicalNoiseData.Good ω →
      ‖(actualFinite A.P arm hε hγ G hG ω).driver‖ ≤ b →
      2*(A.P.S*(L*(ε+γ+2*ε^2))+b)*Real.exp (2*L*A.P.S) < δ →
      ∀ t ∈ Icc 0 A.P.S,
        ‖((experiment A.P arm hε hγ G hG).supportHistory ω).state t-
          preparationState A.P.Hb A.P.Hw A.v t‖ < δ := by
  let M := 3+trainingReward
  have hM : 0 ≤ M := by dsimp [M]; have := trainingReward_pos; positivity
  obtain ⟨L,hL⟩ := path_tube_constant A.P.S_positive.le hδ hM A.path
    (preparationDelivery A.P.Hb A.P.Hw) (referenceCue A.P.Hb A.P.Hw)
    (fun t _ ↦ (preparation_inputs_bound A.P t).1)
    (fun t _ ↦ (preparation_inputs_bound A.P t).2)
  refine ⟨L,fun ε γ b hε hγ hε1 hγ1 hb G hG ω arm hgood hw hbudget t ht ↦ ?_⟩
  let D := actualFinite A.P arm hε hγ G hG ω
  let K := fun t ↦ streamK A.P arm γ (inputPast (D.coupledHistory false).val t)
  let u := fun t ↦ streamU A.P ε (inputPast (D.coupledHistory false).val t)
  let q := historyPulse (D.pause true) (D.coupledHistory true).val
  let cut : HorizonTime A.P.H := ⟨A.P.S,A.P.S_positive.le,by unfold Preparation.H; linarith⟩
  let x := D.response D.coupledHistory
  have hx := actual_physical_factored A.P arm hε hγ G hG ω hgood
  have hp := physicalSolution_prefix A.P.horizon_positive.le (mind ε).drift
    (fun t ↦ factoredInput ε (K t) (u t)) q D.start.val D.driver x hx cut
  have hwp : ‖prefixPath cut D.driver‖ ≤ b := by
    apply (ContinuousMap.norm_le _ hb).mpr
    intro s
    exact (D.driver.norm_coe_le_norm (prefixTime cut s)).trans hw
  have hs0 : D.start.val=0 := actualFinite_start A.P arm hε hγ G hG ω
  have hy0 : A.path ⟨0,le_rfl,A.P.S_positive.le⟩=0 := A.blank
  have hclose := hL ε γ b hε hε1 hγ.le hb K u q D.start.val
    (prefixPath cut D.driver) (prefixPath cut x) hp
    (fun s _ ↦ streamK_bound A.P arm hγ.le hγ1 _)
    (fun s _ ↦ streamU_bound A.P hε.le hε1 _)
    (fun s _ ↦ historyPulse_norm D s)
    (preparation_stream_ae A.P arm ε hγ.le (D.coupledHistory false).val
      (actual_first_slot A.P arm hε hγ G hG ω))
    0 A.forcing_integrable A.reflected hy0
    (by rw [hs0,sub_self,norm_zero]; exact hδ) hwp
    (by simpa only [hs0,sub_self,norm_zero,zero_add] using hbudget)
  have he := hclose ⟨t,ht⟩
  have htH : t ∈ Icc 0 A.P.H := ⟨ht.1,ht.2.trans cut.property.2⟩
  rw [actualFinite_state A.P arm hε hγ G hG ω ⟨t,htH⟩]
  exact he

end
end MindFormal.A617Market.Acquired
