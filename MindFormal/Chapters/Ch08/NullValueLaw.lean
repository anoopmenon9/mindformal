import MindFormal.Example.ValueWitnesses.ResponseBanks
import MindFormal.Chapters.Ch08.ValueWriter
import MindFormal.Tools.GaussianStationarity

set_option linter.style.header false

namespace MindFormal.NullValueLaw
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
open ValueWitnesses.ResponseBanks
variable {Ω : Type*} [MeasurableSpace Ω]

def contrast (G : EquationGround Ω Coord) (i : Fin 2) (t : ℝ≥0) (ω : Ω) : ℝ :=
  G.brownian (.inr (.inr (.inl (i,0,())))) t ω -
    G.brownian (.inr (.inr (.inl (i,1,())))) t ω

theorem law (G : EquationGround Ω Coord) (i : Fin 2) (t : ℝ≥0) :
    HasLaw (contrast G i t) (gaussianReal 0 (t+t)) G.μ := by
  have hp := (G.isBrownian (.inr (.inr (.inl (i,0,()))))).hasLaw_eval t
  have hm := (G.isBrownian (.inr (.inr (.inl (i,1,()))))).hasLaw_eval t
  have hi := (G.joint_independent.indepFun (show
    (Sum.inr (Sum.inr (Sum.inl (i,0,()))) : Coord) ≠
      .inr (.inr (.inl (i,1,()))) by simp)).comp
        (measurable_pi_apply t) (measurable_pi_apply t)
  have hn := gaussianReal_add_gaussianReal_of_indepFun
    (hi.comp measurable_id measurable_neg) hp (gaussianReal_neg hm)
  refine ⟨hp.aemeasurable.sub hm.aemeasurable, ?_⟩
  unfold contrast
  simpa only [contrast, sub_eq_add_neg, Pi.add_def,
    Pi.neg_def, Function.comp_def, id_eq, neg_zero, zero_add] using hn

theorem variance (G : EquationGround Ω Coord) (i : Fin 2) (t : ℝ≥0) :
    Var[contrast G i t; G.μ] = 2 * t := by
  rw [(law G i t).variance_eq, variance_id_gaussianReal]
  simp only [NNReal.coe_add]
  ring

theorem entering_independent (G : EquationGround Ω Coord) (i : Fin 2) (t : ℝ≥0)
    {X : Ω → ℝ} (entering : Measurable[G.filtration 0] X) :
    IndepFun X (contrast G i t) G.μ := by
  let hB : BrownianFiltration G.μ G.filtration G.brownian :=
    ⟨G.isBrownian, G.adapted, G.joint_independent, G.future_independent⟩
  have hi := hB.indepFun_future entering (H := fun f ↦
    f ((.inr (.inr (.inl (i,0,())))),t) -
      f ((.inr (.inr (.inl (i,1,())))),t))
    ((measurable_pi_apply _).sub (measurable_pi_apply _))
  apply hi.congr (ae_eq_refl X)
  filter_upwards [(G.isBrownian (.inr (.inr (.inl (i,0,()))))).eval_zero_ae_eq_zero,
    (G.isBrownian (.inr (.inr (.inl (i,1,()))))).eval_zero_ae_eq_zero] with ω hp hm
  simp only [contrast, zero_add, hp, hm, sub_zero]

theorem no_stationary_projection (G : EquationGround Ω Coord) (i : Fin 2)
    {t : ℝ≥0} (positive : 0 < t) {X : Ω → ℝ}
    (entering : Measurable[G.filtration 0] X) :
    ¬ IdentDistrib X (fun ω ↦ X ω + contrast G i t ω) G.μ G.μ := by
  let := G.probability
  exact not_identDistrib_add_gaussian
    ((entering.mono (G.filtration.le 0) le_rfl).aemeasurable)
    (entering_independent G i t entering) (law G i t) (by positivity)

set_option maxHeartbeats 1600000 in
-- Unfolding the native state's dependent coordinate adapters needs this budget.
theorem native_contrast (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) :
    ∀ᵐ ω ∂G.μ, ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      ((experiment true G hG H).supportHistory ω).v t i 0 () -
        ((experiment true G hG H).supportHistory ω).v t i 1 () =
          contrast G i t.toNNReal ω := by
  let E := experiment true G hG H
  filter_upwards [own_value_innovation true G hG H,
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hω hgood t ht i
  let R := E.supportHistory ω
  have hη (b : Fin 2) : R.data.η b = 1 := by
    change ((1 : ℚ) : ℝ) = 1
    norm_num
  have hp : R.data.η 0 ≠ 0 := by rw [hη]; norm_num
  have hm : R.data.η 1 ≠ 0 := by rw [hη]; norm_num
  have hk : ∀ z, R.data.response z 0 = R.data.response z 1 := fun _ ↦ rfl
  have he := actual_swap_contrast R t ht.1 i () 0 1 hp hm hk
  have hs : R.state 0 = 0 := physicalGlobal_state_zero R
  have htime : t.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr ht.2
  rw [hs] at he
  have hd (b : Fin 2) : R.driver t.toNNReal (.inr (.inr (.inl (i,b,())))) =
      E.ownPath t.toNNReal ω (.inr (.inr (.inl (i,b,())))) := E.own_driver_eq hgood _ _
  simp only [hd] at he
  rw [hω t.toNNReal htime i 0, hω t.toNNReal htime i 1] at he
  simp only [hη, div_one, mindValue, Pi.zero_apply, sub_self, sub_zero] at he
  change R.state t (.inr (.inr (.inl (i,0,())))) -
    R.state t (.inr (.inr (.inl (i,1,())))) = _
  exact he

end
end MindFormal.NullValueLaw
