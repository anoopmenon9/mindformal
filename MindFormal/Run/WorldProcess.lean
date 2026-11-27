import MindFormal.Run.NativeProcesses
import MindFormal.Run.CompleteRunConstantAmplitude
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}
  {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 02.12, D10: the constructed input reads its own strict-past record
on the common construction event, and is zero on its null complement. This
identity holds pointwise for every primitive solver datum and nonnegative time. -/
theorem constructed_input_formula (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    (t : ℝ≥0) (z : Ω) : (S.globalData z).input t =
    if S.Good z then strictPastInput S.world t
      (((S.globalData z).toFinite t).coupledHistory false).val z else 0 := by
  change (if S.Good z then S.world (max (t : ℝ) 0) (actionPast (max (t : ℝ) 0)
    (((S.globalData z).toFinite (t : ℝ).toNNReal).coupledHistory false).val) z else 0) = _
  have ht : (t : ℝ).toNNReal = t := by
    ext
    exact Real.coe_toNNReal _ t.coe_nonneg
  rw [max_eq_left t.coe_nonneg,ht]
  rfl

/-- 02.12, D10/D11: the actual input of any constructed
run is adapted. This composes the constructed own-history adaptation with
the world's history-progressiveness and the F0-measurable exceptional-set
extension. No adapted-input or adapted-endogenous-history premise is assumed. -/
theorem constructed_input_adapted (S : PhysicalNoiseData Ω N n T Λ J 𝒩) :
    Adapted S.filtration (fun t z ↦ (S.globalData z).input t) := by
  intro t
  have hh := (measurable_pi_apply false).comp
    ((physicalBrownian_adapted_stopping S).2.1 t)
  have hw : Measurable[S.filtration t] (fun z ↦ strictPastInput S.world t
      (((S.globalData z).toFinite t).coupledHistory false).val z) := by
    have htime : Measurable[S.filtration t] (fun _ : Ω ↦
        (⟨t,show t ≤ t from le_rfl⟩ : {s : ℝ≥0 // s ≤ t})) := measurable_const
    exact (S.causal.history_progressive t).comp
      ((htime.prodMk hh).prodMk measurable_id)
  have hg : MeasurableSet[S.filtration t] {z | S.Good z} :=
    S.filtration.mono (show (0 : ℝ≥0) ≤ t from zero_le) _ (physicalBrownian_good_measurable S)
  have hm : Measurable[S.filtration t] (fun z ↦ if S.Good z then
      strictPastInput S.world t (((S.globalData z).toFinite t).coupledHistory false).val z
      else (0 : Fin N → ℝ)) := hw.ite hg measurable_const
  convert hm using 1
  funext z
  exact constructed_input_formula S t z

/-- 02.12, D11: every total constructed input is nonnegative and locally
bounded. The proof fixes the endogenous history on a containing finite horizon
and uses the primitive world bound there, so no uniform bound over the solved
state or future history is postulated. Bad realizations already have zero input. -/
theorem constructed_input_physical (S : PhysicalNoiseData Ω N n T Λ J 𝒩) :
    (∀ t : ℝ≥0, ∀ z, 0 ≤ (S.globalData z).input t) ∧
    ∀ z, ∀ H : ℝ≥0, ∃ U : ℝ, 0 ≤ U ∧
      ∀ t ∈ Iic H, ‖(S.globalData z).input t‖ ≤ U := by
  constructor
  · intro t z
    rw [physicalGlobal_input_eq _ t t ⟨t.coe_nonneg,le_rfl⟩]
    simpa only [PhysicalWorld.input,max_eq_left t.coe_nonneg] using
      ((S.globalData z).toFinite t).world.nonnegative _
        (((S.globalData z).toFinite t).coupledHistory false).property t ⟨t.coe_nonneg,le_rfl⟩
  · intro z H
    let D := (S.globalData z).toFinite H
    obtain ⟨U,hU,hb⟩ := D.world.bounded (D.coupledHistory false).val
      (D.coupledHistory false).property
    refine ⟨U,hU,fun t ht ↦ ?_⟩
    rw [physicalGlobal_input_eq _ H t ⟨t.coe_nonneg,ht⟩]
    simpa only [PhysicalWorld.input,max_eq_left t.coe_nonneg] using hb t ⟨t.coe_nonneg,ht⟩

/-- 02.12, D10/D11: the own-action-history constructor supplies an
ordinary ProcessWorld. The hypotheses are precisely an admitted instance,
constant amplitudes, completed ground, constructed-kind world and measurable
physical start. Support on sensed contents follows from the original world;
adaptation/boundedness are derived. Group-member worlds may use ProcessWorld
directly without admitting the own-action constructor restriction. -/
def ConstructedWorld.toProcessWorld (I : EquationInstance N n T Λ J)
    (A : InstanceAdmission I) (Q : ConstantInstanceNoise I) (G : EquationGround Ω J)
    (hG : CompletedEquationGround G) (W : ConstructedWorld I G)
    (X : EquationStart G N n T Λ) : ProcessWorld I G where
  input := fun t z ↦
    ((admittedConstantData I A Q G hG W X).toPhysicalNoiseData.globalData z).input t
  adapted := constructed_input_adapted _
  nonnegative := (constructed_input_physical _).1
  off_sensed := by
    intro t z i hi
    let S := (admittedConstantData I A Q G hG W X).toPhysicalNoiseData
    change (S.globalData z).input t i = 0
    rw [constructed_input_formula]
    split_ifs
    · exact W.off_sensed z _ (((S.globalData z).toFinite t).coupledHistory false).property
        t t.coe_nonneg i hi
    · rfl
  locally_bounded := Filter.Eventually.of_forall (constructed_input_physical _).2

end
end MindFormal
