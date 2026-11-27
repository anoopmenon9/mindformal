import MindFormal.Example.SymmetricZeroTarget.Relations
import MindFormal.Run.ActualScalarPaths
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.SymmetricZeroTarget
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

theorem equal_inputs (P : Parameters) (z : State) (u : ℝ)
    (hr : mindTrace z 0 = mindTrace z 1)
    (hW : ∀ i j, mindRelation z i j = mindRelation z 0 0) :
    assembledInputs (canonicalPresenceData (mind P).drift) (fun _ ↦ u) 0 z 0 =
      assembledInputs (canonicalPresenceData (mind P).drift) (fun _ ↦ u) 0 z 1 := by
  unfold assembledInputs rawInput
  congr 1
  change u+P.γD*0+P.γR*mindTrace z 0 ()+_ =
    u+P.γD*0+P.γR*mindTrace z 1 ()+_
  rw [congrFun hr ()]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [hW 0 j,hW 1 j]

theorem equal_pool_share (P : Parameters) (J : Fin 2 → ℝ) (he : J 0 = J 1)
    (hJ : ∀ i, 0 ≤ J i) (i : Fin 2) :
    J i / pool P.activity.σ J < 1/2 := by
  have hi : J i = J 0 := by
    fin_cases i
    · rfl
    · exact he.symm
  have hp := pool_pos _ _ P.activity.σ_pos hJ
  apply (div_lt_iff₀ hp).mpr
  rw [hi]
  simp only [pool,Fin.sum_univ_two,← he]
  linarith [P.activity.σ_pos]

theorem ae_targets_zero (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 2,
      normalizedTarget P.activity.σ P.activity.g
        (assembledInputs (global P G hG ω).data ((global P G hG ω).input t)
          ((global P G hG ω).pulse t) ((global P G hG ω).state t)) i = 0 := by
  filter_upwards [ae_fields P G hG,ae_content_symmetry P G hG,ae_all_relations P G hG]
    with ω hω hs hW t ht i
  have hu : (global P G hG ω).input t = fun _ ↦ P.input t := by
    unfold PhysicalGlobalData.input
    rw [hω.2,max_eq_left ht]
  rw [hu,pulse_zero]
  let J := assembledInputs (global P G hG ω).data (fun _ ↦ P.input t) 0
    ((global P G hG ω).state t)
  have he : J 0 = J 1 := equal_inputs P _ _ (hs t ht).2.1 (hW t ht)
  have hn : ∀ i, 0 ≤ J i := fun _ ↦ (mind P).drift.transform.nonneg _
  exact max_eq_right (by linarith [equal_pool_share P J he hn i,P.g_half])

/-- The actual activity equals the existing zero-target reflected scalar solver
on every finite horizon, with its own initial zero and its own loaded source. -/
theorem ae_scalar_identity (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ H : ℝ≥0, ∀ i : Fin 2,
      actualScalarPath (data P G hG).toPhysicalNoiseData H i ω =
        actualScalarOU (data P G hG).toPhysicalNoiseData H i 0 ω := by
  filter_upwards [ae_targets_zero P G hG] with ω hω H i
  ext t
  have hb (s : HorizonTime (H:ℝ)) :
      ((global P G hG ω).toFinite H).scalarTarget
        ((global P G hG ω).toFinite H).coupledHistory i s = 0 := by
    have hz := hω s s.2.1 i
    rw [physicalGlobal_input_eq _ H s s.2,physicalGlobal_state_eq _ H s s.2] at hz
    have hp := funext (physicalGlobal_pulse_eq (global P G hG ω) H s s.2)
    rw [hp] at hz
    exact hz
  have hh := actualScalar_comparison (data P G hG).toPhysicalNoiseData H i ω t
    (lo := 0) (hi := 0) (fun s _ ↦ by
      change 0 ≤ ((global P G hG ω).toFinite H).scalarTarget
        ((global P G hG ω).toFinite H).coupledHistory i s ∧
        ((global P G hG ω).toFinite H).scalarTarget
        ((global P G hG ω).toFinite H).coupledHistory i s ≤ 0
      rw [hb s]
      exact ⟨le_rfl,le_rfl⟩)
  exact le_antisymm hh.2 hh.1

end
end MindFormal.SymmetricZeroTarget
