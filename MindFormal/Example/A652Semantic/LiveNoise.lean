import MindFormal.Example.A652Semantic.NeutralEvent
import MindFormal.Example.A652Semantic.LiveWorld

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A652Semantic
noncomputable section
open Set MeasureTheory A617Judgment A617Judgment.EpisodeFamily
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem core_matrix (P : Parameters) (c : Core) (j : Coord 4) :
    liveMatrix P (coreIndex 2 c) j=
      PageReductions.Flat.matrix (flat P) (coreIndex 1 c) j := by
  rcases c with ij | (i | i)
  · rfl
  · rfl
  · dsimp [liveMatrix,liveSource,liveScale,coreIndex,PageReductions.Flat.matrix]
    exact ite_self _

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The two experiments use identical original W/x/r drivers, proved from
their constant original loadings, rather than supplied as a coupling hold. -/
theorem core_driver_ae (P : Parameters) (ε α : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hα : 0 < α) (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) :
    let E := liveExperiment P ε α hε hε1 hα B hB H W
    let R := experimentWorld P B hB H W
    ∀ᵐ ω ∂B.μ, E.own.data.toPhysicalNoiseData.Good ω ∧
      R.own.data.toPhysicalNoiseData.Good ω ∧ ∀ t ≤ H,
        coreState ((E.supportHistory ω).driver t)=
          coreState ((R.supportHistory ω).driver t) := by
  intro E R
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
    physicalBrownian_good_ae R.own.data.toPhysicalNoiseData,
    E.ownPath_constant (liveConstant P ε α hε hα),
    R.ownPath_constant (constantNoise P)] with ω he hr hne hnr
  refine ⟨he,hr,fun t ht ↦ ?_⟩
  funext c
  change (E.supportHistory ω).driver t (coreIndex 2 c)=
    (R.supportHistory ω).driver t (coreIndex 1 c)
  rw [E.own_driver_eq he,R.own_driver_eq hr,hne t ht,hnr t ht]
  change loadedSum (liveMatrix P (coreIndex 2 c)) B.brownian t ω=
    loadedSum (PageReductions.Flat.matrix (flat P) (coreIndex 1 c)) B.brownian t ω
  congr 1
  funext j
  exact core_matrix P c j

variable (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (clock : ClockRealization B 1000001
      (pairedGenerator.markLaw 1000001 (by norm_num) paired_rate_cap))

def wordExperiment (A : BankChoice) (ε α : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hα : 0 < α) (w : Word) :=
  liveExperiment A.C.P ε α hε hε1 hα B hB (trialHorizon A.C)
    (neutralWorld B clock A w)

theorem word_input_bounds (A : BankChoice) (w : Word) (ω : Ω) (t : ℝ) :
    let u := wordInput B 1000001 _ clock A.C.D.U (episodeCap A.C) A.C.T 0 w ω t
    0 ≤ u ∧ ‖u‖ ≤ max A.C.D.U readSigma := by
  dsimp only
  have hU := A.C.D.U_pos.le
  have hc : 0 ≤ max A.C.D.U readSigma := hU.trans (le_max_left _ _)
  constructor
  · intro i
    unfold wordInput
    split_ifs
    · dsimp [trainInput,A617Judgment.Episodes.portSignal]
      split_ifs <;> positivity
    · exact (card_bounds A.C.T w t i).1
  · apply (pi_norm_le_iff_of_nonneg hc).mpr
    intro i
    unfold wordInput
    split_ifs
    · dsimp [trainInput,A617Judgment.Episodes.portSignal]
      split_ifs
      · simpa only [Real.norm_eq_abs,abs_of_nonneg hU] using le_max_left A.C.D.U readSigma
      · simpa using hc
    · rw [Real.norm_eq_abs,abs_of_nonneg (card_bounds A.C.T w t i).1]
      exact (card_bounds A.C.T w t i).2.trans (le_max_right _ _)

theorem live_input_bounds (A : BankChoice) (ε α : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hα : 0 < α) (w : Word) (ω : Ω)
    (hg : (wordExperiment B hB clock A ε α hε hε1 hα w).own.data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin 4) :
    let u := wordInput B 1000001 _ clock A.C.D.U (episodeCap A.C) A.C.T 0 w ω t i
    let x := ((wordExperiment B hB clock A ε α hε hε1 hα w).supportHistory ω).input t i
    u ≤ x ∧ x ≤ u+ε := by
  let E := wordExperiment B hB clock A ε α hε hε1 hα w
  let R := E.supportHistory ω
  let p := (t,actionPast t ((R.toFinite t.toNNReal).coupledHistory false).val)
  have hi : R.input t=wordInput B 1000001 _ clock A.C.D.U (episodeCap A.C) A.C.T 0 w ω t+
      actReturn ε p := by
    rw [physicalGlobal_input_eq R t.toNNReal t ⟨ht,by simp [Real.coe_toNNReal _ ht]⟩]
    unfold PhysicalWorld.input
    rw [max_eq_left ht]
    change (if E.own.data.toPhysicalNoiseData.Good ω then
      (liveWorld A.C.P ε α hε hα B (neutralWorld B clock A w)).world t _ ω else 0)=_
    rw [ite_eq_left hg]
    rfl
  change _ ≤ R.input t i ∧ R.input t i ≤ _
  rw [hi]
  constructor
  · exact le_add_of_nonneg_right (actReturn_bound hε.le _ i).1
  · exact add_le_add le_rfl (actReturn_bound hε.le p i).2

end
end MindFormal.A652Semantic
