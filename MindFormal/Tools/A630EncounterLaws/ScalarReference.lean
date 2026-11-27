import MindFormal.Tools.A630EncounterLaws.ScalarGaussian

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology NNReal RealInnerProductSpace
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Primitive constants of the named averaged reset comparison. -/
structure ScalarReference where
  reset : ℝ
  traceRate : ℝ
  filterRate : ℝ
  horizon : ℝ
  cue : ℝ
  learning : ℝ
  duration : ℝ
  blank : ℝ
  reset_nonnegative : 0 ≤ reset
  traceRate_positive : 0 < traceRate
  filterRate_positive : 0 < filterRate
  horizon_positive : 0 < horizon
  cue_positive : 0 < cue
  learning_positive : 0 < learning
  duration_positive : 0 < duration
  blank_positive : 0 < blank

namespace ScalarReference
variable (P : ScalarReference) {C : Type*} [Fintype C] [Nonempty C]

def filter : ℝ := A617Choice.Training.filterG P.reset P.traceRate P.filterRate
def gain : ℝ := acquisitionGain P.reset P.traceRate P.filterRate P.horizon P.cue
def target (U : C → ℝ) : EuclideanSpace ℝ C :=
  WithLp.toLp 2 (acquisitionTarget P.reset P.traceRate P.filterRate P.horizon P.cue U)
def commonMoment : ℝ := P.cue^2/(Fintype.card C:ℝ)
def rhoPlus : ℝ := Real.exp (-P.learning*P.commonMoment (C:=C)*P.duration/P.horizon)
def rhoMinus : ℝ := Real.exp (-P.learning*(P.commonMoment (C:=C)*P.filter)*P.duration/P.horizon)
def rho (c₀ : C) : C → ℝ := scalarRetention c₀ (P.rhoPlus (C:=C)) (P.rhoMinus (C:=C))
def Q : Matrix C C ℝ := diagonal (fun _ ↦ P.blank^2)

omit [Fintype C] [Nonempty C] in
theorem filter_positive : 0<P.filter := by
  have hF : 0<A617Choice.Training.filterF P.reset P.traceRate P.filterRate := by
    unfold A617Choice.Training.filterF
    exact div_pos (mul_pos P.filterRate_positive P.traceRate_positive)
      (mul_pos (by linarith [P.reset_nonnegative,P.filterRate_positive])
        (by linarith [P.reset_nonnegative,P.traceRate_positive]))
  unfold filter A617Choice.Training.filterG
  exact div_pos (mul_pos hF (by linarith [P.reset_nonnegative,P.traceRate_positive,
    P.filterRate_positive])) (by linarith [P.traceRate_positive,P.filterRate_positive])

omit [Fintype C] [Nonempty C] in
theorem gain_positive : 0<P.gain := acquisitionGain_positive P.reset_nonnegative
  P.traceRate_positive P.filterRate_positive P.horizon_positive P.cue_positive

theorem retentions : (0<P.rhoPlus (C:=C) ∧ P.rhoPlus (C:=C)<1) ∧
    (0<P.rhoMinus (C:=C) ∧ P.rhoMinus (C:=C)<1) := by
  have hd : (0:ℝ)<Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hp : 0<P.commonMoment (C:=C) := div_pos (sq_pos_of_pos P.cue_positive) hd
  exact ⟨retention_exp P.learning_positive hp P.horizon_positive P.duration_positive,
    retention_exp P.learning_positive (mul_pos hp P.filter_positive)
      P.horizon_positive P.duration_positive⟩

theorem rho_nonnegative (c₀ i : C) : 0 ≤ P.rho c₀ i := by
  unfold rho scalarRetention
  split_ifs <;> exact le_of_lt (by first | exact P.retentions.1.1 | exact P.retentions.2.1)

theorem rho_lt_one (c₀ i : C) : P.rho c₀ i<1 := by
  unfold rho scalarRetention
  split_ifs <;> first | exact P.retentions.1.2 | exact P.retentions.2.2

omit [Fintype C] [Nonempty C] in
theorem Q_positive : (P.Q (C:=C)).PosSemidef :=
  posSemidef_diagonal_iff.mpr (fun _ ↦ sq_nonneg _)

omit [Nonempty C] in
theorem target_contrast (U : C → ℝ) (a d : C) :
    P.target U a-P.target U d=P.gain*(U a-U d) :=
  acquisitionTarget_contrast _ _ _ _ _ U a d

end ScalarReference
end
end MindFormal.A630EncounterLaws
