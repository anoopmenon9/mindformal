import MindFormal.Example.A617Judgment.EpisodeCalibrationConstruction
set_option linter.style.header false

/-! The constructive finite certificate is consumed on its original
native acquisition/blank/query experiment. Every outcome and the sum of
the fixed-unit readings use the same measurable success event. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω E H : Type*} [MeasurableSpace Ω] [Fintype E] [Fintype H]
    [Nonempty E] [Nonempty H] {N : ℕ} [NeZero N]

def calibrationUnit (R : Table E H) {label : E ⊕ H ≃ Fin N}
    (C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label)) : ℝ :=
  probabilityUnit (1/2-C.P.activity.g)
    (R.calibrationCoefficient (amplitude C.P C.D.U) C.P.rate) C.P.activity.σ

theorem finite_native_calibration (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (R : Table E H) (label : E ⊕ H ≃ Fin N) (hbal : R.Balanced)
    (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R label).Q i i)
    (clock : ClockRealization B q ((presentationGenerator R label).markLaw q hq hcap))
    {ε qfail : ℝ} (hε : 0 < ε) (hqfail : 0 < qfail) (initial : Fin N) :
    ∃ C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label),
      ∃ K : ℕ, ∃ hTK : (C.T : ℝ) < K,
      let H0 := C.T+C.J.Lq+C.J.H
      let s := calibrationUnit R C
      0 < s ∧ ∀ e : E,
        let W := programWorld C.P B q ((presentationGenerator R label).markLaw q hq hcap) clock
          C.D.U_pos.le C.J.Lq (show 0 < (C.T : ℝ) from C.T_pos) hTK initial (label (.inl e))
        let X := experimentWorld C.P B hB H0 W
        ∃ S : Set Ω, MeasurableSet S ∧ 1-qfail ≤ B.μ.real S ∧
          ∀ ω ∈ S, X.own.data.toPhysicalNoiseData.Good ω ∧ Clock.Simple (clock.sample ω) ∧
            (∀ t ∈ Icc (0 : ℝ) C.T, ∀ i j,
              |mindRelation ((X.supportHistory ω).state t) i j-
                learnedMatrix C.P (presentationGenerator R label) (presentationOccupancy R label)
                  C.D.U t i j| ≤ C.delta) ∧
            (∀ t ∈ Icc (0 : ℝ) (C.T+C.J.Lq+C.J.H), ∀ i,
              0 ≤ mindActivity ((X.supportHistory ω).state t) i ∧
                mindActivity ((X.supportHistory ω).state t) i ≤ C.J.X) ∧
            (∀ h, |mindActivity ((X.supportHistory ω).state (C.T+C.J.Lq+C.J.H))
                (label (.inr h))/s-R.P e h| < ε/(Fintype.card H : ℝ)) ∧
            |(∑ h, mindActivity ((X.supportHistory ω).state (C.T+C.J.Lq+C.J.H))
                (label (.inr h))/s)-1| < ε := by
  have hn : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨C,hpos,hprice,hsmall⟩ := finite_calibration_certificate R label q hq hcap
    (show 0 < ε/(Fintype.card H : ℝ) from div_pos hε hn) hqfail
  obtain ⟨K,hTK⟩ := exists_nat_gt (C.T : ℝ)
  refine ⟨C,K,hTK,?_⟩
  intro H0 s
  have hs : 0 < s := by
    dsimp only [s,calibrationUnit,probabilityUnit]
    have ha : 0 < 1/2-C.P.activity.g := sub_pos.mpr C.J.cutoff
    have hc := R.calibrationCoefficient_pos C.D.amplitude_pos C.P.rate_pos
    exact div_pos (mul_pos ha hc) (mul_pos (by norm_num) C.P.activity.σ_pos)
  refine ⟨hs,?_⟩
  intro e W X
  obtain ⟨S,hS,hp,hpoint⟩ := balanced_read_event C.P B hB H0 R label hbal q hq hcap clock
    C.T C.T_pos K hTK C.D C.J hpos (by rfl) initial e
  refine ⟨S,hS,(sub_le_sub_left hprice.le 1).trans hp,?_⟩
  intro ω hω
  obtain ⟨hg,hsimple,hrow,hact,hread,hsum⟩ := hpoint ω hω
  refine ⟨hg,hsimple,hrow,hact,(fun h ↦ (hread h).trans_lt (hsmall e)),?_⟩
  have hh := mul_lt_mul_of_pos_left (hsmall e) hn
  have he : (Fintype.card H : ℝ)*(ε/(Fintype.card H : ℝ)) = ε := by field_simp
  rw [he] at hh
  exact hsum.trans_lt hh

end
end MindFormal.A617Judgment.EpisodeFamily
