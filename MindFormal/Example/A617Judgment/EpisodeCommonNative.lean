import MindFormal.Example.A617Judgment.EpisodeCommonCalibration
import MindFormal.Example.A617Judgment.EpisodeFiniteCalibration
set_option linter.style.header false

namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω E H : Type*} [MeasurableSpace Ω] [Fintype E] [Fintype H]
    [Nonempty E] [Nonempty H] {N : ℕ} [NeZero N]

def NativeCalibrationRead (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (R : Table E H) (label : E ⊕ H ≃ Fin N) (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R label).Q i i)
    (clock : ClockRealization B q ((presentationGenerator R label).markLaw q hq hcap))
    (C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label))
    (s ε qfail : ℝ) (initial : Fin N) : Prop :=
  ∃ K : ℕ, ∃ hTK : (C.T : ℝ) < K,
    let H0 := C.T+C.J.Lq+C.J.H
    ∀ e : E,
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
              (label (.inr h))/s)-1| < ε

theorem native_calibration_of_certificate
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (R : Table E H) (label : E ⊕ H ≃ Fin N) (hbal : R.Balanced)
    (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R label).Q i i)
    (clock : ClockRealization B q ((presentationGenerator R label).markLaw q hq hcap))
    (C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label))
    (hpos : ∀ i j, 0 ≤ C.G i j) {s ε qfail : ℝ}
    (hs : calibrationUnit R C = s) (hprice : C.price q < qfail)
    (hsmall : ∀ e, balancedReadError C.P R label C.D.U C.G C.J.M C.J.H C.Ex e <
      ε / (Fintype.card H : ℝ)) (initial : Fin N) :
    NativeCalibrationRead B hB R label q hq hcap clock C s ε qfail initial := by
  obtain ⟨K,hTK⟩ := exists_nat_gt (C.T : ℝ)
  refine ⟨K,hTK,?_⟩
  intro H0 e W X
  obtain ⟨S,hS,hp,hpoint⟩ := balanced_read_event C.P B hB H0 R label hbal q hq hcap clock
    C.T C.T_pos K hTK C.D C.J hpos (by rfl) initial e
  refine ⟨S,hS,(sub_le_sub_left hprice.le 1).trans hp,?_⟩
  intro ω hω
  obtain ⟨hg,hsimple,hrow,hact,hread,hsum⟩ := hpoint ω hω
  have hunit : probabilityUnit (1/2-C.P.activity.g)
      (R.calibrationCoefficient (amplitude C.P C.D.U) C.P.rate) C.P.activity.σ = s := hs
  rw [hunit] at hread hsum
  refine ⟨hg,hsimple,hrow,hact,(fun h ↦ (hread h).trans_lt (hsmall e)),?_⟩
  have hn : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  have hh := mul_lt_mul_of_pos_left (hsmall e) hn
  have he : (Fintype.card H : ℝ)*(ε/(Fintype.card H : ℝ)) = ε := by field_simp
  rw [he] at hh
  exact hsum.trans_lt hh

theorem finite_common_native_calibration
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (R0 : Table E H) (label : E ⊕ H ≃ Fin N)
    {ε qfail : ℝ} (hε : 0 < ε) (hqfail : 0 < qfail) (initial : Fin N) :
    ∃ P : Parameters, ∃ U s : ℝ, 0 < U ∧ 0 < s ∧
      s = probabilityUnit (1/2-P.activity.g)
        (R0.calibrationCoefficient (amplitude P U) P.rate) P.activity.σ ∧
      ∀ (R : Table E H), R.a = R0.a → R.b = R0.b → R.Balanced →
        ∀ (q : ℝ≥0) (hq : 0 < (q : ℝ))
          (hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R label).Q i i)
          (clock : ClockRealization B q ((presentationGenerator R label).markLaw q hq hcap)),
        ∃ C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label),
          C.P.activity.σ = P.activity.σ ∧ C.P.activity.g = P.activity.g ∧ C.P.rate = P.rate ∧
          C.D.U = U ∧ calibrationUnit R C = s ∧ C.price q < qfail ∧
          NativeCalibrationRead B hB R label q hq hcap clock C s ε qfail initial := by
  have hn : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨P,U,hU,hA,hcut,hcommon⟩ := finite_common_calibration R0 label (div_pos hε hn)
  let s := probabilityUnit (1/2-P.activity.g)
    (R0.calibrationCoefficient (amplitude P U) P.rate) P.activity.σ
  have hs : 0 < s := by
    dsimp only [s,probabilityUnit]
    exact div_pos (mul_pos (sub_pos.mpr hcut) (R0.calibrationCoefficient_pos hA P.rate_pos))
      (mul_pos (by norm_num) P.activity.σ_pos)
  refine ⟨P,U,s,hU,hs,rfl,?_⟩
  intro R hRa hRb hbal q hq hcap clock
  obtain ⟨C,hσ,hg,hr,hCU,hpos,hprice,hsmall⟩ :=
    hcommon R hRa hRb hbal q hq hcap qfail hqfail
  have hunit : calibrationUnit R C = s := by
    dsimp only [calibrationUnit,s,probabilityUnit,amplitude,Table.calibrationCoefficient]
    rw [hσ,hg,hr,hCU,hRa,hRb]
  exact ⟨C,hσ,hg,hr,hCU,hunit,hprice,
    native_calibration_of_certificate B hB R label hbal q hq hcap clock C
      hpos hunit hprice hsmall initial⟩

end
end MindFormal.A617Judgment.EpisodeFamily
