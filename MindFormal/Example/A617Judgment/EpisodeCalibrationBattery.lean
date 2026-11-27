import MindFormal.Example.A617Judgment.EpisodeCommonNative
import MindFormal.Tools.A617Judgment.EpisodeBatteryProbability
set_option linter.style.header false

/-! All evidence preparations use one declared unit and one measurable
intersection event. Failure prices are added without independence. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω E H : Type*} [MeasurableSpace Ω] [Fintype E] [Fintype H]
    [Nonempty E] [Nonempty H] {N : ℕ} [NeZero N]

def NativeCalibrationBattery (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (R : Table E H) (label : E ⊕ H ≃ Fin N) (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R label).Q i i)
    (clock : ClockRealization B q ((presentationGenerator R label).markLaw q hq hcap))
    (C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label))
    (s ε qfail : ℝ) (initial : Fin N) : Prop :=
  ∃ K : ℕ, ∃ hTK : (C.T : ℝ) < K,
    let H0 := C.T+C.J.Lq+C.J.H
    ∃ S : Set Ω, MeasurableSet S ∧ 1-qfail ≤ B.μ.real S ∧
      ∀ e : E,
      let W := programWorld C.P B q ((presentationGenerator R label).markLaw q hq hcap) clock
        C.D.U_pos.le C.J.Lq (show 0 < (C.T : ℝ) from C.T_pos) hTK initial (label (.inl e))
      let X := experimentWorld C.P B hB H0 W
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


omit [Nonempty H] [NeZero N] in
theorem native_battery_of_reads
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (R : Table E H) (label : E ⊕ H ≃ Fin N)
    (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R label).Q i i)
    (clock : ClockRealization B q ((presentationGenerator R label).markLaw q hq hcap))
    (C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label))
    (s ε qfail : ℝ) (initial : Fin N)
    (hr : NativeCalibrationRead B hB R label q hq hcap clock C s ε
      (qfail / (Fintype.card E : ℝ)) initial) :
    NativeCalibrationBattery B hB R label q hq hcap clock C s ε qfail initial := by
  let := B.probability
  obtain ⟨K,hTK,hqueries⟩ := hr
  choose S hS hp hpoint using hqueries
  obtain ⟨hm,hpall⟩ := finite_intersection_probability B.μ S hS
    (fun _ ↦ qfail/(Fintype.card E : ℝ)) hp
  have hn : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne (Fintype.card E))
  have hsum : (∑ _ : E, qfail/(Fintype.card E : ℝ)) = qfail := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp
  rw [hsum] at hpall
  refine ⟨K,hTK,⋂ e, S e,hm,hpall,?_⟩
  intro e W X ω hω
  exact hpoint e ω ((Set.mem_iInter.mp hω) e)

theorem finite_common_native_battery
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
          C.D.U = U ∧ calibrationUnit R C = s ∧
          (Fintype.card E : ℝ)*C.price q < qfail ∧
          NativeCalibrationBattery B hB R label q hq hcap clock C s ε qfail initial := by
  have hn : 0 < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨P,U,s,hU,hs,hsform,hcommon⟩ := finite_common_native_calibration B hB R0 label hε
    (div_pos hqfail hn) initial
  refine ⟨P,U,s,hU,hs,hsform,?_⟩
  intro R hRa hRb hbal q hq hcap clock
  obtain ⟨C,hσ,hg,hr,hCU,hunit,hprice,hread⟩ := hcommon R hRa hRb hbal q hq hcap clock
  have hbill := mul_lt_mul_of_pos_left hprice hn
  have he : (Fintype.card E : ℝ)*(qfail / (Fintype.card E : ℝ)) = qfail := by field_simp
  rw [he] at hbill
  exact ⟨C,hσ,hg,hr,hCU,hunit,hbill,
    native_battery_of_reads B hB R label q hq hcap clock C s ε qfail initial hread⟩

end
end MindFormal.A617Judgment.EpisodeFamily
