import MindFormal.Example.ChanceControls.Incidence
import MindFormal.Example.ChanceControls.Termination
import MindFormal.Chapters.Ch13.ChanceControls.Numerics
set_option linter.style.header false

/-! The complete finite compatible attribute family for PC1's three
remaining identification/control clauses. Every response law below is
defined from the admitted original run and its preceding native history. -/
namespace MindFormal.ChanceControls
noncomputable section
open Set MeasureTheory Native Protocol
open scoped NNReal

def RequiredCoordinate : Native.Coord → Prop
  | .inr (.inr (.inr _)) => False
  | _ => True

theorem required_noise_positive (c : Native.Coord) (hc : RequiredCoordinate c)
    (s : MindState Native.Content 2 Unit Unit) (u q : Native.Content → ℝ) :
    0 < Native.mind.amplitude (s,u,q) c c := by
  change 0 < Native.small*(Native.loading c c : ℝ)
  rcases c with c | (c | (c | c))
  · simpa [Native.loading] using Native.small_pos
  · simpa [Native.loading] using Native.small_pos
  · simpa [Native.loading] using Native.small_pos
  · exact False.elim hc

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Native.Coord) (hG : CompletedEquationGround G)

/-- A full construction certificate, with no successful event or supplied
response law as a hypothesis. The finite parameters and all experiments
are the literal definitions in the imported family. -/
structure ConstructedControls : Prop where
  admitted : InstanceAdmission Native.mind
  scale : 0 < Native.small
  noisy : ∀ c, RequiredCoordinate c → ∀ s u q,
    0 < Native.mind.amplitude (s,u,q) c c
  nonconstant : Native.mind.gain (fun _ _ ↦ 0) < Native.mind.gain (fun _ _ ↦ 1)
  no_option_links : ∀ z : Native.Preparation, ∀ i j : Fin 2,
    mindRelation (Native.start z).val (Native.command i) (Native.command j) = 0
  requirements : ∀ z : Fin 2, ∀ q : Fin 3,
    0 < Arithmetic.scoreAllowance ∧ Arithmetic.scoreAllowance < 1/20 ∧
    1/20+Arithmetic.scoreAllowance <
      Arithmetic.curve 1 (Arithmetic.target z q (Arithmetic.controlWinner z q)) 0 1 ∧
    ∀ j, j ≠ Arithmetic.controlWinner z q →
      (1/20+Arithmetic.scoreAllowance)*Arithmetic.target z q j <
        (1/20-Arithmetic.scoreAllowance)*Arithmetic.target z q (Arithmetic.controlWinner z q)
  joint : ∃ good : Set Ω, MeasurableSet good ∧ 99/100 < G.μ.real good ∧
    ∀ ω ∈ good, ∀ z : Native.Preparation, ∀ p : Protocol.Plan,
      Native.GoodRun G hG z p ω ∧
      (∀ j : Protocol.Trial, ∃ t ∈ Icc (Protocol.queryStart j) (Protocol.queryStart j+1),
        ∃ i : Fin 2, (Native.experiment G hG z p).supportRecord Native.horizon false j.val ω =
          (t, Sum.inl (Native.command i))) ∧
      ((((Native.experiment G hG z p).supportHistory ω).native
        Native.horizon false).search 400).event = none ∧
      (z ≠ 3 → ∀ j : Protocol.Trial, ∀ q : Fin 3,
        Protocol.pair p j = q.castAdd 7 →
        ω ∈ Native.reply G hG z p j (Arithmetic.controlWinner (Native.control z) q)) ∧
      (z = 3 → ∀ j : Protocol.Trial, ∀ q : Fin 3,
        Protocol.pair p j = q.castAdd 7 → ω ∈ Native.reply G hG z p j 0)
  laws : (∀ z : Native.Preparation, z ≠ 3 → ∀ q : Fin 3,
      99/100 ≤ Native.responseLaw G hG z q (Arithmetic.controlWinner (Native.control z) q)) ∧
    (∀ q : Fin 3, 99/100 ≤ Native.responseLaw G hG 3 q 0) ∧
    Native.responseLaw G hG 1 2 1 ≤ 1/100 ∧ Native.responseLaw G hG 3 2 1 ≤ 1/100
  measured : ∀ z p j i, MeasurableSet (Native.reply G hG z p j i)
  payment_room : ∀ p s, Protocol.queryStart (Protocol.selected p s)+1 < Protocol.paymentTime s ∧
    Protocol.paymentTime s+1 < (Native.horizon : ℝ)
  supplied_information : ∀ p : Protocol.Plan,
    Native.presentation 0 p = Native.presentation 1 p ∧
      Native.presentation 2 p = Native.presentation 3 p
  indicator_measurable : Measurable (Native.cyclicIndicator G hG)
  population : ∀ μ : Measure Native.Preparation,
    Native.populationFraction G hG μ = μ.real {z | Native.cyclicMajority G hG z}
  different : Native.populationFraction G hG (Measure.dirac (0 : Native.Preparation)) = 1 ∧
    Native.populationFraction G hG (Measure.dirac (1 : Native.Preparation)) = 0
  numeral_controls : Native.cyclicMajority G hG 2 ∧ ¬ Native.cyclicMajority G hG 3
  additive_calibration : ∀ p j q, Protocol.pair p j = q.castAdd 7 →
    ∀ s i, normalizedTarget (3/5) (1/10) (Native.idealInputs 3 (Native.support p j true) s)
      (Native.command (Protocol.position (Protocol.side p j) i)) = Arithmetic.scalarTarget q i

theorem constructed_controls : ConstructedControls G hG := by
  refine {
    admitted := Native.admission
    scale := Native.small_pos
    noisy := required_noise_positive
    nonconstant := Native.gain_nonconstant
    no_option_links := Native.no_option_links
    requirements := Arithmetic.race_margins
    joint := ?_
    laws := Native.classified_laws G hG
    measured := Native.reply_measurable G hG
    payment_room := Protocol.payment_after
    supplied_information := Native.same_presentations
    indicator_measurable := Native.cyclicIndicator_measurable G hG
    population := Native.population_integral G hG
    different := Native.different_preparation_fractions G hG
    numeral_controls := (Native.classified_controls G hG).2.2
    additive_calibration := Native.scalar_calibration }
  obtain ⟨good,hm,hp,hgood⟩ := Native.common_event G hG
  refine ⟨good,hm,hp,fun ω hω z p ↦ ?_⟩
  have hw := hgood ω hω z p
  refine ⟨hw,Native.native_records G hG z p ω hw,Native.native_terminated G hG z p ω hw,?_,?_⟩
  · intro hz j q hq
    exact Native.good_reply G hG z hz p j q hq hw
  · rintro rfl j q hq
    exact Native.scalar_good_reply G hG p j q hq hw

end
end MindFormal.ChanceControls
