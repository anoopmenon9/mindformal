import MindTag
import MindFormal.Example.A595Trade.Consequential
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set
open scoped NNReal
open Exclusion
variable {Ω : Type*} [MeasurableSpace Ω]

/-- 18.33.3, L596. P: the explicit TR3.3 finite four-source family with
contents z,Q0,Q1, two vector value kinds, horizon 1, trace rates 1 and 2,
activity floor zero and unbounded W/v, equal physical start and shared
family drivers. H: ε>0 (hence in particular the printed 0<ε<1/10 family)
and a completed independent standard four-Brownian ground. C: the actual
constructed complete I–III/D4/IV/V run exists, every activity/link/value
coordinate has nonzero innovation, gain is positive and nonconstant,
and the actual native IV/V events at each integer release select z/Q0.
Its strict-past V-act parity changes the bounded input at z between 1 and
2, with identical positive Q inputs. Q1 remains available and qualified
at every physical time yet is emitted with probability zero. Both relation
writers, the global surprise gain, unequal kind rates, opposing output
value orientations, native focus pulses and returned delivery all operate;
symmetry is proved by physical uniqueness, never supplied as a history. -/
@[clause "18.33" 3]
theorem result_18_33_3_L596 {ε : ℝ} (hε : 0 < ε)
    (G : EquationGround Ω (Fin 4)) (hG : CompletedEquationGround G) :
    (data hε G hG).toPhysicalBrownianData.EvaluatedCompleteRun ∧
    (∀ z : InstanceArguments 3 2 Unit (Fin 2),
      (∀ i, (mind ε).amplitude z (.inr (.inl i)) (source (.inr (.inl i))) = ε) ∧
      (∀ i j, (mind ε).amplitude z (.inl (i,j)) (source (.inl (i,j))) = ε) ∧
      (∀ i b, (mind ε).amplitude z (.inr (.inr (.inl (i,b,()))))
        (source (.inr (.inr (.inl (i,b,()))))) = ε) ∧ 0 < ε) ∧
    gain ε 0 < gain ε (fun _ _ ↦ 1) ∧
    (∀ᵐ ω ∂G.μ, ∀ k : ℕ,
      (run hε G hG ω).event true k = some ((k : ℝ),0) ∧
      (run hε G hG ω).event false k = some ((k : ℝ),1)) ∧
    (∀ᵐ ω ∂G.μ, ∀ k : ℕ,
      (run hε G hG ω).input k 0 = 1 + (k%2:ℕ) ∧
      (∀ i : Fin 3, i ≠ 0 → (run hε G hG ω).input k i = 1)) ∧
    (∀ ω t, 0 ≤ (run hε G hG ω).reads.guards false ((run hε G hG ω).realPath t) 2) ∧
    G.μ {ω | ∃ k t, (run hε G hG ω).event false k = some (t,2)} = 0 := by
  refine ⟨?_, noise_every_coordinate hε, gain_nonconstant hε, actual_calendar hε G hG,
    actual_input_parity hε G hG, ?_, excluded_quote_probability hε G hG⟩
  · exact admitted_complete_run (mind ε) (admission hε) (constantNoise ε) G hG
      (world ε G) ⟨fun _ ↦ start, measurable_const⟩
  · intro ω t
    exact action_qualified (run hε G hG ω) rfl t 2 (by decide)

/-- 18.33.4, L596. P/H: any completed independent four-source Brownian
ground. C: the explicit ε=1/20 admitted all-moving construction has nonzero
activity, relation and both value-kind innovations everywhere, while its
present and always qualified output Q1 has zero probability of ever being
emitted. Thus coordinatewise nonzero innovation does not imply positive
probability for every represented quote. No quiet-focus, frozen gain,
independent-output-noise or externally randomized quoting policy is used. -/
@[clause "18.33" 4]
theorem result_18_33_4_L596 (G : EquationGround Ω (Fin 4)) (hG : CompletedEquationGround G) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ε < 1/10 ∧
      (data hε G hG).toPhysicalBrownianData.EvaluatedCompleteRun ∧
      (∀ z : InstanceArguments 3 2 Unit (Fin 2),
        (∀ i, (mind ε).amplitude z (.inr (.inl i)) (source (.inr (.inl i))) = ε) ∧
        (∀ i j, (mind ε).amplitude z (.inl (i,j)) (source (.inl (i,j))) = ε) ∧
        (∀ i b, (mind ε).amplitude z (.inr (.inr (.inl (i,b,()))))
          (source (.inr (.inr (.inl (i,b,()))))) = ε) ∧ 0 < ε) ∧
      (∀ ω t, 0 ≤ (run hε G hG ω).reads.guards false ((run hε G hG ω).realPath t) 2) ∧
      ¬ 0 < G.μ {ω | ∃ k t, (run hε G hG ω).event false k = some (t,2)} := by
  have hε : (0 : ℝ) < 1/20 := by norm_num
  have h := result_18_33_3_L596 hε G hG
  refine ⟨1/20,hε,by norm_num,h.1,h.2.1,h.2.2.2.2.2.1,?_⟩
  rw [h.2.2.2.2.2.2]
  exact lt_irrefl _

end
end MindFormal.A595Trade
