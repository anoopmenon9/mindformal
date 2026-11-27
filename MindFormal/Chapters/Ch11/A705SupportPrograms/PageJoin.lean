import MindFormal.Example.A705SupportPrograms.PageAmplitude
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

/-! 25.7's join tags: acquisition followed by computation without a reset, the one amplitude
chosen before the run, and the fixed controller. -/
namespace MindFormal.A705SupportPrograms
noncomputable section
open Set MeasureTheory Page
open scoped NNReal

/-- 25.7, clause 3: the same controller acquires which of two addressed records to use by part 2's
teaching and then computes without resetting its learned state. The controller is 25.1's (PG3.1):
three contents, all sensed, primary and acting, two learned value elements with rates 1 and 2,
moving surprise gain `M ∈ [.005,.01)`, native IV focus and V acts, eighteen independent positive
innovations of amplitude `ς`, activity reflected at zero only, links and values unbounded, zero
start and empty event histories. Hypotheses: any taught address `k ∈ {B, C}` (`k ≠ 0`), the other
address `k'`; any records at the three addresses (each an interface that only presents operands
and copies returned bits), with a common gate cap and at least eight spare record slots; the
lesson's world (display `(600,0,0)` for one unit, `U_teach` at `k` for `10⁻⁸`, blank `.3`, probe
`(1,0,0)` until the first act or `.08`, `.001` returned to the most recent act); horizon `H` with
`3/2 ≤ H` and the chosen record's gate calendar inside it. Conclusion: on one event whose failure is
at most `24e^{-𝔟²/(3ς²)} + n·24e^{-10⁻⁶/(.4ς²)}` (`𝔟 = 10⁻⁹`, `n` the chosen record's gate count), V's
first act in the probe window is `k` itself, at some `τ₀ ∈ [t_probe, t_deadline]`, every earlier act
before blank age `.1`; at that act the learned relation `W_{kA} ≥ 21.82`; and from that same state,
with nothing reset, every later act `p+1+i` occurs at `τ₀ + (i+1)/5` and returns the reference bit
`i` of the record at `k` (the NOR of the operands it presents after the earlier bits). Exchanging the
lesson's address exchanges the act and the record executed, with the same probe and interface.
Supplied steps: none. -/
@[clause "25.7" 3]
theorem result_25_7_3_L706 {Ω : Type*} [MeasurableSpace Ω] (L : Lesson) {k' : Fin 3}
    (hk : L.taught ≠ 0) (hk' : k' ≠ 0) (hkk : L.taught ≠ k') (hslots : L.cap + 8 ≤ L.slots)
    (ς : ℝ) (hς : 0 < ς) (G : EquationGround Ω (PageFamily.Coord 3))
    (hG : CompletedEquationGround G) (H : ℝ≥0) (hH1 : (3 / 2 : ℝ≥0) ≤ H)
    (hH2 : tDead + (L.records L.taught).gates * (1 / 5) ≤ H) :
    let E := experiment L ς hς G hG H
    let n := (L.records L.taught).gates
    ∃ cert : Set Ω,
      G.μ.real certᶜ ≤ 24 * Real.exp (-(bPrep ^ 2 / (2 * ς ^ 2 * (3 / 2)))) +
        n * (24 * Real.exp (-((1 / 1000) ^ 2 / (2 * ς ^ 2 * (1 / 5))))) ∧
      ∀ ω ∈ cert, ∃ p τ0,
        ((((E).supportHistory ω).native H false).search p).event = some (τ0, L.taught) ∧
        τ0 ∈ Icc tProbe tDead ∧
        (∀ j < p, ∃ τ i, ((((E).supportHistory ω).native H false).search j).event = some (τ, i) ∧
          τ < tBlank + 1 / 10) ∧
        (2182 / 100 : ℝ) ≤ mindRelation (((E).supportHistory ω).state τ0) L.taught 0 ∧
        ∀ m ≤ n, ∃ c : ℕ → Fin 3,
          (∀ i < m, ((((E).supportHistory ω).native H false).search (p + 1 + i)).event =
            some (τ0 + (i + 1 : ℝ) * (1 / 5), c i)) ∧
          (List.range m).map (fun i ↦ c i == 2) = refBits (L.records L.taught) m := by
  intro E n
  have hH2' : tDead + n * (1 / 5) ≤ H := hH2
  exact ⟨joinCert L ς hς G hG H n, joinCert_price L ς hς G hG H n hH1 hH2',
    fun ω hω ↦ join_on_cert L ς hς G hG H hk hk' hkk hslots hH2 hω⟩

/-- 25.7, clause 6 (PG3.7): for any prescribed finite prefix (`n` gates) and tolerance
`0 < ε < 1`, one strictly positive amplitude, chosen before teaching and execution,
`ς = min{𝔟/√(2·1.5·log(96/ε)), .001/√(2·.2·log(96 max{1,n}/ε))}`, makes the preparation price at
most `ε/4` and the `n` gate prices at most `ε/4` together; so whenever the declared interface error
bill is at most `ε/2` the whole bill is at most `ε`, and with the exact interface (bill zero) the
lesson-and-computation run of clause 3 at this one amplitude fails with probability at most `ε/2`.
Nothing is tuned during the run. Supplied steps: none. -/
@[clause "25.7" 6]
theorem result_25_7_6_L706 (n : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let ς := pg37Amplitude n ε
    0 < ς ∧
      24 * Real.exp (-(bPrep ^ 2 / (2 * ς ^ 2 * (3 / 2)))) ≤ ε / 4 ∧
      n * (24 * Real.exp (-((1 / 1000) ^ 2 / (2 * ς ^ 2 * (1 / 5))))) ≤ ε / 4 ∧
      (∀ interface : ℝ, interface ≤ ε / 2 →
        24 * Real.exp (-(bPrep ^ 2 / (2 * ς ^ 2 * (3 / 2)))) +
          n * (24 * Real.exp (-((1 / 1000) ^ 2 / (2 * ς ^ 2 * (1 / 5))))) + interface ≤ ε) := by
  intro ς
  obtain ⟨p1, p2⟩ := bill_le_of_amp n hε0 hε1 (pg37Amplitude_pos n hε0 hε1) le_rfl
  exact ⟨pg37Amplitude_pos n hε0 hε1, p1, p2, fun I hI ↦ by linarith⟩

/-- 25.7, clause 7: the controller's contents and a chosen member's parameters are independent of
the program and its running time. For one amplitude `ς`, every lesson world (any taught address,
any records, any gate cap and slot count) and every horizon run the same three-content mind with two
value elements: the 25.1 bank's PG3.1 instance. Programs and their lengths change only the world's
records and calendar. Supplied steps: none. -/
@[clause "25.7" 7]
theorem result_25_7_7_L706 {Ω : Type*} [MeasurableSpace Ω] (ς : ℝ) (hς : 0 < ς)
    (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G) :
    ∀ (L L' : Lesson) (H H' : ℝ≥0),
      (experiment L ς hς G hG H).mind = (experiment L' ς hς G hG H').mind ∧
      (experiment L ς hς G hG H).mind = PageFamily.mind (PageBank.parameters ς hς) :=
  fun _ _ _ _ ↦ ⟨rfl, rfl⟩

end
end MindFormal.A705SupportPrograms
