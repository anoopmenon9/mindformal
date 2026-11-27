import MindFormal.Chapters.Ch16.A705SupportPrograms.GamesNative

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.38's bill on the 25.7 join: a native participant is the PG3.1 controller taught an address by
25.7's lesson, the record there holding a prepared text; its submitted symbol is read from its own
native record. An arm's payment is a function of its participants' submitted symbols; its
certificate is the intersection of the participants' join certificates, each priced by SD24. -/
namespace MindFormal.A753ReadRepairs
noncomputable section
open Set MeasureTheory MindFormal.A705SupportPrograms MindFormal.A705SupportPrograms.Page
open scoped NNReal

/-- A native participant on the machine `M`: the PG3.1 controller taught address `taught ≠ 0` by
25.7's lesson, whose record there is `M`'s compiled program from the prepared text `text` for
`steps` transitions. -/
structure TextPart {Q Γ : Type*} [Fintype Q] [Fintype Γ] [Nonempty Q] [Nonempty Γ]
    (M : Machine Q Γ) where
  text : Machine.Config Q Γ
  steps : ℕ
  taught : Fin 3
  taught_ne : taught ≠ 0
  recB : Interface
  recC : Interface
  record : (textLesson taught recB recC).records taught = machineRecord M text steps

namespace TextPart
variable {Q Γ : Type*} [Fintype Q] [Fintype Γ] [Nonempty Q] [Nonempty Γ] {M : Machine Q Γ}

/-- The participant's lesson world. -/
def lesson (p : TextPart M) : Lesson := textLesson p.taught p.recB p.recC

/-- The participant's native gate count. -/
def gates (p : TextPart M) : ℕ := p.steps * M.program.length

/-- The reference symbol: the prepared text's answer after its transitions. -/
def ref (p : TextPart M) : Γ := (M.step^[p.steps] p.text).tape (M.step^[p.steps] p.text).head

/-- The submitted symbol, read from the participant's own native record. -/
def word {Ω : Type*} [MeasurableSpace Ω] (p : TextPart M) (ς : ℝ) (hς : 0 < ς)
    (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0)
    (ω : Ω) : Γ :=
  partSymbol M p.text p.gates p.lesson ς hς G hG H ω

end TextPart

/-- SD24 in its printed form is the join's bill. -/
theorem joinBill_eq_sd24 (ς : ℝ) (n : ℕ) :
    joinBill ς n = 24 * Real.exp (-(1 / 10 ^ 18) / (3 * ς ^ 2)) +
      24 * n * Real.exp (-(1 / 10 ^ 6) / (2 / 5 * ς ^ 2)) := by
  unfold joinBill bPrep
  have e1 : -((1 / 10 ^ 9 : ℝ) ^ 2 / (2 * ς ^ 2 * (3 / 2))) = -(1 / 10 ^ 18) / (3 * ς ^ 2) := by
    ring
  have e2 : -((1 / 1000 : ℝ) ^ 2 / (2 * ς ^ 2 * (1 / 5))) = -(1 / 10 ^ 6) / (2 / 5 * ς ^ 2) := by
    ring
  rw [e1, e2]
  ring

/-- PG3.7's amplitude in its printed form. -/
theorem pg37Amplitude_eq (n : ℕ) (ε : ℝ) :
    pg37Amplitude n ε = min ((1 / 10 ^ 9) / Real.sqrt (3 * Real.log (96 / ε)))
      ((1 / 1000) / Real.sqrt (2 / 5 * Real.log (96 * max 1 (n : ℝ) / ε))) := rfl

/-- One arm of native participants: its certificate, priced by the participants' SD24 bills,
binds every submitted symbol to its reference, and the arm's expected payment is within the payment
range times that bill of the reference payment. -/
theorem native_arm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ς : ℝ) (hς : 0 < ς) (H : ℝ≥0) (hH1 : (3 / 2 : ℝ≥0) ≤ H)
    {Q Γ : Type*} [Fintype Q] [Fintype Γ] [Nonempty Q] [Nonempty Γ] [MeasurableSpace Γ]
    [MeasurableSingletonClass Γ] {M : Machine Q Γ} {P : ℕ} (part : Fin P → TextPart M)
    (G : Fin P → EquationGround Ω (PageFamily.Coord 3)) (hG : ∀ a, CompletedEquationGround (G a))
    (hμ : ∀ a, (G a).μ = μ) (hH2 : ∀ a, tDead + ((part a).gates : ℝ) * (1 / 5) ≤ H)
    (f : (Fin P → Γ) → ℝ) {R : ℝ} (hf : ∀ w, f w ∈ Icc 0 R) :
    (∃ cert : Set Ω, μ.real certᶜ ≤ ∑ a, joinBill ς (part a).gates ∧
      ∀ ω ∈ cert, ∀ a, (part a).word ς hς (G a) (hG a) H ω = (part a).ref) ∧
    |∫ ω, f (fun a ↦ (part a).word ς hς (G a) (hG a) H ω) ∂μ - f (fun a ↦ (part a).ref)| ≤
      R * ∑ a, joinBill ς (part a).gates := by
  have hc (a : Fin P) := part_cert M (part a).text (part a).steps (part a).taught (part a).taught_ne
    (part a).recB (part a).recC (part a).record ς hς (G a) (hG a) H hH1 (hH2 a)
  let C : Fin P → Set Ω := fun a ↦
    joinCert (part a).lesson ς hς (G a) (hG a) H (part a).gates
  have hfail : μ.real (⋂ a, C a)ᶜ ≤ ∑ a, joinBill ς (part a).gates := by
    rw [compl_iInter]
    refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    have h := (hc a).1
    rw [hμ] at h
    exact h
  have hon : ∀ ω ∈ ⋂ a, C a, ∀ a, (part a).word ς hς (G a) (hG a) H ω = (part a).ref := by
    intro ω hω a
    exact (hc a).2 ω (mem_iInter.mp hω a) (part a).steps le_rfl
  refine ⟨⟨⋂ a, C a, hfail, hon⟩, ?_⟩
  have hw (a : Fin P) : Measurable ((part a).word ς hς (G a) (hG a) H) :=
    partSymbol_measurable M (part a).text (part a).gates (part a).lesson ς hς (G a) (hG a) H
  have hpay : Measurable fun ω ↦ f (fun a ↦ (part a).word ς hς (G a) (hG a) H ω) :=
    (measurable_of_finite f).comp (Measurable.of_eval hw)
  refine pop_transfer μ _ hpay (fun ω ↦ by rw [zero_add]; exact hf _) (by rw [zero_add]; exact hf _)
    (⋂ a, C a) hfail fun ω hω ↦ ?_
  exact congrArg f (funext fun a ↦ hon ω hω a)

end
end MindFormal.A753ReadRepairs
