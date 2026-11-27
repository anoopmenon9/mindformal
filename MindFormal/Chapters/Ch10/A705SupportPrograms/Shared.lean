import MindFormal.Example.A705SupportPrograms.SharedFormation
import MindFormal.Example.A705SupportPrograms.SharedRuntime
import MindFormal.Chapters.Ch10.Rules
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

/-! 06.14's and 06.16's experiments on 02.1's shared completion: the three preparations with one
word interface, and one fixed 197-NOR passive-store program for every runtime setting. -/
namespace MindFormal.A705SupportPrograms
noncomputable section
open Set MeasureTheory Shared
open scoped NNReal
open A617PaperConsumers.Formation (Word ready horizon preparation wordInput readTime)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 06.14, clause 1: one admitted shared completion with three specified preparations, an
identical future query interface and the original innovations. For any completed original
Brownian ground `B`, all forty-five experiments (three preparations, fifteen words) run one mind:
02.1's shared completion (six contents, constant gain `.01`, equal value rates `10⁻⁶`, action bar
`.3`), admitted, with the fifty-four original innovations each of amplitude `5·10⁻⁸ > 0`, on the
same ground from the same native start. On the solver's full-measure set the received input is the
preparation before `T₀ = 14010` and the word interface from `T₀`: naive quiet; retained `A = B = 100`
on `[0, 4000]`; rehearsed the same, quiet on `(4000, 5000)`, `A = B = .5` on `[5000, 14000]`; letter
`k` of a word gives `.5` to `A` or `B` on `[T₀+4k, T₀+4k+.3]`. Every other port is zero at every
time, both primary ports included; the interface is the same for every preparation and every read
lies in `[T₀, 14018.3]`. Supplied steps: none. -/
@[clause "06.14" 1]
theorem result_06_14_1_L706 (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) :
    (∀ stage w, (formationExperiment B hB stage w).mind = mind amplitude ∧
      (formationExperiment B hB stage w).ground = B ∧
      (formationExperiment B hB stage w).start.state = fun _ ↦ A617PaperConsumers.Formation.start) ∧
    Nonempty (InstanceAdmission (mind amplitude)) ∧
    (∀ z, (mind amplitude).gain z = 1 / 100) ∧
    Fintype.card ((Fin 6 × Fin 6) ⊕ (Fin 6 ⊕ (Fin 6 × Fin 2 × Unit))) = 54 ∧ amplitude = 5 / 10 ^ 8 ∧
    (∀ z, (∀ i, 0 < (mind amplitude).amplitude z (.inr (.inl i)) (.inr (.inl i))) ∧
      (∀ i j, 0 < (mind amplitude).amplitude z (.inl (i, j)) (.inl (i, j))) ∧
      (∀ i b t, 0 < (mind amplitude).amplitude z (.inr (.inr (.inl (i, b, t))))
        (.inr (.inr (.inl (i, b, t)))))) ∧
    (∀ stage w ω, (formationExperiment B hB stage w).own.data.toPhysicalNoiseData.Good ω →
      ∀ t ∈ Icc (0 : ℝ) horizon, ∀ i,
        ((formationExperiment B hB stage w).supportHistory ω).input t i =
          if t < 14010 then preparation stage t i else wordInput w t i) ∧
    (∀ t i, preparation 0 t i = 0) ∧
    (∀ t i, preparation 1 t i = if i.val < 2 ∧ t ∈ Icc (0 : ℝ) 4000 then 100 else 0) ∧
    (∀ t i, preparation 2 t i = if i.val < 2 then
      (if t ∈ Icc (0 : ℝ) 4000 then 100 else if t ∈ Icc (5000 : ℝ) 14000 then 1 / 2 else 0) else 0) ∧
    (∀ w t i, 2 ≤ i.val → wordInput w t i = 0) ∧
    Fintype.card (Fin 3 × Word) = 45 ∧ (∀ w, (14010 : ℝ) ≤ readTime w ∧ readTime w ≤ 140183 / 10) := by
  refine ⟨fun _ _ ↦ ⟨rfl, rfl, rfl⟩, ⟨admitted amplitude_pos⟩, fun z ↦ gain_eq z, by norm_num, rfl,
    noise_positive amplitude_pos, fun stage w ω hω t ht i ↦ formation_input B hB stage w ω hω t ht i,
    fun t i ↦ ?_, fun t i ↦ ?_, fun t i ↦ ?_, fun w t i hi ↦ ?_,
    A617PaperConsumers.Formation.history_count, fun w ↦ A617PaperConsumers.Formation.read_time_bounds w⟩
  · simp [preparation]
  · unfold preparation
    by_cases hi : i.val < 2 <;> by_cases ht : t ∈ Icc (0 : ℝ) 4000 <;> simp [hi, ht]
  · unfold preparation
    by_cases hi : i.val < 2 <;> by_cases ht : t ∈ Icc (0 : ℝ) 4000 <;> simp [hi, ht]
  · unfold wordInput A617PaperConsumers.Formation.presented
    rw [ite_eq_right]
    rintro ⟨j, hj, -⟩
    have := congrArg Fin.val hj
    simp only [A617PaperConsumers.Formation.letter] at this
    have := (w.2 j).isLt
    omega

/-- 06.16, clause 1: the same admitted completion and one fixed 197-NOR program, calendar,
operands, registers and decoder for every runtime setting. For any completed original Brownian
ground `B` and every runtime input `x` (bits 0–4 the query address `q`, bits 5–8 the profile bits
`T, E, C, W`, `x = 32p + q`), the experiment runs 02.1's shared completion (constant gain `.01`,
original fifty-four innovations) on `B` from the common start. The program is one list of 197 NOR
gates (registers 0, 1 constants, 2–10 the inputs, gate `k` writing register `11 + k`, answer register
207); every gate reads only earlier registers and every input register is read; on all sixteen
settings and all thirty-two addresses its answer is bit `q` of the setting's Horn-closure mask
(`0` at the two spare addresses), and changing the profile bits `1, 2, 4, 8` to `0` reverses the
answer at `q = 3, 8, 6, 0`. On the solver's full-measure set the input at time `t` is the store's
presentation: gate `k` on `[k/4, (k+1)/4)` presents `(10A_k a, 10A_k b, A_k)` to `(A, B, C)`,
`A_k = 100(1 + 5(1.04)^k)`, other ports zero, `a`, `b` the program's registers read from the
strict-past record (a stored bit the last act in its aperture from age `.04`, `C ↦ 1`, `A, B ↦ 0`,
empty `0`); this presentation depends on the setting only through the nine input registers. The
schedule ends at `49.25` with every input at most `1000[1 + 5(1.04)^196]`. Supplied steps: none. -/
@[clause "06.16" 1]
theorem result_06_16_1_L706 (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) :
    (∀ x, (runtimeExperiment B hB x).mind = mind amplitude ∧ (runtimeExperiment B hB x).ground = B ∧
      (runtimeExperiment B hB x).start.state = fun _ ↦ A617PaperConsumers.Formation.start) ∧
    Nonempty (InstanceAdmission (mind amplitude)) ∧ (∀ z, (mind amplitude).gain z = 1 / 100) ∧
    runtimeGates.length = 197 ∧
    (∀ k < 197, (runtimeGates.getD k (0, 0)).1 < 11 + k ∧ (runtimeGates.getD k (0, 0)).2 < 11 + k) ∧
    (∀ r < 9, ∃ k < 197, (runtimeGates.getD k (0, 0)).1 = r + 2 ∨ (runtimeGates.getD k (0, 0)).2 = r + 2) ∧
    (∀ x < 512, runtimeAnswer x =
      if x % 32 < 30 then (Logic.runtimeMasks.getD (x / 32) 0).testBit (x % 32) else false) ∧
    (runtimeAnswer (32 + 3) ≠ runtimeAnswer 3 ∧ runtimeAnswer (64 + 8) ≠ runtimeAnswer 8 ∧
      runtimeAnswer (128 + 6) ≠ runtimeAnswer 6 ∧ runtimeAnswer (256 + 0) ≠ runtimeAnswer 0) ∧
    (∀ x ω, (runtimeExperiment B hB x).own.data.toPhysicalNoiseData.Good ω →
      ∀ t ∈ Icc (0 : ℝ) runHorizon, ((runtimeExperiment B hB x).supportHistory ω).input t =
        storeMenu x (gateOf t) (view (actionPast t
          ((((runtimeExperiment B hB x).supportHistory ω).toFinite runHorizon).coupledHistory false).val))) ∧
    (∀ x x' : ℕ, (∀ i < 9, x.testBit i = x'.testBit i) → storeMenu x = storeMenu x') ∧
    (∀ x k v i, storeMenu x k v i ≤ 1000 * (1 + 5 * (104 / 100) ^ 196)) ∧
    (runHorizon : ℝ) = 197 / 4 := by
  refine ⟨fun _ ↦ ⟨rfl, rfl, rfl⟩, ⟨admitted amplitude_pos⟩, fun z ↦ gain_eq z, runtimeGates_length,
    runtimeGates_causal, runtimeGates_inputs, ?_, ?_, fun x ω hω t ht ↦ runtime_input B hB x ω hω t ht,
    fun _ _ h ↦ storeMenu_inputs h, fun x k v i ↦ ?_, by norm_num [runHorizon]⟩
  · set_option maxRecDepth 100000 in decide +kernel
  · set_option maxRecDepth 100000 in decide +kernel
  · have := storeMenu_le x k v i
    unfold runScale runEnvelope at this
    linarith

end
end MindFormal.A705SupportPrograms
