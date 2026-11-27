import MindFormal.Run.A617Choice.Paired

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def nativeProbability (a : A) (H : ℝ≥0) (clock : Bool) (slot : ℕ) (i : Fin (N a)) : ℝ :=
  μ.real {ω | ((E.observed.records H ω a clock).val.val slot).2 = Sum.inl i}

theorem native_label_measurable (a : A) (H : ℝ≥0) (clock : Bool) (slot : ℕ) :
    Measurable (fun ω ↦ ((E.observed.records H ω a clock).val.val slot).2) := by
  have hr := (E.observed.measurable_records H).mono (ℱ.le H) le_rfl
  exact ((measurable_pi_apply slot).comp (measurable_subtype_coe.comp
    (measurable_subtype_coe.comp ((measurable_pi_apply clock).comp
      ((measurable_pi_apply a).comp hr))))).snd

theorem nativeProbability_bounds (a : A) (H : ℝ≥0) (clock : Bool) (slot : ℕ)
    (i : Fin (N a)) : 0 ≤ nativeProbability E a H clock slot i ∧
      nativeProbability E a H clock slot i ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

theorem nativeProbability_exclusion (a : A) (H : ℝ≥0) (clock : Bool) (slot : ℕ)
    (i j : Fin (N a)) (hij : i ≠ j) :
    nativeProbability E a H clock slot j ≤ 1 - nativeProbability E a H clock slot i := by
  have hm : MeasurableSet {ω | ((E.observed.records H ω a clock).val.val slot).2 = Sum.inl i} :=
    measurableSet_eq_fun (native_label_measurable E a H clock slot) measurable_const
  have hc := probReal_add_probReal_compl (μ := μ) hm
  have hs : {ω | ((E.observed.records H ω a clock).val.val slot).2 = Sum.inl j} ⊆
      {ω | ((E.observed.records H ω a clock).val.val slot).2 = Sum.inl i}ᶜ := by
    intro ω hj hi
    exact hij (Sum.inl.inj (hi.symm.trans hj))
  have hh := measureReal_mono (μ := μ) hs
  dsimp only [nativeProbability]
  linarith

theorem binaryHeld_probabilities [Finite J] {a : A} {H : ℝ≥0}
    (T : A595Finite.Template E a H) (D : BinaryHeldRead T.comparison) (slot : ℕ)
    (released : ∀ ω ∈ T.parameters.stream,
      E.observed.nativeRelease H ω a D.clock slot = 0)
    (deadline : D.need (D.port 0) + D.error < held D.ν (D.target (D.port 0)) H)
    (cross : (D.need (D.port 0) + D.error) * D.target (D.port 1) <
      (D.need (D.port 1) - D.error) * D.target (D.port 0)) :
    1 - T.noise.failure ≤ nativeProbability E a H D.clock slot (D.port 0) ∧
    nativeProbability E a H D.clock slot (D.port 1) ≤ T.noise.failure := by
  obtain ⟨good, _, hp, hc⟩ := T.event
  have hs : good ⊆ {ω | ((E.observed.records H ω a D.clock).val.val slot).2 =
      Sum.inl (D.port 0)} := by
    intro ω hω
    obtain ⟨t, _, he⟩ := D.native_zero (hc ω hω) slot
      (released ω (hc ω hω).stream) deadline cross
    exact congrArg Prod.snd he
  have hh : 1 - T.noise.failure ≤ nativeProbability E a H D.clock slot (D.port 0) :=
    hp.trans (measureReal_mono hs)
  refine ⟨hh, ?_⟩
  have hx := nativeProbability_exclusion E a H D.clock slot (D.port 0) (D.port 1)
    (D.injective.ne (by decide))
  linarith

end
end MindFormal.A617Choice
