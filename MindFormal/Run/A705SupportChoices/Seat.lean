import MindFormal.Run.A705SupportChoices.Race
import MindFormal.Run.A705SupportChoices.Support

set_option linter.style.header false

/-! One mind's DW4.7 native-act certificate, bundled for group statements: a
uniform score allowance, the actual carried release of the slot, every output's
requirement margin, the winner's raised deadline and every rival's test. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A617Choice
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- DW4.7's native race margins for one mind's slot. -/
structure RaceCert {D : Box E a H} {S : Supports D} (P : Scores S) where
  Err : ℝ
  error_le : ∀ ω ∈ D.received ∩ D.prepared, ∀ i,
    (E.observed.member a).reads.outputs i = true → P.error ω i ≤ Err
  slot : ℕ
  w : Fin (N a)
  output : (E.observed.member a).reads.outputs w = true
  released : ∀ ω ∈ D.received ∩ D.prepared, E.observed.nativeRelease H ω a false slot = 0
  need_pos : ∀ j, (E.observed.member a).reads.outputs j = true → Err < P.need j
  deadline : P.need w + Err < held (E.observed.member a).activity.ν (S.targetBar w) H
  rivals : ∀ ω ∈ D.received ∩ D.prepared, ∀ j, j ≠ w →
    (E.observed.member a).reads.outputs j = true → P.Rival ω Err w j

theorem RaceCert.act {D : Box E a H} {S : Supports D} {P : Scores S} (R : RaceCert P) {ω : Ω}
    (h : D.Closed ω) :
    ∃ t ∈ Icc 0 (H : ℝ), (E.observed.records H ω a false).val.val R.slot = (t, Sum.inl R.w) :=
  P.winner h (R.error_le ω h.stream) R.slot R.w R.output (R.released ω h.stream) R.need_pos
    R.deadline (R.rivals ω h.stream)

end
end MindFormal.A705SupportChoices
