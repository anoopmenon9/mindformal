import MindFormal.Run.A617Choice.Carrier
import MindFormal.Run.A617Choice.Binary
import MindFormal.Chapters.Ch13.ChoiceCurvature.Conclusions
import MindTag

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- The independent local response contract, including qualification,
every rival, routing errors, actual releases and both native clocks. -/
def NativeRoutes (T : A595Finite.Template E a H) (ω : Ω) : Prop :=
  (∀ D : BinaryQuery T.comparison,
    ∃ t ∈ Icc D.lower D.upper, ∃ b : Fin 2,
      (E.observed.records H ω a D.clock).val.val D.slot = (t, Sum.inl (D.port b)) ∧
      (D.band < D.contrast → b = 0) ∧ (D.contrast < -D.band → b = 1)) ∧
  (∀ (D : HeldRead T.comparison) (slot : ℕ) (w : Fin (N a)),
    E.observed.nativeRelease H ω a D.clock slot = 0 → D.offered w = true →
    D.need w + D.error < held D.ν (D.target w) H →
    (∀ j, j ≠ w → D.offered j = true → 0 < D.target j →
      (D.need w + D.error) * D.target j < (D.need j - D.error) * D.target w) →
    ∃ t ∈ Icc 0 (H : ℝ),
      (E.observed.records H ω a D.clock).val.val slot = (t, Sum.inl w))

theorem native_routes {T : A595Finite.Template E a H} {ω : Ω}
    (hc : T.comparison.Certified ω) : NativeRoutes T ω :=
  ⟨fun D ↦ D.native hc, fun D slot w hr ho hd hp ↦ D.inner hc slot w hr ho hd hp⟩

def DescriptionConclusion (T : A595Finite.Template E a H)
    (D : RetainedRead T.comparison) : Prop :=
  ChoiceCurvature.FullResidual (E.observed.member a) ∧
  (∀ᵐ ω ∂μ, ∀ a (i : Fin (N a)) (l : Λ a) (t : ℝ≥0),
    mindTrace (E.observed.path a t ω) i l =
      expConv ((E.observed.member a).rate l) (mindTrace (E.observed.path a 0 ω) i l)
        (activityPath E a i ω) t) ∧
  ∃ good : Set Ω, MeasurableSet good ∧ 1 - T.noise.failure ≤ μ.real good ∧
    ∀ ω ∈ good, T.comparison.Certified ω ∧
      |D.carrier (E.observed.path a D.time ω) - D.level / D.χ| ≤ D.allowance ∧
      NativeRoutes T ω

theorem description_conclusion [Finite J] (T : A595Finite.Template E a H)
    (D : RetainedRead T.comparison) : DescriptionConclusion T D := by
  obtain ⟨good, hm, hp, hc⟩ := RetainedRead.event T D
  exact ⟨ChoiceCurvature.full_residual _, native_trace_solution E,
    good, hm, hp, fun ω hω ↦
      ⟨(hc ω hω).1, (hc ω hω).2, native_routes (hc ω hω).1⟩⟩

/-- 16.21.1: full DW1.2--3 regrouping and residual on the complete
moving III bank, together with exact native D4 retention and the finite
activity/presence/local-read transport. Outcome identities, fixed units,
access to valued contents and semantic calibration are supplied as the
printed representation conditions. Their residuals retain other values,
unselected contents and mismatched codes. There is no prior-play premise.
The local response is a separate conditional theorem on the same derived
event: primitive calibration and strict paid native margins, rather than
a global forecast ordering, produce an actual record. No semantic circuit
or response acquisition is asserted from merely printing a probability. -/
@[clause "16.21" 1]
theorem result_16_21_1_L621 [Finite J] (T : A595Finite.Template E a H)
    (D : RetainedRead T.comparison) : DescriptionConclusion T D :=
  description_conclusion T D

/-- 16.26.6: current and retained description recruitment multiplies
already valued outcomes in the full III forecast without a requirement
that this gamble previously delivered them. Exact entering memory and
all code/value/context residuals remain. The fixed common scale, semantic
access, presence calibration and separately calibrated local native route
are distinct premises; none is obtained from an exposure count. The
conclusion includes both clocks and carried releases, every rival and
the full finite continuation bill. -/
@[clause "16.26" 6]
theorem result_16_26_6_L621 [Finite J] (T : A595Finite.Template E a H)
    (D : RetainedRead T.comparison) : DescriptionConclusion T D :=
  description_conclusion T D

end
end MindFormal.A617Choice
