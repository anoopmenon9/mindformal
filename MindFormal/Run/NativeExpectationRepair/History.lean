import MindFormal.Run.GroupsWorld.CompleteNative
import MindFormal.Tools.PredictableVersion
import MindFormal.Tools.ConditionalMomentClosure
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Literal projections of a given complete experiment. No replacement
solver or finite restriction on the original source index is introduced.
The unbounded innovation below agrees with the original stopped row
integral on every window before its native stop. -/
namespace MindFormal.NativeExpectationRepair
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal BigOperators
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)
open GroupsWorld

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

abbrev member (a : A) := E.observed.member a
abbrev state (a : A) (ω : Ω) (t : ℝ≥0) := E.observed.path a t ω
abbrev input (a : A) (ω : Ω) (t : ℝ≥0) := E.observed.input t ω a
abbrev mode (a : A) (ω : Ω) (t : ℝ≥0) := E.observed.rawMode t ω a
abbrev drift (a : A) (ω : Ω) (t : ℝ≥0) :=
  assembledDrift (member E a).drift (input E a ω t) (mode E a ω t) (state E a ω t)
abbrev support (a : A) (ω : Ω) (t : ℝ≥0) :=
  assembledInputs (member E a).drift (input E a ω t) (mode E a ω t) (state E a ω t)
abbrev target (a : A) (ω : Ω) (t : ℝ≥0) (i : Fin (N a)) :=
  normalizedTarget (member E a).activity.σ (member E a).activity.g (support E a ω t) i

def accumulated (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (ω : Ω) : ℝ :=
  (∫ s in Ioc 0 t, drift E a ω s c ∂timeMeasure) + E.observed.push a t ω c

/-- The unique continuous native innovation specified by its window equations;
the following theorem checks its original-driver identity, rather than
assigning an unrelated driver to an arbitrary path. -/
def innovation (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (ω : Ω) : ℝ :=
  state E a ω t c - state E a ω 0 c - accumulated E a t c ω

omit [Countable J] in
theorem window_integral (a : A) (k : ℕ) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ k → t ≤ (E.equations.window k).time ω → ∀ c,
      driftPath ((E.equations.window k).drift a) k t ω c =
        ∫ s in Ioc 0 t, drift E a ω s c ∂timeMeasure := by
  let W := E.equations.window k
  filter_upwards [ae_integrableOn_section ((W.drift_square a).integrable one_le_two),
    W.drift_native] with ω hi hn t htk htstop c
  have hit := hi.mono_set (Ioc_subset_Ioc_right htk)
  change (∫ s in Ioc 0 (min t k), W.drift a (s,ω) ∂timeMeasure) c = _
  rw [min_eq_left htk]
  calc
    _ = ∫ s in Ioc 0 t, W.drift a (s,ω) c ∂timeMeasure :=
      ((ContinuousLinearMap.proj c :
        MindState (Fin (N a)) (n a) (V a) (Λ a) →L[ℝ] ℝ).integral_comp_comm hit).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right htk) le_rfl) hn,
        ae_restrict_mem measurableSet_Ioc] with s hs hsmem
      rw [hs a, ite_eq_left (hsmem.2.trans htstop)]

omit [Countable J] in
theorem innovation_original_window (a : A) (k : ℕ) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ k → t ≤ (E.equations.window k).time ω → ∀ c,
      innovation E a t c ω = rowCont hB k ((E.equations.window k).rows a c) t ω := by
  filter_upwards [window_integral E a k, (E.equations.window k).equation]
    with ω hi he t htk htstop c
  have hh := congrFun (he a t htk) c
  simp only [Pi.add_apply, min_eq_left htstop] at hh
  rw [hi t htk htstop c] at hh
  dsimp [innovation, accumulated]
  linarith

omit [Countable J] in
theorem innovation_original (a : A) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, ∃ k : ℕ, t ≤ k ∧
      t ≤ (E.equations.window k).time ω ∧ ∀ c,
        innovation E a t c ω = rowCont hB k ((E.equations.window k).rows a c) t ω := by
  filter_upwards [E.equations.coverage,
    ae_all_iff.mpr (fun k ↦ innovation_original_window E a k)] with ω hc hw t
  obtain ⟨k,hk⟩ := hc t
  have htk := hk.trans ((E.equations.window k).time_le ω)
  exact ⟨k,htk,hk,hw k t htk hk⟩

omit [Countable J] in
theorem timed_equation (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (ω : Ω) :
    state E a ω t c = state E a ω 0 c + accumulated E a t c ω + innovation E a t c ω := by
  dsimp [innovation]
  ring

/-- These mean assumptions are printed in 15.16. They are not used as
premises for either of the separate 15.9.20/15.14.16 expectation targets. -/
def MeanInnovation (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) : Prop :=
  Integrable (innovation E a t c) μ ∧ (∫ ω, innovation E a t c ω ∂μ) = 0

omit [Countable J] in
theorem stationary_integrated (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (h0 : Integrable (fun ω ↦ state E a ω 0 c) μ)
    (hD : Integrable (accumulated E a t c) μ) (hM : MeanInnovation E a t c)
    (hlaw : IdentDistrib (fun ω ↦ state E a ω t c) (fun ω ↦ state E a ω 0 c) μ μ) :
    (∫ ω, accumulated E a t c ω ∂μ) = 0 :=
  stationary_increment_balance h0 hD hM.1 hM.2 hlaw
    (Eventually.of_forall (timed_equation E a t c))

end
end MindFormal.NativeExpectationRepair
