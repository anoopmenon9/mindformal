import MindFormal.Run.A595Finite.Template
import MindTag
set_option linter.style.header false

namespace MindFormal.A595Finite
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 15.9.35, J13, under A602's finite-source, ordinary-zero-floor scope.
P: E is the given complete native experiment on μ, ℱ and its ORIGINAL finite
Brownian family B/hB; a is the member and H the finite horizon. Its native
causal input/receipt program, both timed IV/V records and entering releases,
full relation/value banks, gain, each value rate and deterministic traces
remain in E. P.floor states activity reflection at zero only; W/v have no
boundaries. χ/hχ is the fixed, positive declared activity unit, chosen before
the battery. All finite catalogue and probability instances describe these
objects, not independent-trial or stationary assumptions.
E: P's source certificate supplies a measurable input-envelope event and its
failure bill, the whole entering bank, arbitrary allowed nonnegative inputs
and ALL binary focus modes, complete II/III coefficient bounds on the
artificial stopping box, and strict first-exit margins. Its activity margin
two is weaker than the printed margin four, so every printed certificate
is included. Q supplies exactly the stopped ORIGINAL coordinate bracket
caps; zero brackets have zero price, and D4 traces are not noise trials.
C supplies the ordered finite comparison partition ending at H, full-pool
nonnegative loads, entering errors and complete-support errors for every
allowed input/mode on that box. Only the comparison is held in each cell.
U: none. These primitive certificates are the printed hypotheses, not a
supplied enclosure, successful path, mean reference or desired response.
Conclusion: construct ONE measurable event within the stream event, with
J12's truncated sum of original Gaussian excursion prices. On it no first
exit occurs before H, the entire state lies in the coefficient box, and
EVERY time in [0,H] (including partition endpoints) and EVERY content obey
both J13 activity and likelihood inequalities. `reference` is the explicit
exponentially weighted full-pool load formula; `errorBound` retains discounted
entering uncertainty, every pool-coordinate error and 4b for the ordinary
reflected activity innovation. Gain, both writers, vector values, focus,
acts and their causal returns continue throughout. The box is a proof stop,
never a cap/regulator on the mind. This finite bound asserts neither a
stationary law, innovation mean zero, group mean nor an existential world.
-/
@[clause "15.9" 35]
theorem result_15_9_35_L600
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (H : ℝ≥0) (P : Parameters E a H) (Q : Noise P) (C : Read P)
    (χ : ℝ) (hχ : 0 < χ) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ P.stream ∧
      1 - Q.failure ≤ μ.real good ∧ ∀ ω ∈ good,
        (H : WithTop ℝ≥0) < P.stop ω ∧
        (∀ t ≤ H, InCorridorBox 0 P.X P.Xr P.W P.v (E.observed.path a t ω)) ∧
        ∀ t ∈ Icc 0 (H : ℝ), ∀ i,
          |mindActivity (E.observed.path a t.toNNReal ω) i - C.reference i t| ≤
              C.errorBound i t ∧
          |GivenCompleteHistory.likelihood E.observed a χ t.toNNReal ω i -
            C.reference i t / χ| ≤ C.errorBound i t / χ := by
  let T : Template E a H := ⟨P, Q, C⟩
  obtain ⟨good, hm, hp, he⟩ := T.event
  refine ⟨good, hm, fun _ hω ↦ (he _ hω).stream, hp, ?_⟩
  intro ω hω
  exact ⟨(he ω hω).exit, (he ω hω).box,
    fun t ht i ↦ ⟨(he ω hω).activity t ht i, (he ω hω).likelihood C χ hχ ht i⟩⟩

end
end MindFormal.A595Finite
