import MindFormal.Example.A641Practice.PreparationFinite
import MindFormal.Chapters.Ch18.A641Practice.Contrast
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Preparation.Coord)
  (hB : CompletedEquationGround B)

/-- RD7's specified native inspection arranges an informative later return.
Its matched probe answers, its other probe and both controls fail the same
canonical interpretation test, with every full-state failure paid. -/
@[clause "24.11" 1]
theorem result_24_11_1_L646 {motion upper p : ℝ}
    (hm : 0 < motion) (hu : 0 < upper) (hp : 0 < p) :
    Preparation.Counterexample B hB motion upper p :=
  Preparation.finite_counterexample B hB hm hu hp

/-- The checking acts and causal returns are derived in the finite native
construction. For any stored contrast on those actual histories, usefulness
through a positive oriented write has precisely the full II sign test;
neither a supplied winner nor a favorable return sign is a premise. -/
@[clause "24.11" 2]
theorem result_24_11_2_L646 {motion upper p : ℝ}
    (hm : 0 < motion) (hu : 0 < upper) (hp : 0 < p) :
    Preparation.Counterexample B hB motion upper p ∧
      ∀ ε noise (he : 0 < ε) (hn : 0 < noise) cost (hc : cost∈Icc (0:ℝ) 1)
        (prep probe changed : Bool) z (i j k : Fin 6) t,
        let E := Preparation.experiment B hB ε noise he hn cost hc prep probe changed
        let G := E.supportHistory z
        let b := assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,j))-
          assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,k))
        b=contrastForcing G i j k t-contrastLoss G i t*contrast G i j k t ∧
          (0 < b ↔ ((1-G.data.β)*actualError G i t+G.data.β*G.x t i)*
            (actualPresence G j t-actualPresence G k t) > G.data.β*G.x t i*contrast G i j k t) := by
  refine ⟨Preparation.finite_counterexample B hB hm hu hp,?_⟩
  intro ε noise he hn cost hc prep probe changed z i j k t
  exact result_24_11_3_L646 (Preparation.experiment B hB ε noise he hn cost hc prep probe changed) z i j k t

/-- Every selected act maximizes its actual present native score. Despite
that rule the two preparations have crossing readiness rankings, with
arbitrarily small continuing learned motion and positive original noise. -/
@[clause "24.11" 7]
theorem result_24_11_7_L646 {motion upper p : ℝ}
    (hm : 0 < motion) (hu : 0 < upper) (hp : 0 < p) :
    Preparation.Counterexample B hB motion upper p :=
  Preparation.finite_counterexample B hB hm hu hp

/-- RD7.7's two probe rankings and control bound, conditional only on
the printed acquired entering values. All races, thresholds, full writers,
causal primary returns and 54 original innovation sources are retained. -/
@[clause "24.11" 8]
theorem result_24_11_8_L646 {motion upper p : ℝ}
    (hm : 0 < motion) (hu : 0 < upper) (hp : 0 < p) :
    Preparation.Counterexample B hB motion upper p :=
  Preparation.finite_counterexample B hB hm hu hp

end
end MindFormal.A641Practice
