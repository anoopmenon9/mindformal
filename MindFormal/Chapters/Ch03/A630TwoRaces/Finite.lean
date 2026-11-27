import MindFormal.Run.A630TwoRaces.Weighted
import MindTag
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair FiniteData
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {P : Prefix.Parameters E a H}

/-- 03.20.15. P: the complete original-noise experiment, its centered
finite prefix certificate and the constructed held-bank reference. H:
TR1.12's stream event through the first act, all complete II/III, D4,
primitive Lipschitz and original bracket bounds in P/C/Q; the verified
signed native-pulse bounds D; output value Lipschitz control; the strict
terminal lower and all-rival upper score margins. C: the designated output
is the first native act by H with the clipped finite-event probability.
This applies in particular to a largest reference target; the proof does
not require any extra ordering once these stronger score margins hold.
The physical floor, existing-relation pulse propagation, normalization pool,
all native focus events and later strict-past returns remain in the run. -/
@[clause "03.20" 15]
theorem result_03_20_15_L633 (C : FiniteData P) (Q : Prefix.Noise P) (D : PulseControl P)
    {Lv : ℝ} (hLv : 0 ≤ Lv) (hread : OutputValueControl P Lv) (winner : Fin (N a))
    (hout : (E.observed.member a).reads.outputs winner = true)
    (hdeadline : (E.observed.member a).reads.actionBar <
      C.lowerScore D.bound Lv D.lo H winner)
    (hrivals : ∀ t ∈ Icc 0 (H : ℝ), ∀ j, j ≠ winner →
      (E.observed.member a).reads.outputs j = true →
        C.upperScore D.bound Lv D.hi t j < (E.observed.member a).reads.actionBar) :
    1 - Q.failure ≤ μ.real (C.winner winner) :=
  C.winner_probability D hLv hread winner hout hdeadline hrivals Q

/-- 03.20.19. P: the same complete finite-run data and signed pulse
certificate. H: the strict qualification margins, and independently
specified signed weights whose initial weighted-value gap exceeds twice
their one-norm times the complete value displacement allowance. C: with
the same probability the actual first act uniquely maximizes those weights
over the output rivals at its actual act time. The separate TR1.11
increment identity below retains every value rate, horizon, delivered
element, presence derivative and original innovation. Neither weights nor
current ranking are inferred from the selected action. -/
@[clause "03.20" 19]
theorem result_03_20_19_L633 (C : FiniteData P) (Q : Prefix.Noise P) (D : PulseControl P)
    {Lv : ℝ} (hLv : 0 ≤ Lv) (hread : OutputValueControl P Lv) (winner : Fin (N a))
    (hout : (E.observed.member a).reads.outputs winner = true)
    (hdeadline : (E.observed.member a).reads.actionBar <
      C.lowerScore D.bound Lv D.lo H winner)
    (hrivals : ∀ t ∈ Icc 0 (H : ℝ), ∀ j, j ≠ winner →
      (E.observed.member a).reads.outputs j = true →
        C.upperScore D.bound Lv D.hi t j < (E.observed.member a).reads.actionBar)
    (w : Fin (n a) → V a → ℝ)
    (margin : ∀ j, j ≠ winner → (E.observed.member a).reads.outputs j = true →
      2 * weightNorm w * C.Ev < declaredValue w P.center winner - declaredValue w P.center j) :
    (1 - Q.failure ≤ μ.real (C.weightedWinner w winner)) ∧
      ∀ ω (R : SharpRealization E a ω) (i j : Fin (N a)) (t : ℝ), 0 ≤ t →
        (declaredValue w (R.path.state t) i - declaredValue w (R.path.state t) j) -
          (declaredValue w (R.path.state 0) i - declaredValue w (R.path.state 0) j) =
        ∑ z, ∑ b, w b z *
          ((∫ s in (0 : ℝ)..t,
            (R.path.data.presence (mindTrace (R.path.state s) i) -
              R.path.data.presence (mindTrace (R.path.state s) j)) * R.path.data.η b *
                R.path.data.response
                  (assembledResidual R.path.data (R.path.input s) (R.path.state s) z) b) +
            (R.path.driver t.toNNReal (.inr (.inr (.inl (i, b, z)))) -
              R.path.driver t.toNNReal (.inr (.inr (.inl (j, b, z)))))) :=
  ⟨C.weighted_probability Q D hLv hread winner hout hdeadline hrivals w margin,
    fun _ R i j _ ht ↦ weighted_increment R.path w i j ht⟩

end
end MindFormal.A630TwoRaces
