import MindFormal.Example.A630TwoRaces.ChainProbability
import MindFormal.Run.A630TwoRaces.LargestFirstD5
import MindTag
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair FiniteData
open scoped NNReal Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {P : Prefix.Parameters E a H}

/-- 03.14.5. P: a complete original-noise finite-run certificate and
its constructed held comparison. H: the printed common strictly increasing
activity-only action read, D3's terminal and all-rival clearances, D4's
computed A0/A1 inequalities, and the complete native no-focus conditions.
C: D5's clipped F1 probability for the first native head act. The remaining
conjuncts calculate D8 for every A<B with A+B+2g<1 and supply an admitted
from-rest P4 family realizing D9, D4 and D5. Its positive rational residue,
gain and both value rates are chosen once and held fixed for every positive
noise amplitude; only noise shrinks, and the certified probability tends
to one. This existential family has three contents, two value elements,
one trace/horizon, nu=sigma=1 and independent constant original loadings.
It is not the excluded equal-noise small-bar 1/m law. No physical state,
relation or value cap, frozen actual writer, assigned native event or
desired activity enclosure is used. -/
@[clause "03.14" 5]
theorem result_03_14_5_L633 (C : FiniteData P) (Q : Prefix.Noise P)
    {Yx Yv : ℝ} (hYx : 0 ≤ Yx) (hYv : 0 ≤ Yv)
    (hY : AttentionControl P Yx Yv) (hq : C.QuietMargins Yx Yv)
    (o : ℝ≥0 → ℝ) (ho : StrictMono o)
    (hread : ∀ (v : Fin (n a) → V a → ℝ) (x : ℝ≥0),
      readAtValue (E.observed.member a).reads.output v x = o x)
    {h m : ℝ} (hm : 0 < m) (hmh : m < h)
    (hbar : (E.observed.member a).reads.actionBar = o h.toNNReal)
    (hA : C.d5A0 < m * Real.exp (-(E.observed.member a).activity.ν * C.LW * H))
    (hb : (C.b : ℝ) ≤
      (m * Real.exp (-(E.observed.member a).activity.ν * C.LW * H) - C.d5A0) /
        (2 * C.d5A1)) (w : Fin (N a))
    (hout : (E.observed.member a).reads.outputs w = true)
    (hdeadline : h + m ≤ C.reference H w)
    (hrivals : ∀ t ∈ Icc 0 (H : ℝ), ∀ j, j ≠ w →
      (E.observed.member a).reads.outputs j = true → C.reference t j ≤ h - m)
    {B' : RaceCoord → ℝ≥0 → Ω → ℝ} (hB' : BrownianFiltration μ ℱ B')
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    (1 - Q.failure ≤ μ.real (C.winner w)) ∧
    (∀ R : ChainParameters,
      R.headTarget R.A = R.A ∧ R.followTarget R.A = R.B ∧
      Tendsto R.head atTop (𝓝 R.A) ∧ Tendsto R.follow atTop (𝓝 R.B) ∧
      0 < R.gate ∧ R.gate < R.A ∧
      ∀ t, 0 ≤ t → R.A * (1 - Real.exp (-t)) ≤ R.head t ∧
        R.head t ≤ min R.A (R.headTarget 0 * (1 - Real.exp (-t)))) ∧
    (∀ (c : ℚ) (hc : 0 < c), (c : ℝ) ≤ 1 / 100000000 →
      (76 / 5 * (c : ℝ)) * (1 / 100) ≤ 1 / 2 ∧
      (6 * (c : ℝ)) * (1 / 100) ≤ 1 / 2 ∧
      chainA0 c < (1 / 8000 : ℝ) * Real.exp (-(6 / 100)) ∧
      (0 : ℝ) < 1 / 1000000 ∧
      (1 / 1000000 : ℝ) ≤ min ((1 / 10) / 4)
        (min (1 / 4) (((1 / 8000) * Real.exp (-(6 / 100)) - chainA0 c) / (2 * 11))) ∧
      ∀ (noise : ℝ) (hn : 0 < noise), InstanceAdmission (chainMind c hc noise) ∧
        ∃ good : Set Ω, MeasurableSet good ∧ 1 - chainFailure noise ≤ μ.real good ∧
          ∀ ω ∈ good,
            (firstSearch (chainExperiment hB' hnull c hc hn).observed
              (1 / 100) ω () true rfl).event = none ∧
            ∃ T, 0 < T ∧ T ≤ 1 / 100 ∧
              (firstSearch (chainExperiment hB' hnull c hc hn).observed
                (1 / 100) ω () false rfl).event = some (T,0)) ∧
    Tendsto (fun noise : ℝ ↦ 1 - chainFailure noise) (𝓝[>] 0) (𝓝 1) := by
  refine ⟨C.d5_probability Q hYx hYv hY hq o ho hread hm hmh hbar hA hb w hout
    hdeadline hrivals,?_,?_,chain_failure_tendsto⟩
  · intro R
    exact ⟨R.head_root,R.follow_root,R.head_tendsto,R.follow_tendsto,
      R.gate_bounds.1,R.gate_bounds.2,fun t ht ↦ R.head_envelope ht⟩
  · intro c hc hs
    obtain ⟨hW,hv,hA,hb,hbounds⟩ := chain_d4 c hc hs
    refine ⟨hW,hv,hA,hb,hbounds,?_⟩
    intro noise hn
    exact ⟨(chainData c).admission (chainData_admissible hc) hn,
      chain_good hB' hnull c hc hs hn⟩

end
end MindFormal.A630TwoRaces
