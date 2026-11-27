import MindTag
import MindFormal.Run.A759CompleteRestart.Map
import MindFormal.Tools.A678NativeEncounter.Convergence

set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! 19.15 clause 1 on the complete-history restart. -/

namespace MindFormal.A759CompleteRestart
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Filter Topology
open A678NativeEncounter (channel_converges)
open scoped NNReal
open Page (totalVariation)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {τ : ℕ → Ω → ℝ≥0} {hτ : ∀ j, IsStoppingTime ℱ (fun ω ↦ (τ j ω : WithTop ℝ≥0))}
  {Zw Ξ Rec : Type*} [MeasurableSpace Zw] [MeasurableSpace Ξ] [MeasurableSpace Rec]
  {R C D : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
  [Fintype C] [Nonempty C] [Fintype D] [DecidableEq A] [LinearOrder C] [DecidableEq D]

/-- 19.15.1, OM2 §1 and OM2.1; L759. P: the complete native experiment, whose
run before the first cut is the preparation (its received stream and
actual-act returns on its stated initial law); the restart data of 19.13.23
(declared encounter instrument, time-homogeneous world and return
specification at the retained state, GN6's measurably pathwise well-posed
coupling); a declared finite free-encounter stage instrument read from the
record, and a declared game on the original menu or on the enlarged menu with
outside payoffs. H: those of 19.13.23. Supplied proof steps: none. C: the
preparation's acquired entering law is the actual law at the first cut and
the continuation's actual entering laws are its iterates under the same
computed play kernel; every point of the map is an invariant flow of that
kernel actually approached by those laws, with its native marked law, the
complete record channel of every finite window obtained by iterating the same
kernel and actually approached by the actual windows, the stage flow of the
declared instrument applied to the same marked law (normalized free joint
acts, record channels disintegrating that law), exactly the passing Nash,
specified quantal-response (declared error laws), unitary and action-dependent
self-confirmation (some conjecture of the declared class) and
signal-conditioned obedience labels (original-menu
labels require zero free no-act mass), and the separate level-k comparison;
every reached flow with positive free stage mass is a point; the map has at
most one point, the limiting mixture itself, and may be empty. It is not an
existence or convergence theorem and assigns no label by settling alone. -/
@[clause "19.15" 1]
theorem result_19_15_1_L759 (floor : A674GeneralNoise.FloorOnly E)
    (W : HomogeneousWorld hB E τ hτ Zw Ξ) (I : Instrument A N n V Λ Zw Ξ Rec)
    (P : WellPosed hB E.observed.member W.respond I)
    (stops : ∀ j ω, τ (j + 1) ω = τ j ω + I.duration (contRecord (cut hB E τ hτ j) ω))
    (known : ∀ j, Measurable[(hτ (j + 1)).measurableSpace] (record W I j))
    (mark : Rec → R) (hm : Measurable mark) (instrument : StageInstrument R A (Option C) D)
    (d : GameDeclaration A C) :
    (∀ j, μ.map (retained W j) =
      (fun ν ↦ stateKernel (kernel W I P) ∘ₘ ν)^[j] (μ.map (retained W 0))) ∧
    (∀ v ∈ equilibriumMap (kernel W I P) (fun j ↦ μ.map (retained W j)) mark hm instrument d,
      IsProbabilityMeasure v.1 ∧ stateKernel (kernel W I P) ∘ₘ v.1 = v.1 ∧
      Tendsto (fun j ↦ totalVariation (μ.map (retained W j)) v.1) atTop (𝓝 0) ∧
      v.2.1 = v.1 ⊗ₘ kernel W I P ∧ v.2.2.1 = recordChannel (kernel W I P) v.1 ∧
      (∀ m, Tendsto (fun j ↦ totalVariation (μ.map (Chain.windowAt (retained W) (record W I) j m))
        (v.2.2.1 m)) atTop (𝓝 0)) ∧
      v.2.2.2.1.instrument = instrument ∧
      (∀ r, v.2.2.2.1.marks.mass r = (marks (kernel W I P) ∘ₘ v.1).real (mark ⁻¹' {r})) ∧
      FiniteDecision.Probability v.2.2.2.1.joint ∧
      (∀ i s, FiniteDecision.Probability (v.2.2.2.1.channel i s)) ∧
      (∀ i s r, v.2.2.2.1.marks.price v.2.2.2.1.instrument.free
        (fun x ↦ (v.2.2.2.1.instrument.act x, v.2.2.2.1.instrument.record x i)) (s, r) =
          v.2.2.2.1.joint s * v.2.2.2.1.channel i s r) ∧
      v.2.2.2.2.1 = declaredLabels v.2.2.2.1 d ∧ v.2.2.2.2.2 = declaredLevel v.2.2.2.1 d) ∧
    (∀ (π : Measure (MindsEntering A N n V Λ × Zw)) [IsProbabilityMeasure π],
      stateKernel (kernel W I P) ∘ₘ π = π →
      Tendsto (fun j ↦ totalVariation (μ.map (retained W j)) π) atTop (𝓝 0) →
      0 < (stageMass (marks (kernel W I P) ∘ₘ π) inferInstance mark hm).accepted
        instrument.free →
      ∃ v ∈ equilibriumMap (kernel W I P) (fun j ↦ μ.map (retained W j)) mark hm instrument d,
        v.1 = π) ∧
    (∀ v ∈ equilibriumMap (kernel W I P) (fun j ↦ μ.map (retained W j)) mark hm instrument d,
      ∀ w ∈ equilibriumMap (kernel W I P) (fun j ↦ μ.map (retained W j)) mark hm instrument d,
        v = w) := by
  have := kernel_markov W I P
  have hc := restart_chain floor W I P stops known
  refine ⟨hc.iterate, fun v hv ↦ ?_, fun π _ hinv hconv hpos ↦ equilibriumMap_of_reached π hinv
    hconv hpos, fun v hv w hw ↦ equilibriumMap_subsingleton hv hw⟩
  obtain ⟨hπ, hinv, hconv, hflow, hL, hins, hmass, hlab, hlev⟩ := equilibriumMap_mem hv
  refine ⟨hπ, hinv, hconv, hflow, hL, fun m ↦ ?_, hins, hmass,
    v.2.2.2.1.joint_probability, v.2.2.2.1.channel_probability, v.2.2.2.1.channel_joint,
    hlab, hlev⟩
  rw [hL]
  simpa only [hc.window_law] using
    channel_converges (window (kernel W I P) m) (fun j ↦ μ.map (retained W j)) v.1 hconv

end
end MindFormal.A759CompleteRestart
