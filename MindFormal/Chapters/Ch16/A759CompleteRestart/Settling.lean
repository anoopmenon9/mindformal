import MindTag
import MindFormal.Run.A759CompleteRestart.Restart
import MindFormal.Tools.A678NativeEncounter.Convergence
import MindFormal.Tools.A759CompleteRestart.Variation

set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! 19.13 clauses 23, 29 and 30 on the complete-history restart. -/

namespace MindFormal.A759CompleteRestart
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Filter Topology
open A678NativeEncounter (channel_converges event_converges free_converges)
open scoped NNReal
open Page (totalVariation totalVariation_attained)
open A617Market (totalVariation_nonnegative totalVariation_triangle channel_tv channel_event)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {τ : ℕ → Ω → ℝ≥0} {hτ : ∀ j, IsStoppingTime ℱ (fun ω ↦ (τ j ω : WithTop ℝ≥0))}
  {Zw Ξ Rec : Type*} [MeasurableSpace Zw] [MeasurableSpace Ξ] [MeasurableSpace Rec]

/-- 19.13.23, OM1 §1; L759. P: a complete native experiment on its original
finite Brownian ground (EQUATIONS' mind: activity reflected at zero only,
signed uncapped links and values), its declared encounter instrument with
the actual cuts as its successive stopping times, a time-homogeneous
predictive world and return specification at the retained state (one world
response of the complete retained state and of the world's data after the
cut; one conditional law of those data given everything at the cut and the
future innovations; the world's retained pending/history/calendar state
known at the cut and moved by the world's update), and GN6's measurably
pathwise well-posed causal coupling (one measurable response of the
retained state, future innovations and world data gives the continuation of
every native continuation started at a finite stopping time). H: the
activity-only floor; the cuts are the instrument's stops; the record is
known at the encounter's end. Supplied proof steps: none. C: the computed
complete kernel (fresh innovations with the original Wiener law, the world's
data by the specified law, then the native response) is Markov; the
continuation after every cut satisfies the native equations started there,
with all pending returns kept by the translated world program; the next
complete retained state's minds part is the cut continuation's state,
remaining releases and live pulses at the encounter's end; at every
encounter the conditional law of the record and the next complete retained
state given everything at the cut is that kernel at the actual retained
state; hence law(Z_j) ⊗ K = law(Z_j, (R_j, Z_(j+1))), law(Z_(j+1)) = P law(Z_j)
and law(Z_j) = P^j law(Z_0). No finite memory, Markov reduction to the
physical state, independent future world or invariant law is assumed. -/
@[clause "19.13" 23]
theorem result_19_13_23_L759 (floor : A674GeneralNoise.FloorOnly E)
    (W : HomogeneousWorld hB E τ hτ Zw Ξ) (I : Instrument A N n V Λ Zw Ξ Rec)
    (P : WellPosed hB E.observed.member W.respond I)
    (stops : ∀ j ω, τ (j + 1) ω = τ j ω + I.duration (contRecord (cut hB E τ hτ j) ω))
    (known : ∀ j, Measurable[(hτ (j + 1)).measurableSpace] (record W I j)) :
    IsMarkovKernel (kernel W I P) ∧
    (∀ z, kernel W I P z =
      ((Kernel.const _ (wiener B μ) ⊗ₖ W.law) z).map (fun y ↦ outcome W I P (z, y))) ∧
    (∀ j, CutNative hB E.observed.member (hτ j) (cut hB E τ hτ j)
      (fun t h ω ↦ W.respond t (retained W j ω) (W.data j ω) h)) ∧
    (∀ j ω, entering (cut hB E τ hτ (j + 1)) ω =
      endEntering (cut hB E τ hτ j) (fun ω ↦ I.duration (contRecord (cut hB E τ hτ j) ω)) ω) ∧
    Chain μ (fun j ↦ (hτ j).measurableSpace) (retained W) (record W I) (kernel W I P) ∧
    (∀ j, μ.map (fun ω ↦ (retained W j ω, (record W I j ω, retained W (j + 1) ω))) =
      μ.map (retained W j) ⊗ₘ kernel W I P) ∧
    (∀ j, μ.map (retained W (j + 1)) = stateKernel (kernel W I P) ∘ₘ μ.map (retained W j)) ∧
    (∀ j, μ.map (retained W j) =
      (fun ν ↦ stateKernel (kernel W I P) ∘ₘ ν)^[j] (μ.map (retained W 0))) := by
  have hK := kernel_markov W I P
  have := W.law_markov
  have hc := restart_chain floor W I P stops known
  refine ⟨hK, fun z ↦ ?_, fun j ↦ ?_, outgoing_minds I stops, hc, hc.joint, hc.step,
    hc.iterate⟩
  · exact respond_apply _ (outcome_measurable W I P) z
  · have h := actual_cutNative hB E floor (hτ j)
    have he : A699Shared.cutEmit E.observed E.receipts (τ j) =
        fun t h ω ↦ W.respond t (retained W j ω) (W.data j ω) h := by
      funext t h ω
      exact W.actual j t h ω
    rw [he] at h
    exact h

/-- 19.13.29, OM1 §1; L759. P: the restart data of 19.13.23, a probability
`π` on complete retained states, a measurable free-encounter set of records.
H: the actual entering laws converge to `π` in total variation; the
limiting free mass is positive. Supplied proof steps: none. C: `π` is
invariant for the same kernel's state marginal; the actual round-j record
law is the image of the actual entering law `ϖ₀ P^j` through the same
computed kernel; the actual free denominator is eventually positive; and for
every measurable joint-act event the actual free-act probability converges
to OM1.1's stationary ratio of integrated free and free-and-event rows.
Forced, no-act and deadline marks stay in the record before conditioning. -/
@[clause "19.13" 29]
theorem result_19_13_29_L759 (floor : A674GeneralNoise.FloorOnly E)
    (W : HomogeneousWorld hB E τ hτ Zw Ξ) (I : Instrument A N n V Λ Zw Ξ Rec)
    (P : WellPosed hB E.observed.member W.respond I)
    (stops : ∀ j ω, τ (j + 1) ω = τ j ω + I.duration (contRecord (cut hB E τ hτ j) ω))
    (known : ∀ j, Measurable[(hτ (j + 1)).measurableSpace] (record W I j))
    (π : Measure (MindsEntering A N n V Λ × Zw)) [IsProbabilityMeasure π]
    (converges : Tendsto (fun j ↦ totalVariation (μ.map (retained W j)) π) atTop (𝓝 0))
    (free : Set Rec) (hf : MeasurableSet free)
    (positive : 0 < (marks (kernel W I P) ∘ₘ π).real free) :
    stateKernel (kernel W I P) ∘ₘ π = π ∧
    (∀ j, μ.map (record W I j) = marks (kernel W I P) ∘ₘ
      ((fun ν ↦ stateKernel (kernel W I P) ∘ₘ ν)^[j] (μ.map (retained W 0)))) ∧
    (∀ᶠ j in atTop, 0 < (μ.map (record W I j)).real free) ∧
    ∀ D, MeasurableSet D →
      Tendsto (fun j ↦ (cond (μ.map (record W I j)) free).real D) atTop
        (𝓝 ((∫ z, (marks (kernel W I P) z).real (free ∩ D) ∂π) /
          (∫ z, (marks (kernel W I P) z).real free ∂π))) := by
  have := kernel_markov W I P
  have hc := restart_chain floor W I P stops known
  have hrec : ∀ j, μ.map (record W I j) = marks (kernel W I P) ∘ₘ μ.map (retained W j) := by
    intro j
    have hm : Measurable (fun ω ↦ (retained W j ω, (record W I j ω, retained W (j + 1) ω))) :=
      (hc.state_measurable j).prodMk ((hc.record_measurable j).prodMk (hc.state_measurable _))
    rw [marks, ← Measure.map_comp _ _ measurable_fst, ← Measure.snd_compProd, ← hc.joint j,
      Measure.snd, Measure.map_map measurable_snd hm, Measure.map_map measurable_fst
        (measurable_snd.comp hm)]
    rfl
  have hfc := free_converges (marks (kernel W I P)) (fun j ↦ μ.map (retained W j)) π converges
    free hf positive
  refine ⟨invariant_of_tendsto _ (fun j ↦ μ.map (retained W j)) π hc.step converges,
    fun j ↦ by rw [hrec j, hc.iterate j], ?_, fun D hD ↦ ?_⟩
  · simpa only [hrec] using hfc.1
  · have h := hfc.2 D hD
    simp only [← hrec] at h
    rwa [A640Standards.KernelError.conditional_real _ free D hf, channel_event π _ (hf.inter hD),
      channel_event π _ hf] at h

/-- 19.13.30, OM1 §1; L759. P: the restart data of 19.13.23 and a
probability `π` on complete retained states. H: the actual entering laws
converge to `π` in total variation. Supplied proof steps: none. C: for every
fixed window length the actual window of records beginning at any encounter,
with its entering and final complete states, has the law of the same
kernel's iterate from that encounter's actual entering law, keeping all
within- and between-encounter dependence; that law converges in total
variation to the stationary window law from `π`, every measurable window
event converges, and a window conditioned on a set of positive limiting mass
has eventually positive mass and converging conditional events. Nothing
uniform in the window length, no product window law and no physical-state
Markov property is asserted. -/
@[clause "19.13" 30]
theorem result_19_13_30_L759 (floor : A674GeneralNoise.FloorOnly E)
    (W : HomogeneousWorld hB E τ hτ Zw Ξ) (I : Instrument A N n V Λ Zw Ξ Rec)
    (P : WellPosed hB E.observed.member W.respond I)
    (stops : ∀ j ω, τ (j + 1) ω = τ j ω + I.duration (contRecord (cut hB E τ hτ j) ω))
    (known : ∀ j, Measurable[(hτ (j + 1)).measurableSpace] (record W I j))
    (π : Measure (MindsEntering A N n V Λ × Zw)) [IsProbabilityMeasure π]
    (converges : Tendsto (fun j ↦ totalVariation (μ.map (retained W j)) π) atTop (𝓝 0))
    (m : ℕ) :
    (∀ j, μ.map (Chain.windowAt (retained W) (record W I) j m) =
      window (kernel W I P) m ∘ₘ μ.map (retained W j)) ∧
    Tendsto (fun j ↦ totalVariation (μ.map (Chain.windowAt (retained W) (record W I) j m))
      (window (kernel W I P) m ∘ₘ π)) atTop (𝓝 0) ∧
    (∀ S, MeasurableSet S →
      Tendsto (fun j ↦ (μ.map (Chain.windowAt (retained W) (record W I) j m)).real S) atTop
        (𝓝 ((window (kernel W I P) m ∘ₘ π).real S))) ∧
    ∀ free, MeasurableSet free → 0 < (window (kernel W I P) m ∘ₘ π).real free →
      (∀ᶠ j in atTop, 0 < (μ.map (Chain.windowAt (retained W) (record W I) j m)).real free) ∧
      ∀ S, MeasurableSet S →
        Tendsto (fun j ↦ (cond (μ.map (Chain.windowAt (retained W) (record W I) j m)) free).real S)
          atTop (𝓝 ((cond (window (kernel W I P) m ∘ₘ π) free).real S)) := by
  have := kernel_markov W I P
  have hc := restart_chain floor W I P stops known
  have hw := hc.window_law
  have ht := channel_converges (window (kernel W I P) m) (fun j ↦ μ.map (retained W j)) π converges
  refine ⟨fun j ↦ hw j m, by simpa only [hw] using ht, fun S hS ↦ ?_, fun free hf hpos ↦ ?_⟩
  · simpa only [hw] using event_converges _ _ ht S hS
  · simpa only [hw] using free_converges (window (kernel W I P) m)
      (fun j ↦ μ.map (retained W j)) π converges free hf hpos

end
end MindFormal.A759CompleteRestart
