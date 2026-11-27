import MindFormal.Run.HomogeneousEndpoint
import MindFormal.Run.GroupTransition
import MindFormal.Run.CurrentInvariant
import MindFormal.Tools.MinorizedInvariant
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}

namespace HomogeneousGroupWorld
variable (W : HomogeneousGroupWorld I G) (admission : ∀ a, InstanceAdmission (I a))
  (constant : ∀ a, ConstantInstanceNoise (I a)) (complete : CompletedEquationGround G)
  (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a))

local notation "E" => W.group admission constant complete start
local notation "X" => W.currentState admission constant complete start
local notation "P" => W.program admission constant complete start

local instance : IsProbabilityMeasure (E).freshLaw := AdmittedGroup.freshLaw_probability E

/-- The original future native records on one fixed elapsed horizon,
computed by observing the original physical paths, not by the new segment. -/
def actualHistories (τ : Ω → ℝ≥0) (H : ℝ≥0) (ω : Ω) :
    FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) :=
  let D := ((E).data.globalData ω).toFinite (τ ω + H)
  D.futureHistories ⟨τ ω, (τ ω).coe_nonneg, by
    change (τ ω : ℝ) ≤ (τ ω : ℝ) + H
    linarith [H.coe_nonneg]⟩

/-- Every original reindexed future slot equals the segment's native slot,
with absence and cut-time conventions inherited from the proved splice. -/
theorem histories_actual (τ : Ω → ℝ≥0) (H : ℝ≥0) :
    W.actualHistories admission constant complete start τ H =ᵐ[G.μ]
      fun ω ↦ ((P H).residual (X τ ω, BrownianFiltration.continuousFuture
        (Sum.elim G.brownian W.world.privateSource) τ ω)).history := by
  filter_upwards [admittedGroup_replay_data E,
    W.cutState_actual admission constant complete start τ (fun ω ↦ τ ω + H)
      (fun _ ↦ le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ H from bot_le))] with ω hd hs
  let p : (E).ReplayInput := (fun a ↦ (start a).state ω, W.world.initial ω, W.world.sources ω)
  let c : HorizonTime ((τ ω + H : ℝ≥0) : ℝ) :=
    ⟨τ ω, (τ ω).coe_nonneg, by change (τ ω : ℝ) ≤ (τ ω : ℝ) + H; linarith [H.coe_nonneg]⟩
  have he := (W.cut_continuation admission constant complete start p (τ ω + H) c).1
  have hsize : (⟨((τ ω + H : ℝ≥0) : ℝ) - c, sub_nonneg.mpr c.property.2⟩ : ℝ≥0) = H := by
    apply NNReal.eq
    change (τ ω : ℝ) + H - τ ω = H
    ring
  rw [hsize, hs] at he
  change (((E).replayData p).toFinite (τ ω + H)).futureHistories c = _ at he
  rw [hd] at he
  exact he

/-- Original entering state, departing state and every native timed slot. -/
def actualRecord (τ : Ω → ℝ≥0) (H : ℝ≥0) (ω : Ω) : (P H).Record :=
  ((X τ ω, X (fun ω ↦ τ ω + H) ω),
    W.actualHistories admission constant complete start τ H ω)

theorem record_actual (τ : Ω → ℝ≥0) (H : ℝ≥0) :
    W.actualRecord admission constant complete start τ H =ᵐ[G.μ]
      fun ω ↦ (P H).record (X τ ω, BrownianFiltration.continuousFuture
        (Sum.elim G.brownian W.world.privateSource) τ ω) := by
  filter_upwards [W.update_actual admission constant complete start τ H,
    W.histories_actual admission constant complete start τ H] with ω hx hh
  exact congrArg₂ Prod.mk (congrArg (Prod.mk (X τ ω)) hx) hh

/-- The entire next marked record, conditional on the whole stopped past,
is obtained by averaging the original segment constructor over its own
fresh-source measure. The record includes every member's two native clocks. -/
theorem record_condExp {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) (H : ℝ≥0)
    (f : (P H).Record → ℝ) (hf : Measurable f)
    (hi : Integrable (fun ω ↦ f (W.actualRecord admission constant complete start τ H ω)) G.μ) :
    G.μ[fun ω ↦ f (W.actualRecord admission constant complete start τ H ω) | hτ.measurableSpace]
      =ᵐ[G.μ] fun ω ↦ ∫ w, f ((P H).record (X τ ω,w)) ∂(E).freshLaw := by
  have := G.probability
  have he := (W.record_actual admission constant complete start τ H).fun_comp f
  exact (condExp_congr_ae he).trans
    (W.world.sourceLaw.condExp_continuousFuture complete hτ
      (W.currentState_measurable admission constant complete start hτ)
      (hf.comp (P H).record_measurable) (hi.congr he))

/-- The actual entering state and fresh sources have the product law,
derived from independence of the entire stopped past. -/
theorem input_distribution {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    G.μ.map (fun ω ↦ (X τ ω, BrownianFiltration.continuousFuture
      (Sum.elim G.brownian W.world.privateSource) τ ω)) =
      (G.μ.map (X τ)).prod (E).freshLaw := by
  have := G.probability
  have hX := W.currentState_measurable admission constant complete start hτ
  have hXa := hX.mono hτ.measurableSpace_le le_rfl
  have hw := W.world.sourceLaw.continuousFuture_measurable complete hτ
  have hind : IndepFun (X τ) (BrownianFiltration.continuousFuture
      (Sum.elim G.brownian W.world.privateSource) τ) G.μ :=
    (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_left
      (W.world.sourceLaw.continuousFuture_indep hτ).symm hX.comap_le)
  have hp := hind.map_prod_eq_prod_map_map hXa.aemeasurable hw.aemeasurable
  rw [W.world.sourceLaw.map_continuousFuture complete hτ] at hp
  exact hp

/-- One actual encounter advances the current-state distribution by the
identified kernel. No product or restart law is supplied as a premise. -/
theorem next_distribution {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) (H : ℝ≥0) :
    G.μ.map (X (fun ω ↦ τ ω + H)) = (P H).kernel (E).freshLaw ∘ₘ G.μ.map (X τ) := by
  have := G.probability
  have hXa := (W.currentState_measurable admission constant complete start hτ).mono
    hτ.measurableSpace_le le_rfl
  have hw := W.world.sourceLaw.continuousFuture_measurable complete hτ
  rw [Measure.map_congr (W.update_actual admission constant complete start τ H)]
  change G.μ.map ((P H).update ∘ fun ω ↦ (X τ ω,
    BrownianFiltration.continuousFuture
      (Sum.elim G.brownian W.world.privateSource) τ ω)) = _
  rw [← Measure.map_map (P H).update_measurable (hXa.prodMk hw),
    W.input_distribution admission constant complete start hτ]
  exact ((P H).kernel_comp (E).freshLaw (G.μ.map (X τ))).symm

/-- Equality of the complete next-record laws of the original process
and the existing segment solver, including both native clocks. -/
theorem record_distribution {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) (H : ℝ≥0) :
    G.μ.map (W.actualRecord admission constant complete start τ H) =
      ((G.μ.map (X τ)).prod (E).freshLaw).map (P H).record := by
  have hXa := (W.currentState_measurable admission constant complete start hτ).mono
    hτ.measurableSpace_le le_rfl
  have hw := W.world.sourceLaw.continuousFuture_measurable complete hτ
  rw [Measure.map_congr (W.record_actual admission constant complete start τ H)]
  change G.μ.map ((P H).record ∘ fun ω ↦ (X τ ω,
    BrownianFiltration.continuousFuture
      (Sum.elim G.brownian W.world.privateSource) τ ω)) = _
  rw [← Measure.map_map (P H).record_measurable (hXa.prodMk hw),
    W.input_distribution admission constant complete start hτ]

/-- The nth actual fixed-length encounter state has the nth iterate of
the identified kernel. Initial preparation is its actual distribution. -/
theorem iterate_distribution {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) (H : ℝ≥0) (k : ℕ) :
    G.μ.map (X (fun ω ↦ τ ω + k * H)) =
      MinorizedInvariant.iterate ((P H).kernel (E).freshLaw) (G.μ.map (X τ)) k := by
  induction k with
  | zero => simp only [Nat.cast_zero, zero_mul, add_zero, MinorizedInvariant.iterate_zero]
  | succ k ih =>
    have hk := isStoppingTime_add_const hτ (k * H)
    simp only [← WithTop.coe_add] at hk
    have he := W.next_distribution admission constant complete start hk H
    have htime : (fun ω ↦ τ ω + (k + 1 : ℕ) * H) =
        (fun ω ↦ (τ ω + k * H) + H) := by funext ω; push_cast; ring
    rw [htime, he, MinorizedInvariant.iterate_succ, ih]

/-- At every encounter in a finite sequence the full next-record law is
the same constructed marked kernel conditional on the whole original past.
Together with iterate_distribution this supplies the iterated native chain,
including dependence among records at distinct encounters. -/
theorem iterate_record_condExp {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0) (k : ℕ) (f : (P H).Record → ℝ) (hf : Measurable f)
    (hi : Integrable (fun ω ↦ f
      (W.actualRecord admission constant complete start (fun ω ↦ τ ω + k * H) H ω)) G.μ) :
    ∃ hk : IsStoppingTime G.filtration (fun ω ↦ ((τ ω + k * H : ℝ≥0) : WithTop ℝ≥0)),
      G.μ[fun ω ↦ f (W.actualRecord admission constant complete start
        (fun ω ↦ τ ω + k * H) H ω) | hk.measurableSpace] =ᵐ[G.μ]
        fun ω ↦ ∫ w, f ((P H).record (X (fun ω ↦ τ ω + k * H) ω,w)) ∂(E).freshLaw := by
  have hk := isStoppingTime_add_const hτ (k * H)
  simp only [← WithTop.coe_add] at hk
  exact ⟨hk, W.record_condExp admission constant complete start hk H f hf hi⟩

/-- Feller continuity and tight Cesàro occupations, exactly as in OM1,
construct an invariant probability of the identified original transition. -/
theorem native_feller_invariant [MetricSpace W.world.Memory]
    [SecondCountableTopology W.world.Memory] [BorelSpace W.world.Memory]
    (H : ℝ≥0) (μ : ProbabilityMeasure (P H).State)
    (feller : ∀ f : (P H).State →ᵇ ℝ, Continuous (fun x ↦ ∫ y, f y ∂(P H).kernel (E).freshLaw x))
    (tight : IsTightMeasureSet {η : Measure (P H).State |
      ∃ k, η = (FellerInvariant.average ((P H).kernel (E).freshLaw) μ k : Measure (P H).State)}) :
    ∃ π : ProbabilityMeasure (P H).State, (P H).Invariant (E).freshLaw π :=
  (P H).exists_invariant (E).freshLaw μ feller tight

/-- Under OM1's positive uniform block minorization, the actual current
state distributions converge with its geometric bound to a constructed
invariant probability. No settled witness or stronger recurrence is imposed. -/
theorem native_minorized_convergence {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0) (ν : Measure (P H).State) [IsProbabilityMeasure ν]
    (ε : ℝ≥0∞) (hε : ε ≤ 1) (hpos : ε ≠ 0) (m : ℕ) (hm : 0 < m)
    (block : ∀ x, ε • ν ≤ MinorizedInvariant.power ((P H).kernel (E).freshLaw) m x) :
    ∃ π : Measure (P H).State, IsProbabilityMeasure π ∧ (P H).Invariant (E).freshLaw π ∧
      (∀ (k : ℕ) (s : Set (P H).State),
        |(G.μ.map (X (fun ω ↦ τ ω + k * H)) s).toReal - (π s).toReal| ≤
          (1-ε).toReal ^ (k/m)) ∧
      Filter.Tendsto (fun k : ℕ ↦ (1-ε).toReal ^ (k/m)) Filter.atTop (nhds 0) := by
  have := G.probability
  have hX := (W.currentState_measurable admission constant complete start hτ).mono
    hτ.measurableSpace_le le_rfl
  have : IsProbabilityMeasure (G.μ.map (X τ)) := inferInstance
  have : IsProbabilityMeasure (E).freshLaw := AdmittedGroup.freshLaw_probability E
  obtain ⟨π,hp,hi,hb⟩ := MinorizedInvariant.exists_invariant_blocks
    ((P H).kernel (E).freshLaw) ν ε hε m hpos block
  refine ⟨π,hp,hi,?_,MinorizedInvariant.rate_tendsto ε hε hpos hm⟩
  intro k s
  rw [W.iterate_distribution admission constant complete start hτ H k]
  exact hb (G.μ.map (X τ)) k s

/-- The invariant probability of the identified original transition is
unique under the stated positive block minorization. -/
theorem native_minorized_unique (H : ℝ≥0)
    (ν : Measure (P H).State) [IsProbabilityMeasure ν]
    (ε : ℝ≥0∞) (hε : ε ≤ 1) (hpos : ε ≠ 0) (m : ℕ)
    (block : ∀ x, ε • ν ≤ MinorizedInvariant.power ((P H).kernel (E).freshLaw) m x)
    (π ζ : Measure (P H).State) [IsProbabilityMeasure π] [IsProbabilityMeasure ζ]
    (hπ : (P H).Invariant (E).freshLaw π) (hζ : (P H).Invariant (E).freshLaw ζ) : π = ζ :=
  MinorizedInvariant.invariant_unique_blocks ((P H).kernel (E).freshLaw)
    ν ε hε m hpos block π ζ hπ hζ

end HomogeneousGroupWorld
end
end MindFormal
