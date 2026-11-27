import MindFormal.Run.AdmittedGroup
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω A : Type*} [MeasurableSpace Ω]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]

/-- A world with persistent scalar Brownian memory of its own. Its private
source is independent of every member source on the supplied joint ground;
the sensed signal is bounded and strictly positive. No equal member sizes
or pauses are required. The joint source law is primitive ground data. -/
def brownianMemoryWorld
    (I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J)
    (G : EquationGround Ω J) (privateSource : ℝ≥0 → Ω → ℝ)
    (joint : BrownianFiltration G.μ G.filtration
      (Sum.elim G.brownian (fun _ : Unit ↦ privateSource)))
    (memory : ℝ) : GroupEquationWorld I G where
  Memory := ℝ
  memorySpace := inferInstance
  Private := Unit
  privateFinite := inferInstance
  privateSource := fun _ ↦ privateSource
  sourceLaw := joint
  initial := fun _ ↦ memory
  initial_measurable := measurable_const
  emit := fun t _ m w a i ↦ if i ∈ (I a).sensed then 2 + Real.sin (m + w (.inr ()) t) else 0
  emit_joint := by
    intro a
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ (I a).sensed
    · simp only [hi, ite_true]
      have hv : Measurable (fun p :
          ((ℝ × (J ⊕ Unit → C(ℝ≥0, ℝ))) × FiniteClocks.Histories A N) × ℝ≥0 ↦
          p.1.1.2 (.inr ()) p.2) :=
        continuous_eval.measurable.comp
          (((measurable_pi_apply (Sum.inr ())).comp measurable_fst.fst.snd).prodMk
            measurable_snd)
      exact (measurable_fst.fst.fst.add hv).sin.const_add 2
    · simp only [hi, ite_false]
      exact measurable_const
  bound := by
    intro m w h a H
    refine ⟨3, by norm_num, fun t _ ↦ ?_⟩
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)).mpr
    intro i
    simp only [SourceReplay.stopped, ContinuousMap.coe_mk, min_self]
    split_ifs
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [Real.neg_one_le_sin (m + w (.inr ()) t),
        Real.sin_le_one (m + w (.inr ()) t)]
    · norm_num
  positive := by
    intro m w h a t i
    change (0 : ℝ) ≤ if i ∈ (I a).sensed then
      2 + Real.sin (m + w (.inr ()) t) else 0
    split_ifs
    · linarith [Real.neg_one_le_sin (m + w (.inr ()) t)]
    · rfl
  supported := by
    intro m w h a t i hi
    simp only [hi, ite_false]

/-- The world remembers its entering scalar value and accumulates its
own source increments; it is not a stateless or deterministic world. -/
def brownianWorldMemory (memory : ℝ) (privateSource : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ := memory + privateSource t ω

omit [MeasurableSpace Ω] in
/-- The world's future memory is reconstructed from its current memory
and its own fresh increment, pathwise and at an arbitrary encounter. -/
theorem brownianWorldMemory_restart (memory : ℝ) (privateSource : ℝ≥0 → Ω → ℝ)
    (τ : Ω → ℝ≥0) (ω : Ω) (t : ℝ≥0) :
    brownianWorldMemory memory privateSource (τ ω + t) ω =
      brownianWorldMemory memory privateSource (τ ω) ω +
        (privateSource (τ ω + t) ω - privateSource (τ ω) ω) := by
  unfold brownianWorldMemory
  ring

omit [Fintype J] in
/-- A positive-time private memory increment has a nondegenerate Gaussian
law. Thus the inhabited world has randomness of its own, even if a member
has no sensed port. Sensed inputs are supplied by the same world's program. -/
theorem brownianWorldMemory_increment_law
    (G : EquationGround Ω J) (privateSource : ℝ≥0 → Ω → ℝ)
    (joint : BrownianFiltration G.μ G.filtration
      (Sum.elim G.brownian (fun _ : Unit ↦ privateSource)))
    (memory : ℝ) (s t : ℝ≥0) :
    HasLaw (fun ω ↦ brownianWorldMemory memory privateSource (s + t) ω -
      brownianWorldMemory memory privateSource s ω) (gaussianReal 0 t) G.μ := by
  have h := (joint.brownian (.inr ())).hasLaw_sub (s + t) s
  have he : (fun ω ↦ brownianWorldMemory memory privateSource (s + t) ω -
      brownianWorldMemory memory privateSource s ω) =
        (fun ω ↦ privateSource (s + t) ω - privateSource s ω) := by
    funext ω
    unfold brownianWorldMemory
    ring
  rw [he]
  have hv : nndist (s + t).val s.val = t := by
    apply NNReal.eq
    simp
  rw [hv] at h
  exact h

/-- The inhabited world's actual signal uses its evolving private memory,
simultaneously at all times and for every strict action history. -/
theorem brownianMemoryWorld_signal
    (I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J)
    (G : EquationGround Ω J) (privateSource : ℝ≥0 → Ω → ℝ)
    (joint : BrownianFiltration G.μ G.filtration
      (Sum.elim G.brownian (fun _ : Unit ↦ privateSource))) (memory : ℝ) :
    ∀ᵐ ω ∂G.μ, ∀ (t : ℝ≥0) h a i,
      (brownianMemoryWorld I G privateSource joint memory).world t h ω a i =
        if i ∈ (I a).sensed then
          2 + Real.sin (brownianWorldMemory memory privateSource t ω) else 0 := by
  filter_upwards [joint.continuousSources_eq] with ω hω
  intro t h a i
  simp only [GroupEquationWorld.world, GroupEquationWorld.program,
    GroupEquationWorld.sources, brownianMemoryWorld, Real.toNNReal_coe,
    SourceReplay.stopped, ContinuousMap.coe_mk, min_self, hω,
    Sum.elim_inr, brownianWorldMemory]

omit [Fintype J] in
/-- The private memory source is independent of each member's source.
This separates world randomness from a relabeling of member innovations. -/
theorem brownianWorldMemory_private
    (G : EquationGround Ω J) (privateSource : ℝ≥0 → Ω → ℝ)
    (joint : BrownianFiltration G.μ G.filtration
      (Sum.elim G.brownian (fun _ : Unit ↦ privateSource))) (j : J) :
    IndepFun (fun ω t ↦ privateSource t ω) (fun ω t ↦ G.brownian j t ω) G.μ :=
  joint.joint_independent.indepFun (by simp : (Sum.inr () : J ⊕ Unit) ≠ Sum.inl j)

/-- The private-memory world inhabits the same group constructor for any
finite nonempty family of differing sizes. Unique native solutions and
own-noise member identification are consequences, not fields of the example. -/
theorem brownianMemoryWorld_group_exists_unique [Fintype A] [Nonempty A]
    (I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J)
    (admission : ∀ a, InstanceAdmission (I a))
    (constant : ∀ a, ConstantInstanceNoise (I a))
    (G : EquationGround Ω J) (complete : CompletedEquationGround G)
    (privateSource : ℝ≥0 → Ω → ℝ)
    (joint : BrownianFiltration G.μ G.filtration
      (Sum.elim G.brownian (fun _ : Unit ↦ privateSource))) (memory : ℝ)
    (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a)) :
    let E : AdmittedGroup Ω A N n T Λ J :=
      ⟨I, admission, constant, G, complete,
        brownianMemoryWorld I G privateSource joint memory, start⟩
    (∀ ω (H : ℝ≥0), ∃! p :
      ((a : A) → C(HorizonTime (H : ℝ), PhysicalState (N a) (n a) (T a) (Λ a))) ×
        FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1),
      PhysicalGroupSolution ((E.data.globalData ω).toFinite H) p.1 p.2) ∧
    ∀ᵐ ω ∂G.μ, ∀ a t,
      (E.data.globalData ω).path a t =
        ((E.member a).data.toPhysicalBrownianData.globalData ω).path t :=
  admittedGroup_exists_unique I admission constant G complete
    (brownianMemoryWorld I G privateSource joint memory) start

/-- For this declared Brownian-memory world, the complete future input
program is reconstructed from the current scalar memory and fresh source
increments. This is a pathwise identity at every cut and for arbitrary
continuous source paths. This particular world ignores the action history;
the theorem does not cover general action-responsive memory programs. -/
theorem brownianMemoryWorld_program_restart
    (I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J)
    (G : EquationGround Ω J) (privateSource : ℝ≥0 → Ω → ℝ)
    (joint : BrownianFiltration G.μ G.filtration
      (Sum.elim G.brownian (fun _ : Unit ↦ privateSource)))
    (memory : ℝ) (w : J ⊕ Unit → C(ℝ≥0, ℝ)) (c t : ℝ≥0)
    (past future : (a : A) → FiniteActionHistory (Fin (N a))) :
    (brownianMemoryWorld I G privateSource joint memory).program memory w (c + t) past =
      (brownianMemoryWorld I G privateSource joint memory).program
        (memory + w (.inr ()) c) (fun j ↦ SourceReplay.shifted c (w j)) t future := by
  funext a i
  simp only [← NNReal.coe_add, GroupEquationWorld.program, brownianMemoryWorld,
    Real.toNNReal_coe, SourceReplay.stopped, SourceReplay.shifted,
    ContinuousMap.coe_mk, min_self]
  congr 3
  ring

omit [Fintype J] in
/-- Current private memory is measurable in the stopped whole past. Its
only retained coordinate is a real number; no source path is retained. -/
theorem brownianMemoryWorld_stopped_memory [Countable J]
    (G : EquationGround Ω J) (complete : CompletedEquationGround G)
    (privateSource : ℝ≥0 → Ω → ℝ)
    (joint : BrownianFiltration G.μ G.filtration
      (Sum.elim G.brownian (fun _ : Unit ↦ privateSource)))
    (memory : ℝ) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace] (fun ω ↦ memory +
      BrownianFiltration.continuousSources
        (Sum.elim G.brownian (fun _ : Unit ↦ privateSource)) ω (.inr ()) (τ ω)) := by
  have hm := joint.stoppedSources_measurable complete hτ
  have ht : Measurable[hτ.measurableSpace] τ := by
    simpa only [WithTop.untopD_coe] using hτ.measurable.untopD 0
  have he : Measurable[hτ.measurableSpace] (fun ω ↦
      SourceReplay.stopped (τ ω)
        (BrownianFiltration.continuousSources
          (Sum.elim G.brownian (fun _ : Unit ↦ privateSource)) ω (.inr ())) (τ ω)) :=
    continuous_eval.measurable.comp
      (((measurable_pi_apply (Sum.inr ())).comp hm).prodMk ht)
  simpa only [SourceReplay.stopped, ContinuousMap.coe_mk, min_self] using he.const_add memory

end
end MindFormal
