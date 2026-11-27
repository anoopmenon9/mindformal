import MindFormal.Run.Ground
import MindFormal.Run.PhysicalGroupGlobal
import MindFormal.Tools.ContinuousSources
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Primitive joint world program. The world has its own source coordinates,
jointly Brownian with the minds on their original filtration, and an initial
memory known at zero. Its input program reads that memory, the source past,
and the strict action past. No constructed run or continuation law is a field.
The source-program restriction replaces L10's unspecified progressive randomness. -/
structure GroupEquationWorld {Ω A : Type*} [MeasurableSpace Ω]
    {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
    {J : Type*} [Fintype J]
    (I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J)
    (G : EquationGround Ω J) where
  Memory : Type
  memorySpace : MeasurableSpace Memory
  Private : Type
  privateFinite : Fintype Private
  privateSource : Private → ℝ≥0 → Ω → ℝ
  sourceLaw : BrownianFiltration G.μ G.filtration (Sum.elim G.brownian privateSource)
  initial : Ω → Memory
  initial_measurable : @Measurable Ω Memory (G.filtration 0) memorySpace initial
  emit : ℝ≥0 → ((a : A) → FiniteActionHistory (Fin (N a))) →
    Memory → (J ⊕ Private → C(ℝ≥0, ℝ)) → (a : A) → Fin (N a) → ℝ
  emit_joint : letI := memorySpace
    ∀ a, Measurable (fun p :
      ((Memory × (J ⊕ Private → C(ℝ≥0, ℝ))) × FiniteClocks.Histories A N) × ℝ≥0 ↦
        emit p.2 (fun b ↦ actionPast p.2 (p.1.2 b).val) p.1.1.1 p.1.1.2 a)
  bound : ∀ (m : Memory) (w : J ⊕ Private → C(ℝ≥0, ℝ))
    (h : FiniteClocks.Histories A N) a (H : ℝ≥0),
    ∃ U : ℝ, 0 ≤ U ∧ ∀ t ≤ H,
      ‖emit t (fun b ↦ actionPast t (h b).val) m
        (fun j ↦ SourceReplay.stopped t (w j)) a‖ ≤ U
  positive : ∀ m w (h : FiniteClocks.Histories A N) a (t : ℝ≥0),
    0 ≤ emit t (fun b ↦ actionPast t (h b).val) m w a
  supported : ∀ m w (h : FiniteClocks.Histories A N) a (t : ℝ≥0),
    ∀ i, i ∉ (I a).sensed → emit t (fun b ↦ actionPast t (h b).val) m w a i = 0

attribute [instance] GroupEquationWorld.memorySpace GroupEquationWorld.privateFinite

variable {Ω A : Type*} [MeasurableSpace Ω]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}

/-- All member and private world sources, on the one original ground. -/
def GroupEquationWorld.sources (W : GroupEquationWorld I G) :=
  BrownianFiltration.continuousSources (Sum.elim G.brownian W.privateSource)

/-- Evaluate the primitive world program on a given memory and sources. -/
def GroupEquationWorld.program (W : GroupEquationWorld I G) (m : W.Memory)
    (w : J ⊕ W.Private → C(ℝ≥0, ℝ)) (t : ℝ)
    (h : (a : A) → FiniteActionHistory (Fin (N a))) :=
  W.emit t.toNNReal h m (fun j ↦ SourceReplay.stopped t.toNNReal (w j))

/-- The world is computed from its primitive program and realized sources. -/
def GroupEquationWorld.world (W : GroupEquationWorld I G) (t : ℝ)
    (h : (a : A) → FiniteActionHistory (Fin (N a))) (ω : Ω) :=
  W.program (W.initial ω) (W.sources ω) t h

/-- Joint measurability of replaying the primitive world on arbitrary
continuous source paths and prescribed chronological action histories. -/
theorem GroupEquationWorld.program_joint (W : GroupEquationWorld I G) (a : A) :
    Measurable (fun p :
      ((W.Memory × (J ⊕ W.Private → C(ℝ≥0, ℝ))) × FiniteClocks.Histories A N) × ℝ≥0 ↦
      W.program p.1.1.1 p.1.1.2 p.2 (fun b ↦ actionPast p.2 (p.1.2 b).val) a) := by
  have hw : Measurable (fun p :
      ((W.Memory × (J ⊕ W.Private → C(ℝ≥0, ℝ))) × FiniteClocks.Histories A N) × ℝ≥0 ↦
      fun j ↦ SourceReplay.stopped p.2 (p.1.1.2 j)) :=
    Measurable.of_eval fun j ↦ SourceReplay.measurable_stopped.comp
      (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst.fst.snd))
  convert (W.emit_joint a).comp
    (((measurable_fst.fst.fst.prodMk hw).prodMk measurable_fst.snd).prodMk measurable_snd)
      using 1
  funext p
  simp only [program, Real.toNNReal_coe]
  rfl

theorem GroupEquationWorld.joint (W : GroupEquationWorld I G)
    (complete : CompletedEquationGround G) (a : A) :
    Measurable (fun p : (Ω × FiniteClocks.Histories A N) × ℝ≥0 ↦
      W.world p.2 (fun b ↦ actionPast p.2 (p.1.2 b).val) p.1.1 a) := by
  have hs := W.sourceLaw.continuousSources_measurable complete
  have hm := W.initial_measurable.mono (G.filtration.le 0) le_rfl
  have hw : Measurable (fun p : (Ω × FiniteClocks.Histories A N) × ℝ≥0 ↦
      fun j ↦ SourceReplay.stopped p.2 (W.sources p.1.1 j)) :=
    Measurable.of_eval fun j ↦ SourceReplay.measurable_stopped.comp
      (measurable_snd.prodMk (((measurable_pi_apply j).comp hs).comp measurable_fst.fst))
  convert (W.emit_joint a).comp
    ((((hm.comp measurable_fst.fst).prodMk hw).prodMk measurable_fst.snd).prodMk
      measurable_snd) using 1
  funext p
  simp only [world, program, Real.toNNReal_coe]
  rfl

/-- Erasing sources after H changes no world read at t≤H. This is derived
from the primitive program's stopped-source argument. -/
theorem GroupEquationWorld.source_prefix (W : GroupEquationWorld I G)
    (m : W.Memory) (w : J ⊕ W.Private → C(ℝ≥0, ℝ)) (h) {t H : ℝ≥0} (ht : t ≤ H) :
    W.emit t h m (fun j ↦ SourceReplay.stopped t (SourceReplay.stopped H (w j))) =
      W.emit t h m (fun j ↦ SourceReplay.stopped t (w j)) := by
  congr 1
  funext j
  ext s
  change w j (min (min s t) H) = w j (min s t)
  rw [min_eq_left ((min_le_right _ _).trans ht)]

theorem GroupEquationWorld.progressive (W : GroupEquationWorld I G)
    (complete : CompletedEquationGround G) (H : ℝ≥0) (a : A) :
    Measurable[((G.filtration H).prod (inferInstance : MeasurableSpace
      (FiniteClocks.Histories A N))).prod
      (inferInstance : MeasurableSpace (HorizonTime (H : ℝ)))]
      (fun p : (Ω × FiniteClocks.Histories A N) × HorizonTime (H : ℝ) ↦
        W.world p.2 (fun b ↦ actionPast p.2 (p.1.2 b).val) p.1.1 a) := by
  have hm := W.initial_measurable.mono (G.filtration.mono (show (0 : ℝ≥0) ≤ H from bot_le))
    le_rfl
  have hw j s := (W.sourceLaw.continuousSources_adapted complete j (min s H)).mono
    (G.filtration.mono (min_le_right _ _)) le_rfl
  have hemit := W.emit_joint a
  have hpref := W.source_prefix
  let sources := W.sources
  let initial := W.initial
  let : MeasurableSpace Ω := G.filtration H
  have hpath : Measurable (fun ω j ↦ SourceReplay.stopped H (sources ω j)) :=
    Measurable.of_eval fun j ↦ ContinuousMap.measurable_iff_eval.mpr (hw j)
  have ht : Measurable (fun p : (Ω × FiniteClocks.Histories A N) × HorizonTime (H : ℝ) ↦
      (⟨p.2.val, p.2.property.1⟩ : ℝ≥0)) :=
    (measurable_subtype_coe.comp measurable_snd).subtype_mk
  have hs : Measurable (fun p : (Ω × FiniteClocks.Histories A N) × HorizonTime (H : ℝ) ↦
      fun j ↦ SourceReplay.stopped ⟨p.2.val, p.2.property.1⟩
        (SourceReplay.stopped H (sources p.1.1 j))) :=
    Measurable.of_eval fun j ↦ SourceReplay.measurable_stopped.comp
      (ht.prodMk (((measurable_pi_apply j).comp hpath).comp measurable_fst.fst))
  convert hemit.comp
    ((((hm.comp measurable_fst.fst).prodMk hs).prodMk measurable_fst.snd).prodMk ht) using 1
  funext p
  dsimp only [Function.comp_apply, world, program]
  rw [show p.2.val.toNNReal = (⟨p.2.val, p.2.property.1⟩ : ℝ≥0) from
    Subtype.ext (Real.coe_toNNReal _ p.2.property.1)]
  exact congrFun (hpref (initial p.1.1) (sources p.1.1)
    (fun b ↦ actionPast p.2 (p.1.2 b).val) p.2.property.2) a |>.symm

theorem GroupEquationWorld.common_bound (W : GroupEquationWorld I G) :
    ∀ᵐ ω ∂G.μ, ∀ h : FiniteClocks.Histories A N, ∀ a H, 0 ≤ H →
      ∃ U : ℝ, 0 ≤ U ∧ ∀ t ∈ Icc 0 H,
        ‖W.world t (fun b ↦ actionPast t (h b).val) ω a‖ ≤ U := by
  apply Filter.Eventually.of_forall
  intro ω h a H hH
  obtain ⟨U, hU, hu⟩ := W.bound (W.initial ω) (W.sources ω) h a ⟨H, hH⟩
  refine ⟨U, hU, fun t ht ↦ ?_⟩
  simpa only [world, program, Real.coe_toNNReal _ ht.1] using
    hu t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)

theorem GroupEquationWorld.nonnegative (W : GroupEquationWorld I G)
    (ω) (h : FiniteClocks.Histories A N) (a) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ W.world t (fun b ↦ actionPast t (h b).val) ω a := by
  simpa only [world, program, Real.coe_toNNReal _ ht] using W.positive (W.initial ω)
    (fun j ↦ SourceReplay.stopped t.toNNReal (W.sources ω j)) h a t.toNNReal

theorem GroupEquationWorld.off_sensed (W : GroupEquationWorld I G)
    (ω) (h : FiniteClocks.Histories A N) (a) (t : ℝ) (ht : 0 ≤ t)
    (i) (hi : i ∉ (I a).sensed) :
    W.world t (fun b ↦ actionPast t (h b).val) ω a i = 0 := by
  simpa only [world, program, Real.coe_toNNReal _ ht] using W.supported (W.initial ω)
    (fun j ↦ SourceReplay.stopped t.toNNReal (W.sources ω j)) h a t.toNNReal i hi

end
end MindFormal
