import MindFormal.Run.ActMemorySplice
import MindFormal.Run.AdmittedCurrentSegment
import MindFormal.Run.AdmittedCurrentState
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory RetainedClock
open scoped NNReal

variable {A : Type*} [Fintype A] {N : A → ℕ}

/-- Joint measurability of the actual act-memory formula, including its
random finite record lengths. No update measurability certificate is data. -/
theorem groupActMemory_measurable :
    Measurable (fun p : ((ℝ × ℝ) × ℝ × ℝ) ×
        ((a : A) → FiniteActionHistory (Fin (N a))) ↦
      groupActMemory p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  have hc a : Measurable (fun p : ((ℝ × ℝ) × ℝ × ℝ) ×
      ((a : A) → FiniteActionHistory (Fin (N a))) ↦
      (nextIndex (p.2 a) : ℝ)) :=
    (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp
      (nextIndex_measurable.comp ((measurable_pi_apply a).comp measurable_snd))
  have hs a := historyTimes_sum_measurable.comp
    ((measurable_pi_apply a).comp
      (measurable_snd : Measurable (Prod.snd :
        ((ℝ × ℝ) × ℝ × ℝ) × ((a : A) → FiniteActionHistory (Fin (N a))) → _)))
  exact (((measurable_fst.fst.fst.add
    (measurable_fst.fst.snd.mul measurable_fst.snd.fst)).add
      measurable_fst.snd.snd).add (Finset.measurable_sum _
        (fun a _ ↦ (measurable_fst.snd.fst.mul (hc a)).sub (hs a)))).prodMk
    (measurable_fst.fst.snd.add (Finset.measurable_sum _ (fun a _ ↦ hc a)))

variable {Ω : Type*} [MeasurableSpace Ω] [Nonempty A]
  {n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]

/-- A homogeneous memory subclass of the existing world interface.
Composition is a primitive rule on cut-valid prescribed received records
and source paths, not a sufficient-state or coupled restart assumption.
The memory update is measurable and sees no source after its read time. -/
structure HomogeneousGroupWorld
    (I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J)
    (G : EquationGround Ω J) where
  world : GroupEquationWorld I G
  advance : world.Memory → (J ⊕ world.Private → C(ℝ≥0, ℝ)) → ℝ≥0 →
    ((a : A) → FiniteActionHistory (Fin (N a))) → world.Memory
  read : world.Memory → (a : A) → Fin (N a) → ℝ
  advance_joint : Measurable (fun p :
      ((world.Memory × (J ⊕ world.Private → C(ℝ≥0, ℝ))) ×
        FiniteClocks.Histories A N) × ℝ≥0 ↦
      advance p.1.1.1 p.1.1.2 p.2 (fun a ↦ (p.1.2 a).val))
  zero : ∀ m w, (∀ j, w j 0 = 0) →
    advance m w 0 (fun a ↦ emptyHistory (Fin (N a))) = m
  source_prefix : ∀ m w t h,
    advance m (fun j ↦ SourceReplay.stopped t (w j)) t h = advance m w t h
  emit_read : ∀ t h m w, world.emit t h m w = read (advance m w t h)
  compose : ∀ m w (c t : ℝ≥0) past future,
    (∀ a, CutValid c (past a) (future a)) →
    advance m w (c + t) (fun a ↦ joinHistory c (past a) (future a)) =
      advance (advance m w c past) (fun j ↦ SourceReplay.shifted c (w j)) t future

/-- The formula-built act-responsive world inhabits the homogeneous
subclass. Every class law, including composition and measurability, is
proved here; none is supplied by the admitted group caller. -/
def homogeneousIntegratedActWorld
    (I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J)
    (G : EquationGround Ω J) (privateSource : ℝ≥0 → Ω → ℝ)
    (joint : BrownianFiltration G.μ G.filtration
      (Sum.elim G.brownian (fun _ : Unit ↦ privateSource))) (memory : ℝ × ℝ) :
    HomogeneousGroupWorld I G where
  world := integratedActWorld I G privateSource joint memory
  advance := fun m w t h ↦ groupActMemory m t (w (.inr ()) t) h
  read := fun m a i ↦ if i ∈ (I a).sensed then 2 + Real.sin m.1 else 0
  advance_joint := by
    change Measurable (fun p :
      (((ℝ × ℝ) × (J ⊕ Unit → C(ℝ≥0, ℝ))) × FiniteClocks.Histories A N) × ℝ≥0 ↦
      groupActMemory p.1.1.1 p.2 (p.1.1.2 (.inr ()) p.2) (fun a ↦ (p.1.2 a).val))
    exact (groupActMemory_measurable (A := A) (N := N)).comp ((measurable_fst.fst.fst.prodMk
      ((measurable_coe_nnreal_real.comp measurable_snd).prodMk
        (continuous_eval.measurable.comp
          (((measurable_pi_apply (Sum.inr ())).comp measurable_fst.fst.snd).prodMk
            measurable_snd)))).prodMk
      (Measurable.of_eval (fun a ↦ measurable_subtype_coe.comp
        ((measurable_pi_apply a).comp measurable_fst.snd))))
  zero := by
    intro m w hw
    change ℝ × ℝ at m
    change J ⊕ Unit → C(ℝ≥0, ℝ) at w
    change groupActMemory m (0 : ℝ) (w (.inr ()) 0)
      (fun a ↦ emptyHistory (Fin (N a))) = m
    have hz : w (.inr ()) 0 = 0 := hw (.inr ())
    rw [hz, groupActMemory_eq]
    simp [groupBatchMemory, historyTimes_empty]
  source_prefix := by
    intro m w t h
    change ℝ × ℝ at m
    change J ⊕ Unit → C(ℝ≥0, ℝ) at w
    change groupActMemory m t (w (.inr ()) (min t t)) h = groupActMemory m t (w (.inr ()) t) h
    rw [min_self]
  emit_read := by intro t h m w; rfl
  compose := by
    intro m w c t past future _hcut
    simp only [SourceReplay.shifted, ContinuousMap.coe_mk, NNReal.coe_add]
    have h := groupActMemory_join m (c : ℝ) (t : ℝ) (w (.inr ()) c)
      (w (.inr ()) (c + t) - w (.inr ()) c) past future
    rw [add_sub_cancel] at h
    exact h

namespace IntegratedActSegment

variable
    (I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J)
    (admission : ∀ a, InstanceAdmission (I a))
    (constant : ∀ a, ConstantInstanceNoise (I a))
    (G : EquationGround Ω J) (complete : CompletedEquationGround G)
    (privateSource : ℝ≥0 → Ω → ℝ)
    (joint : BrownianFiltration G.μ G.filtration
      (Sum.elim G.brownian (fun _ : Unit ↦ privateSource))) (memory : ℝ × ℝ)
    (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a))

/-- The existing admitted-group constructor with the concrete homogeneous
world. All member arrays, noise rows and native reads are unchanged. -/
def group : AdmittedGroup Ω A N n T Λ J :=
  ⟨I, admission, constant, G, complete,
    integratedActWorld I G privateSource joint memory, start⟩

local notation "E" => group I admission constant G complete privateSource joint memory start

/-- Read current memory from the original run's closed native prefixes.
Only two real coordinates are retained; the prefixes are used to compute
them. This definition makes no sufficiency assertion. -/
def currentMemory (τ : Ω → ℝ≥0) (ω : Ω) : ℝ × ℝ :=
  groupActMemory memory (τ ω) ((E).world.sources ω (.inr ()) (τ ω))
    (fun a ↦ ((((E).data.globalData ω).toFinite (τ ω)).history (a,false)).val)

/-- Current act-responsive memory is observable in the entire stopped
past. Both source evaluation and the endogenous closed records are derived
from that same past, not given as independent measurable inputs. -/
theorem currentMemory_measurable {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace]
      (currentMemory I admission constant G complete privateSource joint memory start τ) := by
  have ht : Measurable[hτ.measurableSpace] τ := by
    simpa only [WithTop.untopD_coe] using hτ.measurable.untopD 0
  have hw := joint.stoppedSources_measurable complete hτ
  have hz : Measurable[hτ.measurableSpace] (fun ω ↦
      (E).world.sources ω (.inr ()) (τ ω)) := by
    have he := continuous_eval.measurable.comp
      (((measurable_pi_apply (Sum.inr ())).comp hw).prodMk ht)
    simpa only [group, integratedActWorld, GroupEquationWorld.sources,
      Function.comp_def, SourceReplay.stopped, ContinuousMap.coe_mk, min_self] using he
  have hh := admittedGroup_stopped_history E hτ
  let : MeasurableSpace Ω := hτ.measurableSpace
  exact groupActMemory_measurable.comp
    ((measurable_const.prodMk ((measurable_coe_nnreal_real.comp ht).prodMk hz)).prodMk
      (Measurable.of_eval (fun a ↦ measurable_subtype_coe.comp
        ((measurable_pi_apply (a,false)).comp hh))))

/-- The exact current-coordinate state of the original interacting group.
It retains neither the original preparation nor a growing history. -/
def currentState (τ : Ω → ℝ≥0) (ω : Ω) :
    CurrentGroupState A N n T Λ (ℝ × ℝ) :=
  ((E).currentMinds τ ω,
    currentMemory I admission constant G complete privateSource joint memory start τ ω)

/-- All proposed current-state coordinates are stopped-past measurable.
Their sufficiency and the original continuation identification remain
separate obligations; neither is assumed here. -/
theorem currentState_measurable {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace]
      (currentState I admission constant G complete privateSource joint memory start τ) :=
  (admitted_currentMinds_measurable E hτ).prodMk
    (currentMemory_measurable I admission constant G complete privateSource joint memory start hτ)

end IntegratedActSegment

/-- The segment's endpoint memory is computed from its entering memory,
own fresh private source and actual generated action records. -/
def integratedActAdvance (H : ℝ≥0)
    (p : ((ℝ × ℝ) × (J ⊕ Unit → C(ℝ≥0, ℝ))) ×
      FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) : ℝ × ℝ :=
  groupActMemory p.1.1 H (p.1.2 (.inr ()) H)
    (fun a ↦ (p.2 (a,false)).val)

omit [Nonempty A] [Fintype J] in
/-- No endpoint-memory measurability premise is left to the caller. -/
theorem integratedActAdvance_measurable (H : ℝ≥0) :
    Measurable (integratedActAdvance (A := A) (N := N) (J := J) H) :=
  groupActMemory_measurable.comp
    ((measurable_fst.fst.prodMk (measurable_const.prodMk
      ((ContinuousMap.measurable_eval H).comp
        ((measurable_pi_apply (Sum.inr ())).comp measurable_fst.snd)))).prodMk
      (Measurable.of_eval (fun a ↦ measurable_subtype_coe.comp
        ((measurable_pi_apply (a,false)).comp measurable_snd))))

namespace IntegratedActSegment

variable
    (I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J)
    (admission : ∀ a, InstanceAdmission (I a))
    (constant : ∀ a, ConstantInstanceNoise (I a))
    (G : EquationGround Ω J) (complete : CompletedEquationGround G)
    (privateSource : ℝ≥0 → Ω → ℝ)
    (joint : BrownianFiltration G.μ G.filtration
      (Sum.elim G.brownian (fun _ : Unit ↦ privateSource))) (memory : ℝ × ℝ)
    (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a))

/-- A fully computed current-state segment: no memory update or kernel is
supplied. This is not yet identified with the original run's continuation. -/
def program (H : ℝ≥0) :=
  (group I admission constant G complete privateSource joint memory start).currentSegment H
    (integratedActAdvance H) (integratedActAdvance_measurable H)

/-- The computed act-responsive segment has a probability transition from
every current state, using the group's own joint fresh-source law. This is
a kernel construction, not a conditional restart theorem. -/
theorem kernel_markov (H : ℝ≥0) :
    IsMarkovKernel
      ((program I admission constant G complete privateSource joint memory start H).kernel
        (group I admission constant G complete privateSource joint memory start).freshLaw) :=
  inferInstance

end IntegratedActSegment
end
end MindFormal
