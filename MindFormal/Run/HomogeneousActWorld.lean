import MindFormal.Run.GroupMemoryWorld
import MindFormal.Run.ResidualClockIdentity
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.propDecidable

/-- 19.13, 18.11: a time-homogeneous memory rule on finite received act
batches. Times in the second batch are relative to the cut. Composition is
a primitive world-class law, not a claim about the coupled minds or their
conditional distribution. The concrete rule below proves this law from its
formula. The real noise argument is the world's own additive increment. -/
structure HomogeneousActRule (M : Type*) where
  advance : M → ℝ → ℝ → List ℝ → M
  zero : ∀ m, advance m 0 0 [] = m
  compose : ∀ m c t z w past future,
    advance m (c + t) (z + w) (past ++ future.map (c + ·)) =
      advance (advance m c z past) t w future

/-- The memory consists of a signal and its current slope. Every received
act increments the slope; its contribution to the signal starts at zero.
Consequently an act at the cut has no instantaneous input effect. All acts
are retained by their accumulated effect, not by a stored growing record. -/
def actMemoryAdvance (m : ℝ × ℝ) (t z : ℝ) (acts : List ℝ) : ℝ × ℝ :=
  (m.1 + m.2 * t + z + t * acts.length - acts.sum, m.2 + acts.length)

/-- The affine trace's composition law, for arbitrary finite batches and
arbitrary private increments; there is no restart or native-path premise. -/
theorem actMemoryAdvance_compose (m : ℝ × ℝ) (c t z w : ℝ)
    (past future : List ℝ) :
    actMemoryAdvance m (c + t) (z + w) (past ++ future.map (c + ·)) =
      actMemoryAdvance (actMemoryAdvance m c z past) t w future := by
  have hs : (future.map (c + ·)).sum = future.length * c + future.sum := by
    induction future with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons,
        Nat.cast_add, Nat.cast_one, ih]; ring
  apply Prod.ext <;>
    simp only [actMemoryAdvance, List.length_append, List.length_map,
      Nat.cast_add, List.sum_append, hs] <;> ring

/-- An inhabited homogeneous rule, with its composition proved above. -/
def integratedActRule : HomogeneousActRule (ℝ × ℝ) where
  advance := actMemoryAdvance
  zero := by intro m; ext <;> simp [actMemoryAdvance]
  compose := actMemoryAdvance_compose

/-- Decodes the occupied chronological prefix into its act times. The
native histories used by the world are chronological, so the first empty
slot is precisely the end of the received batch. -/
def historyTimes {C : Type*} (h : FiniteActionHistory C) : List ℝ :=
  (List.range (nextIndex h)).map (fun k ↦ (h.val k).1)

/-- Strict-past restriction is jointly measurable in the read and history. -/
theorem actionPast_measurable {N : ℕ} :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin N) ↦ actionPast p.1 p.2) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro k
  have hk : Measurable (fun p : ℝ × FiniteActionHistory (Fin N) ↦ p.2.val k) :=
    (measurable_pi_apply k).comp (measurable_subtype_coe.comp measurable_snd)
  exact hk.ite (measurableSet_lt hk.fst measurable_fst) measurable_const

/-- The finite sum of received act times is measurable, including the
data-dependent length of the chronological record. -/
theorem historyTimes_sum_measurable {N : ℕ} :
    Measurable (fun h : FiniteActionHistory (Fin N) ↦ (historyTimes h).sum) := by
  have hp : Measurable (fun p : ℕ × FiniteActionHistory (Fin N) ↦
      ∑ k ∈ Finset.range p.1, (p.2.val k).1) := by
    apply measurable_from_prod_countable_right
    intro n
    exact Finset.measurable_sum (Finset.range n) (fun k _ ↦
      (show Measurable (fun h : FiniteActionHistory (Fin N) ↦ (h.val k).1) from
        ((measurable_pi_apply k).comp measurable_subtype_coe).fst))
  convert hp.comp (nextIndex_measurable.prodMk measurable_id) using 1
  funext h
  change ((List.range (nextIndex h)).map (fun k ↦ (h.val k).1)).sum = _
  have he (n : ℕ) : ((List.range n).map (fun k ↦ (h.val k).1)).sum =
      ∑ k ∈ Finset.range n, (h.val k).1 := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]
  exact he _

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]

/-- The same homogeneous rule for one batch per member, with arbitrary
different menus. A batch records received times; labels need not be erased
by other homogeneous rules. This member responds to every received act. -/
def groupBatchMemory (m : ℝ × ℝ) (t z : ℝ) (acts : A → List ℝ) : ℝ × ℝ :=
  (m.1 + m.2 * t + z + ∑ a, (t * (acts a).length - (acts a).sum),
    m.2 + ∑ a, ((acts a).length : ℝ))

/-- Composition of the actual group's memory formula, with the second
batch's times rebased. This holds for all input batches and increments. -/
theorem groupBatchMemory_compose (m : ℝ × ℝ) (c t z w : ℝ)
    (past future : A → List ℝ) :
    groupBatchMemory m (c + t) (z + w)
      (fun a ↦ past a ++ (future a).map (c + ·)) =
      groupBatchMemory (groupBatchMemory m c z past) t w future := by
  have hs a : ((future a).map (c + ·)).sum = (future a).length * c + (future a).sum := by
    induction future a with
    | nil => simp
    | cons b l ih => simp only [List.map_cons, List.sum_cons, List.length_cons,
        Nat.cast_add, Nat.cast_one, ih]; ring
  apply Prod.ext <;>
    simp only [groupBatchMemory, List.length_append, List.length_map,
      Nat.cast_add, List.sum_append, hs, mul_add, add_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_mul] <;> ring_nf

/-- All received acts contribute to the same two-coordinate memory. The
input read below is bounded; neither the counts nor private noise are
silently bounded or replaced by deterministic signals. -/
def groupActMemory (m : ℝ × ℝ) (t z : ℝ)
    (h : (a : A) → FiniteActionHistory (Fin (N a))) : ℝ × ℝ :=
  (m.1 + m.2 * t + z + ∑ a, (t * (nextIndex (h a) : ℝ) - (historyTimes (h a)).sum),
    m.2 + ∑ a, (nextIndex (h a) : ℝ))

/-- The world interface's memory update is precisely the homogeneous
batch rule on the received records, not a separate transition primitive. -/
theorem groupActMemory_eq (m : ℝ × ℝ) (t z : ℝ)
    (h : (a : A) → FiniteActionHistory (Fin (N a))) :
    groupActMemory m t z h = groupBatchMemory m t z (fun a ↦ historyTimes (h a)) := by
  simp [groupActMemory, groupBatchMemory, historyTimes]

/-- Empty records contribute no memory change. -/
theorem historyTimes_empty {C : Type*} : historyTimes (emptyHistory C) = [] := by
  have hn : nextIndex (emptyHistory C) = 0 := (Nat.find_eq_zero _).mpr rfl
  simp [historyTimes, hn]

/-- A single act contributes its actual time, with no replacement input
or supplied physical path. -/
theorem historyTimes_single {N : ℕ} (s : ℝ) (i : Fin N) :
    historyTimes (recordAction (emptyHistory (Fin N)) 0 s i) = [s] := by
  let : DecidableEq (Fin N) := fun a b ↦ Classical.propDecidable (a = b)
  have hn : nextIndex (recordAction (emptyHistory (Fin N)) 0 s i) = 1 := by
    apply (Nat.find_eq_iff _).mpr
    constructor
    · simp [recordAction, emptyHistory, emptyActionSlot]
    · intro k hk
      have : k = 0 := by omega
      subst k
      simp [recordAction]
  unfold historyTimes
  rw [hn]
  simp [recordAction]

/-- An actual received act changes the memory by its elapsed age and one
unit of slope. This verifies action responsiveness for the constructed rule. -/
theorem groupActMemory_single (a : A) (i : Fin (N a)) (t s : ℝ) :
    groupActMemory (0, 0) t 0
      (Function.update (fun b ↦ emptyHistory (Fin (N b))) a
        (recordAction (emptyHistory (Fin (N a))) 0 s i)) = (t - s, 1) := by
  rw [groupActMemory_eq]
  have hh : (fun b ↦ historyTimes
      ((Function.update (fun b ↦ emptyHistory (Fin (N b))) a
        (recordAction (emptyHistory (Fin (N a))) 0 s i)) b)) =
      (fun b ↦ if b = a then [s] else []) := by
    funext b
    by_cases hb : b = a
    · subst b; simp [historyTimes_single]
    · simp [historyTimes_empty, hb]
  rw [hh]
  have hl (b : A) : ((if b = a then [s] else []) : List ℝ).length =
      if b = a then 1 else 0 := by split_ifs <;> rfl
  have hs (b : A) : ((if b = a then [s] else []) : List ℝ).sum =
      if b = a then s else 0 := by split_ifs <;> simp
  simp [groupBatchMemory, hl, hs, Nat.cast_ite, mul_ite]

/-- 19.13/18.11's declared world, in the existing `GroupEquationWorld`
interface: a homogeneous integrated act trace plus private Brownian memory.
Every member's actual acts can affect every sensed port. The private source
has the joint Brownian certificate on the minds' own ground. This constructs
the world, not a stationary witness or a conditional native restart. -/
def integratedActWorld
    (I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J)
    (G : EquationGround Ω J) (privateSource : ℝ≥0 → Ω → ℝ)
    (joint : BrownianFiltration G.μ G.filtration
      (Sum.elim G.brownian (fun _ : Unit ↦ privateSource)))
    (memory : ℝ × ℝ) : GroupEquationWorld I G where
  Memory := ℝ × ℝ
  memorySpace := inferInstance
  Private := Unit
  privateFinite := inferInstance
  privateSource := fun _ ↦ privateSource
  sourceLaw := joint
  initial := fun _ ↦ memory
  initial_measurable := measurable_const
  emit := fun t h m w a i ↦ if i ∈ (I a).sensed then
    2 + Real.sin (groupActMemory m t (w (.inr ()) t) h).1 else 0
  emit_joint := by
    intro a
    let P := ((ℝ × ℝ) × (J ⊕ Unit → C(ℝ≥0, ℝ))) × FiniteClocks.Histories A N
    have ht : Measurable (fun p : P × ℝ≥0 ↦ (p.2 : ℝ)) :=
      measurable_coe_nnreal_real.comp measurable_snd
    have hh b : Measurable (fun p : P × ℝ≥0 ↦ actionPast p.2 (p.1.2 b).val) :=
      actionPast_measurable.comp (ht.prodMk
        (measurable_subtype_coe.comp ((measurable_pi_apply b).comp measurable_fst.snd)))
    have hv : Measurable (fun p : P × ℝ≥0 ↦ p.1.1.2 (.inr ()) p.2) :=
      continuous_eval.measurable.comp
        (((measurable_pi_apply (Sum.inr ())).comp measurable_fst.fst.snd).prodMk
          measurable_snd)
    have hc b : Measurable (fun p : P × ℝ≥0 ↦
        (nextIndex (actionPast p.2 (p.1.2 b).val) : ℝ)) :=
      (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp
        (nextIndex_measurable.comp (hh b))
    have hs b := historyTimes_sum_measurable.comp (hh b)
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ (I a).sensed
    · simp only [hi, ite_true, groupActMemory]
      exact (((measurable_fst.fst.fst.fst.add
        (measurable_fst.fst.fst.snd.mul ht)).add hv).add
          (Finset.measurable_sum _ (fun b _ ↦ (ht.mul (hc b)).sub (hs b)))).sin.const_add 2
    · simp only [hi, ite_false]; exact measurable_const
  bound := by
    intro m w h a H
    refine ⟨3, by norm_num, fun t _ ↦ ?_⟩
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)).mpr
    intro i
    split_ifs
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [Real.neg_one_le_sin
        (groupActMemory m t ((fun j ↦ SourceReplay.stopped t (w j)) (.inr ()) t)
          (fun b ↦ actionPast t (h b).val)).1,
        Real.sin_le_one
        (groupActMemory m t ((fun j ↦ SourceReplay.stopped t (w j)) (.inr ()) t)
          (fun b ↦ actionPast t (h b).val)).1]
    · norm_num
  positive := by
    intro m w h a t i
    change (0 : ℝ) ≤ if i ∈ (I a).sensed then _ else 0
    split_ifs
    · linarith [Real.neg_one_le_sin
        (groupActMemory m t (w (.inr ()) t) (fun b ↦ actionPast t (h b).val)).1]
    · rfl
  supported := by intro m w h a t i hi; simp only [hi, ite_false]

/-- The concrete input is a read of current memory, with no remaining
dependence on the calendar or the private source after the update. -/
theorem integratedActWorld_read
    (I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J)
    (G : EquationGround Ω J) (privateSource : ℝ≥0 → Ω → ℝ)
    (joint : BrownianFiltration G.μ G.filtration
      (Sum.elim G.brownian (fun _ : Unit ↦ privateSource))) (memory : ℝ × ℝ)
    (t : ℝ≥0) h m w a i :
    (integratedActWorld I G privateSource joint memory).emit t h m w a i =
      if i ∈ (I a).sensed then 2 + Real.sin (groupActMemory m t (w (.inr ()) t) h).1
      else 0 := rfl

/-- The world program really distinguishes an act from no act on a sensed
port. This is a test of the primitive response function on a fixed source
argument, not a claim that the admitted ground has zero noise. Sender and
receiver may be distinct and have different menu sizes. -/
theorem integratedActWorld_act_responsive
    (I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J)
    (G : EquationGround Ω J) (privateSource : ℝ≥0 → Ω → ℝ)
    (joint : BrownianFiltration G.μ G.filtration
      (Sum.elim G.brownian (fun _ : Unit ↦ privateSource))) (memory : ℝ × ℝ)
    (a b : A) (i : Fin (N a)) (j : Fin (N b)) (hj : j ∈ (I b).sensed) :
    (integratedActWorld I G privateSource joint memory).emit 1
      (Function.update (fun d ↦ emptyHistory (Fin (N d))) a
        (recordAction (emptyHistory (Fin (N a))) 0 0 i)) (0, 0) 0 b j ≠
    (integratedActWorld I G privateSource joint memory).emit 1
      (fun d ↦ emptyHistory (Fin (N d))) (0, 0) 0 b j := by
  change (if j ∈ (I b).sensed then 2 + Real.sin (groupActMemory (0, 0) 1 0
      (Function.update (fun d ↦ emptyHistory (Fin (N d))) a
        (recordAction (emptyHistory (Fin (N a))) 0 0 i))).1 else 0) ≠
    (if j ∈ (I b).sensed then 2 + Real.sin
      (groupActMemory (0, 0) 1 0 (fun d ↦ emptyHistory (Fin (N d)))).1 else 0)
  simp only [hj, ite_true, groupActMemory_single]
  have he : groupActMemory (0, 0) 1 0 (fun d ↦ emptyHistory (Fin (N d))) = (0, 0) := by
    rw [groupActMemory_eq]
    simp [groupBatchMemory, historyTimes_empty]
  rw [he]
  have hp : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num)
    (by linarith [Real.pi_gt_three])
  simpa using ne_of_gt hp

/-- This action-responsive world is admitted by the existing group
constructor on the members' own noise and ordinary floor. Its native group
solution exists uniquely; no group trajectory or restart is supplied. -/
theorem integratedActWorld_group_exists_unique [Nonempty A]
    (I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J)
    (admission : ∀ a, InstanceAdmission (I a))
    (constant : ∀ a, ConstantInstanceNoise (I a))
    (G : EquationGround Ω J) (complete : CompletedEquationGround G)
    (privateSource : ℝ≥0 → Ω → ℝ)
    (joint : BrownianFiltration G.μ G.filtration
      (Sum.elim G.brownian (fun _ : Unit ↦ privateSource))) (memory : ℝ × ℝ)
    (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a)) :
    let E : AdmittedGroup Ω A N n T Λ J :=
      ⟨I, admission, constant, G, complete,
        integratedActWorld I G privateSource joint memory, start⟩
    (∀ ω (H : ℝ≥0), ∃! p :
      ((a : A) → C(HorizonTime (H : ℝ), PhysicalState (N a) (n a) (T a) (Λ a))) ×
        FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1),
      PhysicalGroupSolution ((E.data.globalData ω).toFinite H) p.1 p.2) ∧
    ∀ᵐ ω ∂G.μ, ∀ a t,
      (E.data.globalData ω).path a t =
        ((E.member a).data.toPhysicalBrownianData.globalData ω).path t :=
  admittedGroup_exists_unique I admission constant G complete
    (integratedActWorld I G privateSource joint memory) start

end
end MindFormal
