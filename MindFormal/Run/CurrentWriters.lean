import MindFormal.Run.CompletedBalance
import MindFormal.Run.ResidualClockIdentity
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable

/-- Strict and closed records agree away from the countable set of slot
times; this removes only a time-null set, never an act from the mark law. -/
theorem actionPast_eq_censor_ae {C : Type*} (h : FiniteActionHistory C) :
    ∀ᵐ t : ℝ ∂volume, 0 ≤ t →
      actionPast t h = censorHistory (t.toNNReal : WithTop ℝ≥0) h := by
  have he : ∀ᵐ t : ℝ ∂volume, ∀ k : ℕ, t ≠ (h.val k).1 :=
    ae_all_iff.mpr fun k ↦ by
      rw [ae_iff]
      simp
  filter_upwards [he] with t ht ht0
  apply Subtype.ext
  funext k
  have hk : slotTime (h.val k) ≤ (t.toNNReal : WithTop ℝ≥0) ↔ (h.val k).1 < t := by
    rw [slotTime, WithTop.coe_le_coe, Real.toNNReal_le_iff_le_coe, Real.coe_toNNReal _ ht0]
    exact le_iff_lt_or_eq.trans (or_iff_left (Ne.symm (ht k)))
  simp only [actionPast, censorHistory_val, hk]

/-- The closed native prefix is precisely the existing finite censor. -/
theorem native_closed_history {N : ℕ} {g v : ℝ → Fin N → ℝ} {H ρ : ℝ}
    (S : NativeSchedule g v H ρ) (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ H) :
    nativeActionHistory (S.closedPrefix t ht) =
      censorHistory (t.toNNReal : WithTop ℝ≥0) (nativeActionHistory S) := by
  apply Subtype.ext
  funext k
  rw [censorHistory_val]
  change (match censorNativeEvent t (S.search k).event with
    | none => emptyActionSlot (Fin N) | some p => (p.1, Sum.inl p.2)) = _
  cases he : (S.search k).event with
  | none => simp [nativeActionHistory, he, censorNativeEvent]
  | some p =>
    simp only [censorNativeEvent, nativeActionHistory, he, slotTime, WithTop.coe_le_coe,
      Real.toNNReal_le_iff_le_coe, Real.coe_toNNReal _ ht0]
    split_ifs <;> rfl

/-- Closed censoring preserves the currently live pulse, including a
selection made exactly at the cut. -/
theorem historyPulse_censor {C : Type*} (h : FiniteActionHistory C) (ρ t : ℝ) :
    historyPulse ρ (censorHistory (t.toNNReal : WithTop ℝ≥0) h) t = historyPulse ρ h t := by
  funext i
  unfold historyPulse
  congr 1
  apply propext
  constructor
  · rintro ⟨k, hi, hlo, hhi⟩
    rw [censorHistory_val] at hi hlo hhi
    split_ifs at hi hlo hhi with hk
    · exact ⟨k, hi, hlo, hhi⟩
    · simp [emptyActionSlot] at hi
  · rintro ⟨k, hi, hlo, hhi⟩
    have hk : slotTime (h.val k) ≤ (t.toNNReal : WithTop ℝ≥0) :=
      WithTop.coe_le_coe.mpr (Real.toNNReal_le_toNNReal hlo)
    exact ⟨k, by simpa only [censorHistory_val, hk, ite_true] using hi,
      by simpa only [censorHistory_val, hk, ite_true] using hlo,
      by simpa only [censorHistory_val, hk, ite_true] using hhi⟩

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}

namespace HomogeneousGroupWorld
variable (W : HomogeneousGroupWorld I G) (admission : ∀ a, InstanceAdmission (I a))
  (constant : ∀ a, ConstantInstanceNoise (I a)) (complete : CompletedEquationGround G)
  (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a))
local notation "P" => W.program admission constant complete start
local notation "state" => W.stateAt admission constant complete start

omit [Fintype A] [Nonempty A] in
/-- Measurability of the current input read follows from the primitive
world at zero time and zero source, through the homogeneous memory law. -/
theorem read_measurable (a : A) : Measurable (fun m ↦ W.read m a) := by
  let h : FiniteClocks.Histories A N :=
    fun b ↦ ⟨emptyHistory (Fin (N b)), by
      simp [ChronologicalHistory, emptyHistory, emptyActionSlot]⟩
  have hf : Measurable (fun m : W.world.Memory ↦
      (((m, (0 : J ⊕ W.world.Private → C(ℝ≥0, ℝ))), h), (0 : ℝ≥0))) :=
    ((measurable_id.prodMk measurable_const).prodMk measurable_const).prodMk measurable_const
  have hm := (W.world.program_joint a).comp hf
  convert hm using 1
  funext m
  change W.read m a = W.world.program m 0 (0 : ℝ≥0)
    (fun b ↦ actionPast (0 : ℝ) (h b).val) a
  rw [W.program_read]
  have he : (fun b ↦ actionPast (0 : ℝ) (h b).val) = fun b ↦ emptyHistory (Fin (N b)) := by
    funext b
    apply Subtype.ext
    funext k
    simp [h, emptyHistory, actionPast, emptyActionSlot]
  rw [he, W.zero m 0 (fun _ ↦ rfl)]

/-- The live IV bit is decoded from its retained remaining duration. -/
def currentPulse (z : CurrentGroupState A N n T Λ W.world.Memory) (a : A) (i : Fin (N a)) : ℝ :=
  if 0 < (z.1 a).2.1 i then 1 else 0

omit [Fintype A] [Nonempty A] in
theorem currentPulse_measurable (a : A) : Measurable (fun z ↦ W.currentPulse z a) := by
  apply Measurable.of_eval
  intro i
  exact Measurable.ite (measurableSet_lt measurable_const
    ((measurable_pi_apply i).comp (((measurable_pi_apply a).comp measurable_fst).snd.fst)))
      measurable_const measurable_const

/-- The residual pulse used by the physical solver is exactly the bit
decoded from the full current state, at every time including events. -/
theorem currentPulse_stateAt (H : ℝ≥0)
    (p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ))) (t : HorizonTime (H : ℝ)) (a : A) :
    W.currentPulse (state H p t) a = ((P H).residual p).pulse ((P H).residual p).history a t := by
  let D := (P H).residual p
  let S := D.flow.schedule D.history (a,true)
  have hh : (D.history (a,true)).val = nativeActionHistory S := (residual_group_solution D).2 _
  have hp := native_closed_history S t t.property.1 t.property.2
  funext i
  have hi := RetainedClock.remainingPulse_identity (S.closedPrefix t t.property.2)
    (p.1.1 a).2.1 0 le_rfl i
  rw [hp] at hi
  simp only [add_zero, residualPulse, historyPulse_censor _ _ _] at hi
  change (if 0 < RetainedClock.remainingPulse t ((D.equations.member a).pause true)
    (D.pulseRemaining a)
    (censorHistory (t.val.toNNReal : WithTop ℝ≥0) (D.history (a,true)).val) i
      then 1 else 0) = D.pulse D.history a t i
  rw [ResidualGroupData.pulse, hh]
  simpa only [residualPulse, ← NNReal.coe_pos, ResidualGroupData.flow,
    D, CurrentSegmentProgram.residual] using hi.symm

/-- Away from the native act times, the physical input is the read of
current memory. Closed memory at an event is preserved; only a time-null
set is removed in passing to integrals. -/
theorem input_stateAt_ae (H : ℝ≥0)
    (p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ))) :
    ∀ᵐ t : ℝ ∂volume, ∀ ht : t ∈ Icc 0 (H : ℝ), ∀ a,
      ((P H).residual p).input ((P H).residual p).history a t =
        W.read (state H p ⟨t,ht⟩).2 a := by
  have hh := ae_all_iff.mpr fun a : A ↦
    actionPast_eq_censor_ae ((((P H).residual p).history (a,false)).val)
  filter_upwards [hh] with t ht htH a
  rw [ResidualGroupData.input, physical_group_input, max_eq_left htH.1]
  change W.world.program p.1.2 p.2 t _ a = _
  have he := congrFun (W.program_read p.1.2 p.2 ⟨t, htH.1⟩
    (fun b ↦ actionPast t (((P H).residual p).history (b,false)).val)) a
  refine he.trans ?_
  change W.read (W.advance p.1.2 p.2 ⟨t,htH.1⟩ _) a =
    W.read (W.advance p.1.2 p.2 ⟨t,htH.1⟩ _) a
  congr 2
  funext b
  exact ht b htH.1

/-- All four original writers evaluated on complete current coordinates:
input from current memory, live IV bits from retained durations, and all
physical relation, activity, value and trace arrays. -/
def currentDrift (z : CurrentGroupState A N n T Λ W.world.Memory) (a : A) :=
  assembledDrift (I a).drift (W.read z.2 a) (W.currentPulse z a) (z.1 a).1.val

/-- The current-coordinate writer equals the solver's original forcing
for almost every time, with all exact-time native records retained. -/
theorem currentDrift_stateAt_ae (H : ℝ≥0)
    (p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ))) :
    ∀ᵐ t : ℝ ∂volume, ∀ ht : t ∈ Icc 0 (H : ℝ), ∀ a,
      W.currentDrift (state H p ⟨t,ht⟩) a = ((P H).residual p).forcing a t := by
  filter_upwards [W.input_stateAt_ae admission constant complete start H p] with t he ht a
  unfold currentDrift ResidualGroupData.forcing
  rw [W.currentPulse_stateAt admission constant complete start H p ⟨t,ht⟩ a, he ht a]
  have hx := Set.IccExtend_val H.coe_nonneg
    (((P H).residual p).memberResponse ((P H).residual p).history a) ⟨t,ht⟩
  rw [ContinuousMap.coe_IccExtend, hx]
  rfl

/-- The actual forcing integral is the time integral of its current-state
writer through the native completion, rather than through a fixed horizon. -/
theorem completedForcing_integral_eq (H : ℝ≥0) (participants : CompletionMenu (P H).State A (H : ℝ))
    (p : (P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ))) (a : A)
    (j : CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a)) :
    (∫ t in (0 : ℝ)..(W.completionCut admission constant complete start H participants p : ℝ),
      ((P H).residual p).forcing a t j) =
    ∫ t in Ico 0 ((P H).stepDuration participants p : ℝ),
      W.currentDrift (state H p (Set.projIcc 0 (H : ℝ) H.coe_nonneg t)) a j ∂volume := by
  rw [intervalIntegral.integral_of_le (W.completionCut admission constant complete start
    H participants p).property.1, ← integral_Ico_eq_integral_Ioc]
  apply integral_congr_ae
  have hae := W.currentDrift_stateAt_ae admission constant complete start H p
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ico] with t he ht
  have hH : t ≤ (H : ℝ) := ht.2.le.trans
    (W.completionCut admission constant complete start H participants p).property.2
  have hp : Set.projIcc 0 (H : ℝ) H.coe_nonneg t = ⟨t, ht.1, hH⟩ :=
    Set.projIcc_of_mem H.coe_nonneg ⟨ht.1,hH⟩
  rw [hp]
  exact (congrFun (he ⟨ht.1,hH⟩ a) j).symm

end HomogeneousGroupWorld
end
end MindFormal
