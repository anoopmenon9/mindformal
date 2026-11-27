import MindFormal.Run.AdmittedGroup
import MindFormal.Tools.ContinuousSourceRestart
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω A : Type*} [MeasurableSpace Ω]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]

/-- Inputs to the existing group solver: original starts, world memory,
and all member/private-world continuous source paths. -/
abbrev AdmittedGroup.ReplayInput (E : AdmittedGroup Ω A N n T Λ J) :=
  ((a : A) → PhysicalState (N a) (n a) (T a) (Λ a)) ×
    E.world.Memory × (J ⊕ E.world.Private → C(ℝ≥0, ℝ))

/-- The same group equations evaluated on given sources. This supplies no
group path or clock record: `toFinite` uses the original group constructor. -/
def AdmittedGroup.replayData (E : AdmittedGroup Ω A N n T Λ J)
    (p : E.ReplayInput) : PhysicalGroupGlobalData A N n T Λ where
  data := E.data.data
  regular := E.data.regular
  rate_nonneg := E.data.rate_nonneg
  start := p.1
  driver := fun a ↦ ⟨fun t i ↦ ∑ j, (E.constant a).matrix i j *
    (p.2.2 (.inl j) t - p.2.2 (.inl j) 0), by fun_prop⟩
  driver_zero := by intro a; ext i; simp
  driver_trace := by
    intro a t i l
    have hz (j : J) : (E.constant a).matrix (.inr (.inr (.inr (i,l)))) j = 0 := by
      rw [← (E.constant a).constant (0,0,0)]
      exact (E.admission a).trace_noise_zero _ i l j
    simp [mindTrace, hz]
  read := E.world.program p.2.1 p.2.2
  measurable := by
    intro h hh a
    have ht : Measurable (fun t : ℝ ↦ (⟨max t 0, le_max_right _ _⟩ : ℝ≥0)) :=
      (measurable_id.max measurable_const).subtype_mk
    exact (E.world.program_joint a).comp
      ((measurable_const (a := ((p.2.1, p.2.2), fun b ↦ ⟨h b, hh b⟩))).prodMk ht)
  nonnegative := by
    intro h hh a t ht
    simpa only [GroupEquationWorld.program, Real.coe_toNNReal _ ht] using
      E.world.positive p.2.1 (fun j ↦ SourceReplay.stopped t.toNNReal (p.2.2 j))
        (fun b ↦ ⟨h b, hh b⟩) a t.toNNReal
  bounded := by
    intro h hh a H hH
    obtain ⟨U, hU, hu⟩ := E.world.bound p.2.1 p.2.2 (fun b ↦ ⟨h b, hh b⟩) a ⟨H, hH⟩
    refine ⟨U, hU, fun t ht ↦ ?_⟩
    simpa only [GroupEquationWorld.program, Real.coe_toNNReal _ ht.1] using
      hu t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)
  pause := fun a ↦ (E.mind a).pause
  pause_pos := fun a ↦ (E.admission a).pause_positive
  reads := fun a ↦ (E.mind a).reads

/-- Primitive replay agrees with the actual group data on a single
probability-one event, simultaneously before every horizon and native record. -/
theorem admittedGroup_replay_data (E : AdmittedGroup Ω A N n T Λ J) [Countable A] :
    ∀ᵐ ω ∂E.ground.μ,
      E.replayData (fun a ↦ (E.start a).state ω, E.world.initial ω, E.world.sources ω) =
        E.data.globalData ω := by
  filter_upwards [physicalGroup_good_ae E.data,
    E.world.sourceLaw.continuousSources_eq] with ω hg hw
  have hz j : E.world.sources ω (.inl j) 0 = 0 :=
    BrownianFiltration.continuousSources_zero
      (B := Sum.elim E.ground.brownian E.world.privateSource) ω (Sum.inl j)
  unfold AdmittedGroup.replayData PhysicalGroupNoiseData.globalData
  simp only [hg, dite_true, ite_true]
  congr 1
  · funext a
    ext t i
    change (∑ j, (E.constant a).matrix i j *
      (E.world.sources ω (.inl j) t - E.world.sources ω (.inl j) 0)) =
        ∑ j, (E.constant a).matrix i j * E.ground.brownian j t ω
    simp only [hz, sub_zero]
    apply Finset.sum_congr rfl
    intro j _
    rw [show E.world.sources ω (.inl j) t = E.ground.brownian j t ω from hw (.inl j) t]

variable [Fintype A] [Nonempty A]

/-- Measurability is proved for the original constructor driven by arbitrary
continuous member/world sources. No native solution map is supplied. -/
theorem admittedGroup_replay_finite_measurable (E : AdmittedGroup Ω A N n T Λ J) (H : ℝ≥0) :
    Measurable (fun p : E.ReplayInput ↦ ((E.replayData p).toFinite H).history) ∧
      ∀ a, Measurable (fun p : E.ReplayInput ↦ ((E.replayData p).toFinite H).path a) := by
  refine physicalGroupGlobal_finite_measurable E.replayData E.data.data E.data.regular
    (fun _ _ ↦ rfl) H ?_ ?_ ?_ (fun a ↦ (E.mind a).reads) (fun _ _ ↦ rfl)
      (fun a ↦ (E.mind a).pause) (fun a ↦ (E.admission a).pause_positive)
      (fun _ _ ↦ rfl)
  · intro a
    exact measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_fst)
  · intro a
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    apply Measurable.of_eval
    intro i
    change Measurable (fun p : E.ReplayInput ↦ ∑ j, (E.constant a).matrix i j *
      (p.2.2 (.inl j) ⟨t, t.property.1⟩ - p.2.2 (.inl j) 0))
    apply Finset.measurable_sum
    intro j _
    have hs : Measurable (fun p : E.ReplayInput ↦ p.2.2 (Sum.inl j)) :=
      (measurable_pi_apply (Sum.inl j)).comp measurable_snd.snd
    exact (((ContinuousMap.measurable_eval (⟨t, t.property.1⟩ : ℝ≥0)).comp hs).sub
      ((ContinuousMap.measurable_eval (0 : ℝ≥0)).comp hs)).const_mul _
  · intro a
    have hm := E.world.program_joint a
    have ht : Measurable (fun p :
        (E.ReplayInput × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) ×
          HorizonTime (H : ℝ) ↦ (⟨p.2.val, p.2.property.1⟩ : ℝ≥0)) :=
      (measurable_subtype_coe.comp measurable_snd).subtype_mk
    exact hm.comp (((measurable_fst.fst.snd.prodMk
      (Measurable.of_eval (fun b ↦
        (measurable_pi_apply (b, false)).comp measurable_fst.snd))).prodMk ht))

/-- The whole continuous group path is a measurable function of the
original starts, world memory and joint continuous sources. -/
theorem admittedGroup_replay_path_measurable (E : AdmittedGroup Ω A N n T Λ J) (a : A) :
    Measurable (fun p : E.ReplayInput ↦ (E.replayData p).path a) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  convert (ContinuousMap.measurable_eval ⟨t, t.property, le_rfl⟩).comp
    ((admittedGroup_replay_finite_measurable E t).2 a) using 1
  funext p
  exact physicalGroupGlobal_path_eq (E.replayData p) t t le_rfl a

end
end MindFormal
