import MindFormal.Run.PhysicalCoupledUniqueness
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory

/-- 02.12: with finite labels, the same positive pause, H<=K, and guards
and scores agreeing only on [0, H], the smaller native schedule is exactly
the larger one censored at H. Neither future observations nor releases after
deferral need agree. This pathwise comparison is used for constant-additive
coupled runs and retains events exactly at the horizon. -/
theorem native_schedule_local_censor {N : ℕ} {g f v w : ℝ → Fin N → ℝ}
    {H K pause : ℝ} (s : NativeSchedule g v H pause)
    (s' : NativeSchedule f w K pause) (hHK : H ≤ K)
    (hg : ∀ t ∈ Icc 0 H, g t = f t) (hv : ∀ t ∈ Icc 0 H, v t = w t) :
    ∀ j, (s.search j).event = censorNativeEvent H (s'.search j).event := by
  intro j
  cases he : (s.search j).event with
  | some p =>
    have ht := ((s.search j).attained p.1 p.2 he).2.1
    have he' := native_schedule_local_transfer s s' hHK hg hv j p.1 p.2 he ht
    simp only [he', censorNativeEvent, ite_eq_left ht]
  | none =>
    cases he' : (s'.search j).event with
    | none => rfl
    | some p =>
      have ht : ¬p.1 ≤ H := fun ht ↦ by
        have heq := native_schedule_local_transfer s' s le_rfl
          (fun t ht ↦ (hg t ht).symm) (fun t ht ↦ (hv t ht).symm)
          j p.1 p.2 he' ht
        rw [he] at heq
        contradiction
      simp only [censorNativeEvent, ite_eq_right ht]

variable {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.12: restriction retains the same world on a smaller horizon,
deriving each valid history's input bound from its ambient bound. -/
def PhysicalWorld.prefix (W : PhysicalWorld H N) (a : HorizonTime H) :
    PhysicalWorld (a : ℝ) N where
  read := W.read
  measurable := W.measurable
  nonnegative := fun h hh t ht ↦ W.nonnegative h hh t ⟨ht.1, ht.2.trans a.property.2⟩
  bounded := by
    intro h hh
    obtain ⟨U, hU, hb⟩ := W.bounded h hh
    exact ⟨U, hU, fun t ht ↦ hb t ⟨ht.1, ht.2.trans a.property.2⟩⟩

/-- 02.12: the same physical data on a smaller horizon, with the same
driver restricted and all primitive, world, start and clock data unchanged. -/
def PhysicalCouplingData.prefix (D : PhysicalCouplingData H N n T Λ) (a : HorizonTime H) :
    PhysicalCouplingData (a : ℝ) N n T Λ where
  horizon_nonneg := a.property.1
  data := D.data
  regular := D.regular
  rate_nonneg := D.rate_nonneg
  start := D.start
  driver := prefixPath a D.driver
  driver_zero := D.driver_zero
  driver_trace := fun t ↦ D.driver_trace (prefixTime a t)
  world := D.world.prefix a
  pause := D.pause
  pause_pos := D.pause_pos
  guard := D.guard
  score := D.score

/-- 02.12: a candidate path's native records censor correctly when the
path and all full physical data are restricted to a smaller closed horizon.
No equation, coupled agreement or common native history is assumed. The
result includes fixed-priority labels and endpoint hits for constant-additive
physical data, though this record identity itself uses only path observations. -/
theorem physical_observe_prefix (D : PhysicalCouplingData H N n T Λ)
    (a : HorizonTime H) (x : C(HorizonTime H, PhysicalState N n T Λ)) (c : Bool) :
    ∀ j, (((D.prefix a).observe (prefixPath a x) c).search j).event =
      censorNativeEvent a ((D.observe x c).search j).event := by
  apply native_schedule_local_censor _ _ a.property.2
  · intro t ht
    exact congrArg (D.guard c) (prefixPath_extend D.horizon_nonneg a x t ht)
  · intro t ht
    exact congrArg (D.score c) (prefixPath_extend D.horizon_nonneg a x t ht)

/-- 02.12: the two native histories observed on the restricted candidate. -/
def PhysicalCouplingData.prefixHistories (D : PhysicalCouplingData H N n T Λ)
    (a : HorizonTime H) (x : C(HorizonTime H, PhysicalState N n T Λ)) : ClockHistories N :=
  fun c ↦ ⟨nativeActionHistory ((D.prefix a).observe (prefixPath a x) c),
    nativeActionHistory_chronological _⟩

/-- 02.12: restricting a candidate's native histories preserves their
strict past at the smaller horizon. Full constant-additive data, a continuous
physical candidate, and its own native-history identities suffice. Equality
of the records is derived from local censoring, not postulated. -/
theorem physical_prefix_history_past (D : PhysicalCouplingData H N n T Λ)
    (a : HorizonTime H) (x : C(HorizonTime H, PhysicalState N n T Λ))
    (h : ClockHistories N) (hr : ∀ c, (h c).val = nativeActionHistory (D.observe x c)) :
    ∀ c, actionPast a (h c).val = actionPast a (D.prefixHistories a x c).val := by
  intro c
  rw [hr c]
  apply native_history_past_congr
  · intro j t i he ht
    rw [physical_observe_prefix D a x c j]
    exact (censorNativeEvent_some _ _ _).mpr ⟨he, ht.le⟩
  · intro j t i he _
    rw [physical_observe_prefix D a x c j] at he
    exact ((censorNativeEvent_some _ _ _).mp he).1

/-- 02.12: every arbitrary finite coupled solution restricts to a coupled
solution with the same physical data on each smaller horizon. Its shorter
native histories are constructed by observation; their strict past gives the
same world and pulse before the endpoint, so the original reflected equation
transfers. Full PhysicalCouplingData, the candidate's equation/native rules
and a in [0, H] are the only premises; no horizon agreement is assumed. -/
theorem physical_coupled_prefix_solution (D : PhysicalCouplingData H N n T Λ)
    (a : HorizonTime H) (x : C(HorizonTime H, PhysicalState N n T Λ))
    (h : ClockHistories N) (hx : PhysicalCoupledSolution D x h) :
    PhysicalCoupledSolution (D.prefix a) (prefixPath a x) (D.prefixHistories a x) := by
  have hp := physical_prefix_history_past D a x h hx.2
  have hs := physicalSolution_prefix D.horizon_nonneg D.data _ _ D.start.val D.driver
    (physicalPathValue x) hx.1 a
  refine ⟨?_, fun _ ↦ rfl⟩
  exact physicalSolution_data_before_transfer a.property.1 D.data _ _ _ _
    (physicalWorld_input_before D.world _ _ (hp false))
    (fun t ht ↦ historyPulse_before _ _ _ (hp true) ht.2) D.start.val
    (prefixPath a D.driver) (prefixPath a (physicalPathValue x)) hs

/-- 02.12: independently constructed coupled runs on two horizons agree
on the smaller one. For full physical constant-additive data and any a in
[0, H], the restricted longer path equals the separately assembled path for
the restricted driver/world/start, and its native records are exactly that
run's records. The proof restricts the original coupled equation and applies
arbitrary-solution uniqueness; path or history agreement is not a premise. -/
theorem physical_coupled_horizon (D : PhysicalCouplingData H N n T Λ)
    (a : HorizonTime H) :
    prefixPath a D.coupledPath = (D.prefix a).coupledPath ∧
      D.prefixHistories a D.coupledPath = (D.prefix a).coupledHistory := by
  have he := physical_coupled_unique (D.prefix a) _ _
    (physical_coupled_prefix_solution D a D.coupledPath D.coupledHistory
      (physical_coupled_solution D))
  exact ⟨he.2, he.1⟩

/-- 02.12: all timed event slots of independently constructed coupled
horizons obey closed-horizon censoring, including fixed-priority labels and
events exactly at a. Only the full physical constant-additive data and a in
[0, H] are supplied; both paths and histories are constructed here. -/
theorem physical_coupled_horizon_records (D : PhysicalCouplingData H N n T Λ)
    (a : HorizonTime H) (c : Bool) (j : ℕ) :
    (((D.prefix a).observe (D.prefix a).coupledPath c).search j).event =
      censorNativeEvent a ((D.observe D.coupledPath c).search j).event := by
  rw [← (physical_coupled_horizon D a).1]
  exact physical_observe_prefix D a D.coupledPath c j

/-- 02.12: the independently constructed smaller coupled run has exactly
the restricted larger run's integrated free input. Full physical constant-
additive data and a in [0, H] suffice. State, strict-past world and pulse
agreement inside the ordinary integrals are derived from coupled comparison;
agreement of the free inputs is not an extra compatibility premise. -/
theorem physical_coupled_horizon_free (D : PhysicalCouplingData H N n T Λ)
    (a : HorizonTime H) :
    (D.prefix a).freePath (D.prefix a).coupledHistory =
      prefixPath a (D.freePath D.coupledHistory) := by
  have hc := physical_coupled_horizon D a
  have hp := physical_prefix_history_past D a D.coupledPath D.coupledHistory
    (physical_coupled_solution D).2
  rw [hc.2] at hp
  have hpath : prefixPath a (D.response D.coupledHistory) =
      (D.prefix a).response (D.prefix a).coupledHistory :=
    congrArg physicalPathValue hc.1
  ext t j
  change (D.start.val + (∫ s in (0 : ℝ)..(t : ℝ),
    assembledDrift D.data (D.world.input ((D.prefix a).coupledHistory false).val s)
      (historyPulse (D.pause true) ((D.prefix a).coupledHistory true).val s)
      (((D.prefix a).response (D.prefix a).coupledHistory).IccExtend a.property.1 s)) +
    D.driver (prefixTime a t)) j =
    (D.start.val + (∫ s in (0 : ℝ)..(t : ℝ),
    assembledDrift D.data (D.world.input (D.coupledHistory false).val s)
      (historyPulse (D.pause true) (D.coupledHistory true).val s)
      ((D.response D.coupledHistory).IccExtend D.horizon_nonneg s)) +
    D.driver (prefixTime a t)) j
  have hi : (∫ s in (0 : ℝ)..(t : ℝ),
    assembledDrift D.data (D.world.input ((D.prefix a).coupledHistory false).val s)
      (historyPulse (D.pause true) ((D.prefix a).coupledHistory true).val s)
      (((D.prefix a).response (D.prefix a).coupledHistory).IccExtend a.property.1 s)) =
    (∫ s in (0 : ℝ)..(t : ℝ),
    assembledDrift D.data (D.world.input (D.coupledHistory false).val s)
      (historyPulse (D.pause true) (D.coupledHistory true).val s)
      ((D.response D.coupledHistory).IccExtend D.horizon_nonneg s)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
    intro s hs
    have hsa : s < (a : ℝ) := hs.2.trans_le t.property.2
    dsimp only
    rw [physicalWorld_input_before D.world _ _ (hp false).symm ⟨hs.1.le, hsa⟩,
      historyPulse_before _ _ _ (hp true).symm hsa, ← hpath,
      prefixPath_extend D.horizon_nonneg a (D.response D.coupledHistory)
        s ⟨hs.1.le, hsa.le⟩]
  rw [hi]

/-- 02.12: the minimal regulators of independently constructed coupled
horizons agree under restriction, including at the endpoint. Only full
physical constant-additive data and a in [0, H] are given; equality of states,
native records and free inputs is already proved from their original rules.
The running-supremum floor formula then transports the actual accumulated push. -/
theorem physical_coupled_horizon_regulator (D : PhysicalCouplingData H N n T Λ)
    (a : HorizonTime H) :
    (D.prefix a).regulator (D.prefix a).coupledHistory =
      prefixPath a (D.regulator D.coupledHistory) := by
  ext t i
  change floorRegulator (pathCoordinate ((D.prefix a).freePath
    (D.prefix a).coupledHistory) (.inr (.inl i))) t = _
  rw [physical_coupled_horizon_free]
  exact floorRegulator_prefix a (pathCoordinate (D.freePath D.coupledHistory)
    (.inr (.inl i))) t

end
end MindFormal
