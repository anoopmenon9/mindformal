import MindFormal.Run.HomogeneousKernel
import MindFormal.Run.NativeFuturePrefix
import MindFormal.Run.NativeCompletion
import MindFormal.Run.NativeCompletionOccupation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory RetainedClock
open scoped NNReal

namespace CurrentSegmentProgram
variable {A : Type*} [Fintype A] [Nonempty A] {H : ℝ} {N n : A → ℕ}
  {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {Memory Source : Type*} [MeasurableSpace Memory] [MeasurableSpace Source]

/-- The computed elapsed time until all declared participants' first V
acts, or the deadline. The empty instrument has zero elapsed duration. -/
def completionDuration (P : CurrentSegmentProgram A H N n T Λ Memory Source) :
    List A → P.State × Source → ℝ≥0
  | [], _ => 0
  | a :: rest, p => max (P.firstCompletion (a,false) p) (P.completionDuration rest p)

theorem completionDuration_measurable (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (participants : List A) : Measurable (P.completionDuration participants) := by
  induction participants with
  | nil => exact measurable_const
  | cons a rest ih => exact (P.firstCompletion_measurable (a,false)).max ih

theorem completionDuration_le (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (participants : List A) (p : P.State × Source) :
    P.completionDuration participants p ≤ H.toNNReal := by
  induction participants with
  | nil => exact bot_le
  | cons a rest ih => exact max_le (P.firstCompletion_le (a,false) p) ih

end CurrentSegmentProgram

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
local notation "fresh" => BrownianFiltration.continuousFuture
  (Sum.elim G.brownian W.world.privateSource)

/-- A computed first-event/deadline duration is the original next native
time capped at the deadline, less the entering time. Deferral stays absent;
an event exactly at the deadline is retained with its original mark. -/
theorem firstCompletion_actual (τ : Ω → ℝ≥0) (H : ℝ≥0) (d : A × Bool) :
    (E).cappedNextNative τ H d =ᵐ[G.μ] fun ω ↦
      τ ω + (P H).firstCompletion d (X τ ω, fresh τ ω) := by
  filter_upwards [W.histories_actual admission constant complete start τ H] with ω hh
  let D := (E).data.globalData ω
  let k := nextIndex ((D.toFinite (τ ω)).history d).val
  let c : HorizonTime ((τ ω + H : ℝ≥0) : ℝ) :=
    ⟨τ ω, (τ ω).coe_nonneg, by
      change (τ ω : ℝ) ≤ τ ω + H; linarith [H.coe_nonneg]⟩
  have he := physicalGroupGlobal_future_event D (τ ω + H) c d 0
  simp only [Nat.add_zero] at he
  change (((D.toFinite (τ ω + H)).futureSchedule c d).search 0).event =
    (D.finiteEvent (τ ω + H) d k).map (fun p ↦ (p.1 - (τ ω : ℝ),p.2)) at he
  rw [physicalGroupGlobal_event_eq] at he
  have ha := admitted_nextNative_after E τ d ω
  change (τ ω : WithTop ℝ≥0) < D.hitTime d k at ha
  unfold CurrentSegmentProgram.firstCompletion
  rw [← hh]
  change (E).cappedNextNative τ H d ω = τ ω +
    (if ((nativeActionHistory ((D.toFinite (τ ω + H)).futureSchedule c d)).val 0).2 =
      Sum.inr () then (H : ℝ).toNNReal else min (H : ℝ).toNNReal
        (((nativeActionHistory ((D.toFinite (τ ω + H)).futureSchedule c d)).val 0).1.toNNReal))
  simp only [nativeActionHistory, he]
  change min ((D.hitTime d k).untopD (τ ω + H)) (τ ω + H) = _
  cases hg : D.event d k with
  | none =>
    simp only [PhysicalGroupGlobalData.hitTime, hg, Option.elim, WithTop.untopD_top,
      min_self, censorNativeEvent, Option.map_none, emptyActionSlot, ↓reduceIte,
      Real.toNNReal_coe]
  | some p =>
    have hp0 := physicalGroupGlobal_event_nonneg D d k p hg
    have hp : (τ ω : ℝ) < p.1 := by
      simpa only [PhysicalGroupGlobalData.hitTime, hg, Option.elim, WithTop.coe_lt_coe,
        ← NNReal.coe_lt_coe, Real.coe_toNNReal _ hp0] using ha
    simp only [PhysicalGroupGlobalData.hitTime, hg, Option.elim, WithTop.untopD_coe,
      censorNativeEvent, Real.toNNReal_coe]
    by_cases hb : p.1 ≤ (τ ω + H : ℝ≥0)
    · simp only [hb, ↓reduceIte, Option.map_some, Sum.inl_ne_inr]
      have hb' : p.1.toNNReal ≤ τ ω + H := Real.toNNReal_le_iff_le_coe.mpr hb
      have he' : (p.1 - (τ ω : ℝ)).toNNReal ≤ H := by
        apply Real.toNNReal_le_iff_le_coe.mpr
        change p.1 ≤ (τ ω : ℝ) + H at hb
        linarith
      rw [min_eq_left hb', min_eq_right he']
      apply NNReal.eq
      simp only [NNReal.coe_add, Real.coe_toNNReal _ hp0,
        Real.coe_toNNReal _ (sub_nonneg.mpr hp.le)]
      ring
    · simp only [hb, ↓reduceIte, Option.map_none, emptyActionSlot]
      exact min_eq_right (le_of_lt (Real.lt_toNNReal_iff_coe_lt.mpr (lt_of_not_ge hb)))

/-- The computed duration of the all-participant instrument is exactly
the elapsed time to the original declared completion, on original sources. -/
theorem completionDuration_actual (τ : Ω → ℝ≥0) (H : ℝ≥0) (participants : List A) :
    (E).completion τ H participants =ᵐ[G.μ] fun ω ↦
      τ ω + (P H).completionDuration participants (X τ ω, fresh τ ω) := by
  induction participants with
  | nil => exact Filter.Eventually.of_forall (fun _ ↦ (add_zero _).symm)
  | cons a rest ih =>
    filter_upwards [W.firstCompletion_actual admission constant complete start τ H (a,false),
      ih] with ω ha hr
    change max _ _ = τ ω + max _ _
    rw [ha, hr]
    exact (add_max _ _ _).symm

end HomogeneousGroupWorld
end
end MindFormal
