/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1626RecallRestart.FixedTest
import MindFormal.Run.A784CutWellPosed.History

set_option linter.style.header false

namespace MindFormal.A1626RecallRestart.Fixed
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A764RetentionMonotone A760RecallComparison
  A1553NativeStopping A1067NativeFlowKernel
open scoped NNReal

/-- Length and input chosen before the experiment. An empty list gives a delay of length zero. -/
structure Stretch (N : ℕ) where
  length : ℝ≥0
  positive : 0 < length
  input : Receipt N

variable {N n p q m : ℕ} {I : EquationInstance N n (Fin p) (Fin q) (Fin m)}
  (hI : HSInstanceAdmission I) (cue : Fin N)

def duration : List (Stretch N) → ℝ≥0
  | [] => 0
  | s :: rest => s.length + duration rest

/-- Chronological action on a terminal read, with the first factor outermost. -/
def product : List (Stretch N) → (State N n p q → ℝ) → State N n p q → ℝ
  | [], f => f
  | s :: rest, f => act (transition hI cue s.input s.length) (product rest f)

theorem product_bounded (history : List (Stretch N)) {f : State N n p q → ℝ}
    (hf : BoundedRead f) : BoundedRead (product hI cue history f) := by
  induction history with
  | nil => exact hf
  | cons s rest ih => exact ih.act

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ F B}
  (E : NExp hB N n p q)

/-- A single preassigned receipt, realized by every run throughout the half-open stretch. -/
structure ScheduledAt (c H : ℝ≥0) (u : Receipt N) : Prop where
  sensed : ∀ i, i ∉ (E.observed.member ()).sensed → u.val i = 0
  actual : ∀ ω t, t < H → E.observed.input (c + t) ω () = u.val

theorem ScheduledAt.prescribed {c H : ℝ≥0} {u : Receipt N} (h : ScheduledAt E c H u) :
    Prescribed E c H u := ⟨h.sensed, .of_forall h.actual⟩

/-- Chronological realization of a finite list with deterministic switching times. -/
def follows : ℝ≥0 → List (Stretch N) → Prop
  | _, [] => True
  | c, s :: rest => ScheduledAt E c s.length s.input ∧ follows (c + s.length) rest

variable {E cue} (P : Preparation E cue)

theorem starting_state (ω : Ω) : stateAt P 0 ω = (E.observed.path () 0 ω, P.memory ω) := by
  have hm (b : Bool) : markAt P 0 ω b = memoryMark cue (P.memory ω) b := by
    unfold markAt advanceMemory
    rw [NNReal.coe_zero, A784CutWellPosed.nextIndex_actionPast_zero
      (E.observed.records 0 ω () b).property, ite_eq_left rfl]
    rcases memoryMark cue (P.memory ω) b with _ | ⟨j,d⟩ <;> simp
  change (_, markAt P 0 ω true, ageOnly (markAt P 0 ω false)) = _
  rw [hm, hm]
  rcases h : P.memory ω with ⟨a, _ | age⟩ <;> rfl

variable [F.IsRightContinuous] (hmem : E.observed.member () = I)
  (floor : A674GeneralNoise.FloorOnly E) (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)

include P hmem floor hnull in
theorem stretch_mean (history : List (Stretch N)) (c : ℝ≥0) (hp : follows E c history)
    {f : State N n p q → ℝ} (hf : BoundedRead f) :
    ∫ ω, f (stateAt P (c + duration history) ω) ∂μ =
      ∫ ω, product hI cue history f (stateAt P c ω) ∂μ := by
  induction history generalizing c with
  | nil => simp [duration, product]
  | cons s rest ih =>
    obtain ⟨hs, hr⟩ := hp
    have ht := ih (c + s.length) hr
    have he := integral_congr_ae (boundary_read hI P hmem floor hnull c (hs.prescribed E)
      (product_bounded hI cue rest hf))
    rw [integral_condExp (F.le c)] at he
    simpa only [duration, product, add_assoc] using ht.trans he

include P hmem floor hnull in
/-- The product identity for any bounded read at the end of the prescribed delay. -/
theorem history_delay_mean (history delay : List (Stretch N)) (hh : follows E 0 history)
    (hd : follows E (duration history) delay) {f : State N n p q → ℝ} (hf : BoundedRead f) :
    ∫ ω, f (stateAt P (duration history + duration delay) ω) ∂μ =
      ∫ z, product hI cue history (product hI cue delay f) z ∂(μ.map (stateAt P 0)) := by
  have h₁ := stretch_mean hI P hmem floor hnull history 0 hh (product_bounded hI cue delay hf)
  have h₂ := stretch_mean hI P hmem floor hnull delay (duration history) hd hf
  rw [integral_map ((state_known P 0).mono (F.le _) le_rfl).aemeasurable
    (product_bounded hI cue history (product_bounded hI cue delay hf)).1.aestronglyMeasurable]
  exact h₂.trans (by simpa only [zero_add] using h₁)

include P hmem floor hnull in
/-- Equation (40), also (B16.2), with the full initial law and closed cue test. -/
theorem recall_product (history delay : List (Stretch N)) (hh : follows E 0 history)
    (hd : follows E (duration history) delay) (ans : Fin N) (α : ℝ) (level H : ℝ≥0)
    (ht : Prescribed E (duration history + duration delay) H (cueInput cue level)) :
    μ.real (probeHit E () ans (duration history + duration delay) H α) =
      ∫ z, product hI cue history (product hI cue delay (success hI cue ans α level H)) z
        ∂(μ.map (stateAt P 0)) := by
  let c := duration history + duration delay
  have he := integral_congr_ae (success_conditional hI ans α P hmem floor hnull c ht)
  rw [integral_condExp (F.le c), integral_indicator_one (probeHit_measurable E () ans c H α)] at he
  exact he.trans (history_delay_mean hI P hmem floor hnull history delay hh hd
    (success_bounded hI cue ans α level H))

end
end MindFormal.A1626RecallRestart.Fixed
