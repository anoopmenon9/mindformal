import MindFormal.Run.A784CutWellPosed.History
import MindFormal.Run.A784CutWellPosed.Second
import MindFormal.Run.A775KilledProbe.Probe
set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! A spacing history and its recall probability as the product of complete transitions.

Segment `j < M` holds the input `w j` for the duration `y j` (episodes, gaps, the delay last);
then the cue-only probe holds `cue` (`histProg`). Every complete experiment of that history
(its own restart coupling from time zero, entering law `μ₀`) carries `μ₀` by the segments'
constant-input kernels to the probe onset (`hist_law`), so its recall probability is the product
`μ₀ K₀(y₀) ⋯ K_{M-1}(y_{M-1}) H` of the segments' complete transition families with the probe's
success read `H = 1 - Q 1` (`hist_recall`). -/

namespace MindFormal.A784CutWellPosed
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld A775KilledProbe A759CompleteRestart
  A769RestartConsumers A764RetentionMonotone A699Shared A760RecallComparison Spacing
open scoped NNReal Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- The boundary before segment `j`. -/
def bound (y : ℕ → ℝ) (j : ℕ) : ℝ≥0 := ∑ i ∈ Finset.range j, (y i).toNNReal

theorem bound_succ (y : ℕ → ℝ) (j : ℕ) : bound y (j + 1) = bound y j + (y j).toNNReal :=
  Finset.sum_range_succ _ _

theorem bound_mono (y : ℕ → ℝ) {i j : ℕ} (h : i ≤ j) : bound y i ≤ bound y j :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

/-- The history's program: the segments' inputs on their intervals, then the cue. -/
def histProg (w : ℕ → GroupInput A N) (cue : GroupInput A N) (y : ℕ → ℝ) : ℕ → Program A N
  | 0 => fun _ ↦ cue
  | k + 1 => switchProgram (bound y k) (histProg w cue y k)
      (switchProgram (bound y (k + 1)) (fun _ ↦ w k) fun _ ↦ cue)

omit [Fintype J] in
theorem histProg_admissible {sensed : (a : A) → Finset (Fin (N a))} {w : ℕ → GroupInput A N}
    {cue : GroupInput A N} (hw : ∀ j, Admissible sensed fun _ ↦ w j)
    (hcue : Admissible sensed fun _ ↦ cue) (y : ℕ → ℝ) (k : ℕ) :
    Admissible sensed (histProg w cue y k) := by
  induction k with
  | zero => exact hcue
  | succ k ih => exact ih.switch ((hw k).switch hcue _) _

omit [Fintype A] [Fintype J] in
theorem histProg_after (w : ℕ → GroupInput A N) (cue : GroupInput A N) (y : ℕ → ℝ) (k : ℕ)
    {s : ℝ≥0} (hs : bound y k ≤ s) : histProg w cue y k s = cue := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [histProg, switchProgram]
    rw [ite_eq_right (not_lt.mpr ((bound_mono y (Nat.le_succ k)).trans hs)),
      ite_eq_right (not_lt.mpr hs)]

omit [Fintype A] [Fintype J] in
theorem histProg_seg (w : ℕ → GroupInput A N) (cue : GroupInput A N) (y : ℕ → ℝ) {j k : ℕ}
    (hjk : j < k) {s : ℝ≥0} (h1 : bound y j ≤ s) (h2 : s < bound y j + (y j).toNNReal) :
    histProg w cue y k s = w j := by
  induction k with
  | zero => exact absurd hjk (Nat.not_lt_zero _)
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | heq
    · simp only [histProg, switchProgram]
      have : s < bound y k := h2.trans_le (by
        rw [← bound_succ]; exact bound_mono y hlt)
      rw [ite_eq_left this]
      exact ih hlt
    · subst heq
      simp only [histProg, switchProgram]
      rw [ite_eq_right (not_lt.mpr h1), bound_succ, ite_eq_left h2]

variable [ℱ.IsRightContinuous] (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

include hnull in
/-- **The law of the complete information at every boundary of the history.** -/
theorem hist_law {E₀ E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
    (hm : E.observed.member = E₀.observed.member) (floor : A674GeneralNoise.FloorOnly E)
    {w : ℕ → GroupInput A N} {cue : GroupInput A N} {y : ℕ → ℝ} {M : ℕ}
    (hu : Exogenous E (histProg w cue y M))
    {Rec : Type*} [MeasurableSpace Rec] {I : Instrument A N n V Λ Unit Unit Rec}
    (P₀ : WellPosed hB E.observed.member
      (afterRespond (n := n) (V := V) (Λ := Λ) (histProg w cue y M) 0) I)
    (hw : ∀ j, Admissible (fun a ↦ (E₀.observed.member a).sensed) fun _ ↦ w j)
    (Pw : ∀ j, ∀ e : ℝ≥0, WellPosed hB E₀.observed.member
      (constRespond (n := n) (V := V) (Λ := Λ) (w j))
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) e)) {j : ℕ} (hj : j ≤ M) :
    μ.map (info E.observed (bound y j)) =
      pushUpTo (fun i ↦ constKernel (Pw i (y i).toNNReal)) j (μ.map (info E.observed 0)) := by
  induction j with
  | zero => simp [bound]
  | succ j ih =>
    rw [bound_succ, pushUpTo_succ, ← ih (by omega)]
    have hw' : Admissible (fun a ↦ (E.observed.member a).sensed) fun _ ↦ w j := hm ▸ hw j
    exact constant_step_of_coupling hnull floor hu P₀ (c := bound y j) (ℓ := (y j).toNNReal)
      hw' (fun s h1 h2 ↦ histProg_seg w cue y (by omega) h1 h2)
      (retarget (Pw j (y j).toNNReal) hm rfl)

theorem afterRespond_const (cue : GroupInput A N) (c : ℝ≥0) :
    afterRespond (n := n) (V := V) (Λ := Λ) (fun _ : ℝ≥0 ↦ cue) c = constRespond cue := rfl

/-- The probe's success read: one minus its killed transition of the constant cue. -/
def probeRead {memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J}
    {cue : GroupInput A N} {ℓ : ℝ≥0}
    (Pp : WellPosed hB memb (constRespond (n := n) (V := V) (Λ := Λ) cue)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓ))
    (a : A) (i : Fin (N a)) (α : ℝ) : Info A N n V Λ → ℝ :=
  success (retarget Pp rfl (afterRespond_const cue 0)) a i α

include hnull in
/-- **The recall probability of a history is the product of its complete transitions.** -/
theorem hist_recall {E₀ E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
    (hm : E.observed.member = E₀.observed.member) (floor : A674GeneralNoise.FloorOnly E)
    {w : ℕ → GroupInput A N} {cue : GroupInput A N} {y : ℕ → ℝ} {M : ℕ}
    (hu : Exogenous E (histProg w cue y M))
    {Rec : Type*} [MeasurableSpace Rec] {I : Instrument A N n V Λ Unit Unit Rec}
    (P₀ : WellPosed hB E.observed.member
      (afterRespond (n := n) (V := V) (Λ := Λ) (histProg w cue y M) 0) I)
    (hw : ∀ j, Admissible (fun a ↦ (E₀.observed.member a).sensed) fun _ ↦ w j)
    (Pw : ∀ j, ∀ e : ℝ≥0, WellPosed hB E₀.observed.member
      (constRespond (n := n) (V := V) (Λ := Λ) (w j))
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) e))
    {ℓt : ℝ≥0} (Pp : WellPosed hB E₀.observed.member (constRespond (n := n) (V := V) (Λ := Λ) cue)
      (delayInstrument (A := A) (N := N) (n := n) (V := V) (Λ := Λ) ℓt))
    (a : A) (i : Fin (N a)) (α : ℝ) :
    μ.real (probeHit E a i (bound y M) ℓt α) =
      ∫ z, probeRead Pp a i α z ∂(pushUpTo (fun j ↦ constKernel (Pw j (y j).toNNReal)) M
        (μ.map (info E.observed 0))) := by
  have hworld : afterRespond (n := n) (V := V) (Λ := Λ) (histProg w cue y M) (bound y M) =
      constRespond cue := by
    funext t z ξ h
    exact histProg_after w cue y M le_self_add
  rw [recall_at_onset floor hu (retarget Pp hm hworld) a i α,
    hist_law hnull hm floor hu P₀ hw Pw le_rfl]
  rfl

end
end MindFormal.A784CutWellPosed
