import MindFormal.Run.A630NativeMargins.CorridorReads
import MindFormal.Chapters.Ch02.ClauseProofs
import MindFormal.Tools.FiniteVariationQuadraticVariation
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option linter.style.header false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

/-- RP15 with the explicit infinite value on every empty censored hitting
set, and the two exact envelope paths. This is a statement about all paths
inside the uniform corridor, so no same-start attainability is asserted. -/
@[clause "02.20" 5]
theorem result_02_20_5_censored_L636 {H θ err : ℝ} {actual reference : ℝ → ℝ}
    (herr : 0 ≤ err) (distance : ∀ t ∈ Icc 0 H, |actual t - reference t| ≤ err) :
    (firstHit H (fun t ↦ θ - err ≤ reference t) ≤ firstHit H (fun t ↦ θ ≤ actual t) ∧
      firstHit H (fun t ↦ θ ≤ actual t) ≤ firstHit H (fun t ↦ θ + err ≤ reference t)) ∧
    (firstHit H (fun t ↦ θ ≤ reference t + err) =
      firstHit H (fun t ↦ θ - err ≤ reference t)) ∧
    (firstHit H (fun t ↦ θ ≤ reference t - err) =
      firstHit H (fun t ↦ θ + err ≤ reference t)) ∧
    (∀ t, |reference t + err - reference t| ≤ err ∧
      |reference t - err - reference t| ≤ err) ∧
    ((¬ ∃ t ∈ Icc 0 H, θ ≤ actual t) → firstHit H (fun t ↦ θ ≤ actual t) = ⊤) := by
  refine ⟨firstHit_bracket distance, ?_, ?_, ?_, ?_⟩
  · congr 1
    funext t
    apply propext
    constructor <;> intro h <;> linarith
  · congr 1
    funext t
    apply propext
    constructor <;> intro h <;> linarith
  · intro t
    constructor <;> simp [abs_of_nonneg herr]
  · intro h
    exact ite_eq_right h

/-- A strictly positive crossing slope yields the stated error/m slope
bound only with the whole local derivative interval, its inclusion in the
horizon, and the separate no-earlier-lowered-hit condition. -/
@[clause "02.20" 5]
theorem result_02_20_5_slope_L636 {H θ err m tref : ℝ} {actual reference : ℝ → ℝ}
    (he : 0 ≤ err) (hm : 0 < m)
    (included : 0 ≤ tref - err / m ∧ tref + err / m ≤ H)
    (continuous : ContinuousOn reference (Icc (tref - err / m) (tref + err / m)))
    (differentiable : DifferentiableOn ℝ reference
      (interior (Icc (tref - err / m) (tref + err / m))))
    (slope : ∀ t ∈ interior (Icc (tref - err / m) (tref + err / m)), m ≤ deriv reference t)
    (crossing : reference tref = θ)
    (earlier : ∀ t ∈ Icc 0 H, t < tref - err / m → reference t < θ - err)
    (distance : ∀ t ∈ Icc 0 H, |actual t - reference t| ≤ err) :
    ∃ t ∈ Icc (tref - err / m) (tref + err / m),
      firstHit H (fun s ↦ θ ≤ actual s) = (t : WithTop ℝ) ∧ |t - tref| ≤ err / m := by
  have hd : 0 ≤ err / m := div_nonneg he hm.le
  have hmid : tref ∈ Icc (tref - err / m) (tref + err / m) := ⟨by linarith, by linarith⟩
  have hright : tref + err / m ∈ Icc (tref - err / m) (tref + err / m) :=
    ⟨by linarith, le_rfl⟩
  have hupper := (convex_Icc (tref - err / m) (tref + err / m)).mul_sub_le_image_sub_of_le_deriv
    continuous differentiable slope tref hmid (tref + err / m) hright (by linarith)
  have hmul : m * ((tref + err / m) - tref) = err := by field_simp; ring
  rw [hmul, crossing] at hupper
  have hh : tref + err / m ∈ Icc 0 H := ⟨by linarith [included.1], included.2⟩
  have hactual : θ ≤ actual (tref + err / m) := by
    have ha := (abs_le.mp (distance _ hh)).1
    linarith
  have hne : {s | s ∈ Icc 0 H ∧ θ ≤ actual s}.Nonempty := ⟨_, hh, hactual⟩
  have hlo : tref - err / m ≤ sInf {s | s ∈ Icc 0 H ∧ θ ≤ actual s} := by
    apply le_csInf hne
    intro s hs
    by_contra h
    have hr := earlier s hs.1 (lt_of_not_ge h)
    have ha := (abs_le.mp (distance s hs.1)).2
    linarith [hs.2]
  have hhi : sInf {s | s ∈ Icc 0 H ∧ θ ≤ actual s} ≤ tref + err / m :=
    csInf_le ⟨0, fun s hs ↦ hs.1.1⟩ ⟨hh, hactual⟩
  refine ⟨_, ⟨hlo, hhi⟩, ?_, ?_⟩
  · exact ite_eq_left ⟨_, hh, hactual⟩
  · exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem constant_reference_firstHit {H ν target start level : ℝ}
    (hn : 0 < ν) (hl : start < level) (hu : level < target)
    (hH : passageTime ν target start level ≤ H) :
    firstHit H (fun t ↦ level ≤ referenceActivity ν target start t) =
      (passageTime ν target start level : WithTop ℝ) := by
  have ht : passageTime ν target start level ∈ Icc 0 H :=
    ⟨(passageTime_pos hn hl hu).le, hH⟩
  have hhit := (referenceActivity_at_passage hn hl hu).ge
  have hne : ∃ t ∈ Icc 0 H, level ≤ referenceActivity ν target start t := ⟨_, ht, hhit⟩
  rw [firstHit, ite_eq_left hne]
  congr 1
  apply le_antisymm
  · exact csInf_le ⟨0, fun t ht ↦ ht.1.1⟩ ⟨ht, hhit⟩
  · apply le_csInf (s := {t : ℝ | t ∈ Icc 0 H ∧ level ≤ referenceActivity ν target start t}) hne
    intro t ht
    exact (qualification_iff hn hl hu).mp ht.2

/-- RP16 on the source's exact logarithm domains. Both shifted censored
times are finite when the upper time is in the horizon, and the two
logarithmic differences are calculated without a Gaussian passage model. -/
@[clause "02.20" 5]
theorem result_02_20_5_logs_L636 {H ν target start θ err : ℝ}
    (hn : 0 < ν) (he : 0 ≤ err) (hl : start < θ - err) (hu : θ + err < target)
    (hH : passageTime ν target start (θ + err) ≤ H) :
    firstHit H (fun t ↦ θ - err ≤ referenceActivity ν target start t) =
      (passageTime ν target start (θ - err) : WithTop ℝ) ∧
    firstHit H (fun t ↦ θ + err ≤ referenceActivity ν target start t) =
      (passageTime ν target start (θ + err) : WithTop ℝ) ∧
    passageTime ν target start θ - passageTime ν target start (θ - err) =
      Real.log (1 + err / (target - θ)) / ν ∧
    passageTime ν target start (θ + err) - passageTime ν target start θ =
      -Real.log (1 - err / (target - θ)) / ν ∧
    0 < 1 - err / (target - θ) ∧ 0 < 1 + err / (target - θ) := by
  have hlower : passageTime ν target start (θ - err) ≤ passageTime ν target start (θ + err) :=
    passageTime_need_mono hn hl (by linarith) hu
  obtain ⟨hm, hp⟩ := shifted_passage_differences (ν := ν) he hl hu
  refine ⟨constant_reference_firstHit hn hl (by linarith) (hlower.trans hH),
    constant_reference_firstHit hn (by linarith) hu hH, hm, hp, ?_, ?_⟩
  · have hgap : 0 < target - θ := by linarith
    have hdiv : err / (target - θ) < 1 := (div_lt_one hgap).mpr (by linarith)
    linarith
  · have hgap : 0 ≤ err / (target - θ) := div_nonneg he (by linarith)
    linarith

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- RP15 applied jointly to the actual native action guards and joint
focus/awareness reads on the common complete-writer corridor. Every
participant, label, threshold and both clocks share its single failure
bill. Empty actual hitting sets retain infinity. The preceding arbitrary
scalar theorem proves the sharp shifted envelopes and censored conventions;
no successful history or actual path-distance enclosure is assumed here. -/
@[clause "02.20" 5]
theorem result_02_20_5_native_arrivals_L636
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    {H : ℝ≥0} (C : CorridorBudget E H) :
    1 - C.failure ≤ μ.real {ω | ∀ a c (i : Fin (N a)) (θ : ℝ),
      (firstHit H (fun t ↦ θ - C.guardError c ≤ C.referenceGuard ω a c t i) ≤
        firstHit H (fun t ↦ θ ≤ E.observed.nativeGuard H ω a c t i) ∧
      firstHit H (fun t ↦ θ ≤ E.observed.nativeGuard H ω a c t i) ≤
        firstHit H (fun t ↦ θ + C.guardError c ≤ C.referenceGuard ω a c t i)) ∧
      ((¬ ∃ t ∈ Icc (0 : ℝ) H, θ ≤ E.observed.nativeGuard H ω a c t i) →
        firstHit H (fun t ↦ θ ≤ E.observed.nativeGuard H ω a c t i) = ⊤)} := by
  apply C.good_mass.trans
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω a c i θ
  have he : 0 ≤ C.guardError c := by
    cases c
    · exact C.scoreError_nonneg false
    · exact le_max_of_le_left C.error_nonneg
  have hh := result_02_20_5_censored_L636 (θ := θ) he
    (fun t ht ↦ C.guard_distance hω a c t ht i)
  exact ⟨hh.1,hh.2.2.2.2⟩

/-- RP14 on actual native IV or V, with the common error event derived
from the local full-state budget. A zero-opening first search is the
special case k=0, L=0, release=0. Later searches require their displayed
actual release window. All output rivals, the focus awareness minimum,
an empty rival set, threshold equality and the closed deadline are kept. -/
@[clause "02.20" 5]
theorem result_02_20_5_selection_L636
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    {H : ℝ≥0} (C : CorridorBudget E H) (a : A) (c : Bool) (k : ℕ) (winner : Fin (N a))
    {L U : ℝ} (h0 : 0 ≤ L) (hLU : L ≤ U) (hH : U ≤ H)
    (release : ∀ ω ∈ C.inputEnclosure, E.observed.nativeRelease H ω a c k ∈ Icc L U)
    (qualifies : ∀ ω ∈ C.inputEnclosure, C.guardError c < C.referenceGuard ω a c U winner)
    (rivals : ∀ ω ∈ C.inputEnclosure, ∀ t ∈ Icc L U, ∀ j,
      j ≠ winner → C.referenceGuard ω a c t j < -C.guardError c) :
    1 - C.failure ≤ μ.real {ω | ∃ t ∈ Icc (E.observed.nativeRelease H ω a c k) U,
      (E.observed.records H ω a c).val.val k = (t, Sum.inl winner)} := by
  exact native_first_label_probability E.observed H a c k winner _ hLU hH C.good C.good_mass
    (fun _ hω ↦ release _ (C.good_subset hω))
    (fun _ hω t ht i ↦ C.guard_distance hω a c t ⟨h0.trans ht.1, ht.2.trans hH⟩ i)
    (fun _ hω ↦ qualifies _ (C.good_subset hω))
    (fun _ hω ↦ rivals _ (C.good_subset hω))

end
end MindFormal.A630NativeMargins
