import MindFormal.Run.A914PrimitiveLaw.PrimitiveLaw
import MindFormal.Run.A709HeldConcepts.ScalarPassage
import MindFormal.Run.A881NativeLaw.Nonexplosion
set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 8

/-! Arrival chances are canonical Gaussian functionals. The by-deadline arrival
chance of a presented complete experiment equals the arrival chance of the
canonical run under the completed law of the primitives, and it is the
increasing limit of that chance restricted to staying inside the state box. -/

namespace MindFormal.A914PrimitiveLaw
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld
open scoped NNReal ENNReal Topology

/-- The arrival event of a continuous path on a compact horizon is closed, hence measurable. -/
theorem measurableSet_reach (H : ℝ≥0) (α : ℝ) :
    MeasurableSet {f : C(HorizonTime (H : ℝ), ℝ) | ∃ t, α ≤ f t} := by
  apply IsClosed.measurableSet
  rw [← isOpen_compl_iff]
  rw [Metric.isOpen_iff]
  intro f hf
  simp only [mem_compl_iff, mem_ofPred_eq, not_exists, not_le] at hf
  have hne : (univ : Set (HorizonTime (H : ℝ))).Nonempty :=
    ⟨⟨0, le_rfl, NNReal.coe_nonneg H⟩, mem_univ _⟩
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMaxOn hne f.continuous.continuousOn
  refine ⟨α - f m, sub_pos.mpr (hf m), fun g hg ↦ ?_⟩
  simp only [mem_compl_iff, mem_ofPred_eq, not_exists, not_le]
  intro t
  have h1 : |g t - f t| ≤ dist g f := by
    rw [← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist t
  have h2 : f t ≤ f m := hm (mem_univ t)
  have h3 : dist g f < α - f m := hg
  have := (abs_le.mp h1).2
  linarith

variable {A J : Type*} [Fintype A] [Fintype J] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] {Z : Type*} [MeasurableSpace Z]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  [ℱ.IsRightContinuous] (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
  (memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J)
  (adm : ∀ a, HSInstanceAdmission (memb a))
  {P : Presentation A N (fun a ↦ (memb a).sensed) Z}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB} {ζ : Ω → Z}

include hnull in
/-- **The arrival chance is the canonical one.** -/
theorem nativePassage_canon (hP : Presented memb E P ζ) (a : A) (i : Fin (N a))
    (H : ℝ≥0) (α : ℝ) :
    A709HeldConcepts.nativePassage E a i H α =
      A709HeldConcepts.nativePassage (canonRun memb adm P (primLaw μ E ζ)
        (primLaw_brownian hnull hP.zeta) (primLaw_physical hnull hP.zeta)) a i H α := by
  have hΦ := primitives_measurable (E := E) hnull hP.zeta
  have hMP : MeasurePreserving (toCanon (primLaw μ E ζ) (primitives E ζ)) μ
      (primLaw μ E ζ).completion :=
    measurePreserving_toCanon (primLaw μ E ζ) hnull hΦ rfl
  set Es := canonRun memb adm P (primLaw μ E ζ) (primLaw_brownian hnull hP.zeta)
    (primLaw_physical hnull hP.zeta)
  have hS := measurableSet_reach H α
  have hm : MeasurableSet {p | ∃ t, α ≤ A699Shared.nativeActivityPath Es a i H p t} :=
    (A699Shared.nativeActivityPath_measurable Es a i H) hS
  unfold A709HeldConcepts.nativePassage
  rw [Measure.real, Measure.real, ← hMP.measure_preimage hm.nullMeasurableSet]
  congr 1
  apply measure_congr
  filter_upwards [path_eq_canonRun memb adm P hnull hP] with ω h
  have he : A699Shared.nativeActivityPath E a i H ω =
      A699Shared.nativeActivityPath Es a i H (toCanon (primLaw μ E ζ) (primitives E ζ) ω) := by
    ext t
    simp only [A699Shared.nativeActivityPath, ContinuousMap.coe_mk, GivenCompleteHistory.activity,
      h.1 a]
    rfl
  change (A699Shared.nativeActivityPath E a i H ω ∈
    {f : C(HorizonTime (H : ℝ), ℝ) | ∃ t, α ≤ f t}) = _
  rw [he]
  rfl

include hnull in
/-- **The canonical Gaussian functional as a box limit.** The arrival chance of the canonical
run is the limit, over growing state boxes, of its arrival chance restricted to never leaving
the box before the deadline. -/
theorem canon_box_limit (hP : Presented memb E P ζ) (a : A) (i : Fin (N a))
    (H : ℝ≥0) (α : ℝ) :
    let Es := canonRun memb adm P (primLaw μ E ζ) (primLaw_brownian hnull hP.zeta)
      (primLaw_physical hnull hP.zeta)
    Tendsto (fun R ↦ (primLaw μ E ζ).completion.real
      ({p | ∃ t, α ≤ A699Shared.nativeActivityPath Es a i H p t} ∩
        A881NativeLaw.nativeBoxEvent Es H R)) atTop
      (𝓝 (A709HeldConcepts.nativePassage Es a i H α)) :=
  A881NativeLaw.native_passage_box_limit _ a i H α

end
end MindFormal.A914PrimitiveLaw
