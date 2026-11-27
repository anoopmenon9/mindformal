import MindFormal.Run.A595Finite.Race
set_option linter.style.header false

namespace MindFormal.A595Finite
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {P : Parameters E a H} {C : Read P}

/-- Named cue/outcome reads and native answers on one prepared continuing
history. Repeated reads and both IV/V answers share one failure charge.
The indices are labels only: each read uses the complete native pool. -/
structure Menu (C : Read P) (I K : Type*) where
  time : I → ℝ
  time_mem : ∀ i, time i ∈ Icc 0 (H : ℝ)
  content : I → Fin (N a)
  unit : I → ℝ
  unit_pos : ∀ i, 0 < unit i
  coefficient : I → ℝ
  answer : K → Answer C

namespace Menu
variable {I K : Type*} [Fintype I] (M : Menu C I K)

def actual (ω : Ω) (i : I) : ℝ :=
  GivenCompleteHistory.likelihood E.observed a (M.unit i) (M.time i).toNNReal ω (M.content i)

def reference (i : I) : ℝ := C.reference (M.content i) (M.time i) / M.unit i

def error (i : I) : ℝ := C.errorBound (M.content i) (M.time i) / M.unit i

def contrast (ω : Ω) : ℝ := ∑ i, M.coefficient i * M.actual ω i

def referenceContrast : ℝ := ∑ i, M.coefficient i * M.reference i

def bill : ℝ := ∑ i, |M.coefficient i| * M.error i

/-- The menu output includes all reads, signed contrasts, calibration tests
and actual first native answers. Accuracy and inaccuracy have their distinct
strictness; a thin sign margin makes no assertion. -/
structure Success (ω : Ω) : Prop where
  reads : ∀ i, |M.actual ω i - M.reference i| ≤ M.error i
  contrast : |M.contrast ω - M.referenceContrast| ≤ M.bill
  sign : M.bill < |M.referenceContrast| →
    (0 < M.contrast ω ↔ 0 < M.referenceContrast) ∧
      (M.contrast ω < 0 ↔ M.referenceContrast < 0)
  accuracy : ∀ i π ε, |M.reference i - π| + M.error i ≤ ε →
    |M.actual ω i - π| ≤ ε
  inaccuracy : ∀ i π ε, ε < |M.reference i - π| - M.error i →
    ε < |M.actual ω i - π|
  native : ∀ k, ∃ t ∈ Icc (M.answer k).lower (M.answer k).upper,
    (E.observed.records H ω a (M.answer k).clock).val.val (M.answer k).slot =
      (t, Sum.inl (M.answer k).winner)

theorem success {ω : Ω} (h : C.Certified ω) : M.Success ω := by
  have hr (i) : |M.actual ω i - M.reference i| ≤ M.error i :=
    h.likelihood C (M.unit i) (M.unit_pos i) (M.time_mem i) (M.content i)
  have hc : |M.contrast ω - M.referenceContrast| ≤ M.bill :=
    finite_contrast_error M.coefficient (M.actual ω) M.reference M.error hr
  exact ⟨hr, hc, margin_sign hc,
    fun i _ _ hm ↦ JudgmentMargins.calibration_accuracy (hr i) hm,
    fun i _ _ hm ↦ JudgmentMargins.calibration_inaccuracy (hr i) hm,
    fun k ↦ (M.answer k).native h⟩

/-- A complete finite menu is certified by the original run's own event.
No independence, separately supplied success event or successful native
command stream is assumed. K may be any menu index set; finite consumers
instantiate it by their finite answer battery. -/
theorem event [Finite J] (Q : Noise P) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - Q.failure ≤ μ.real good ∧
      ∀ ω ∈ good, C.Certified ω ∧ M.Success ω := by
  obtain ⟨good, hm, hp, he⟩ := C.certified_event Q
  exact ⟨good, hm, hp, fun ω hω ↦ ⟨he ω hω, M.success (he ω hω)⟩⟩

end Menu

theorem Read.Certified.awareness {ω : Ω} (h : C.Certified ω) (bar : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) :
    {i | bar + C.errorBound i t ≤ C.reference i t} ⊆
        {i | bar ≤ mindActivity (E.observed.path a t.toNNReal ω) i} ∧
      {i | bar ≤ mindActivity (E.observed.path a t.toNNReal ω) i} ⊆
        {i | bar - C.errorBound i t ≤ C.reference i t} :=
  threshold_sandwich _ _ _ bar (h.activity t ht)

end
end MindFormal.A595Finite
