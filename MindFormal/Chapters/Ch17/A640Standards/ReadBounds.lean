import MindFormal.Chapters.Ch17.A640Standards.Rectangles
set_option linter.style.header false

namespace MindFormal.A640Standards.ReadObject
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} {B : OwnBox E H}

/-- A property holding throughout a computed event has probability above
one half when that event's failure bill is below one half. This common step
serves awareness, native utility and numerical calibration reads. -/
theorem event_majority {good : Set Ω} {P : Ω → Prop} {δ : ℝ}
    (hp : 1 - δ ≤ E.ground.μ.real good) (he : ∀ ω ∈ good, P ω)
    (failure : δ < 1 / 2) : 1 / 2 < E.ground.μ.real {ω | P ω} := by
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  exact lt_of_lt_of_le (by linarith) (measureReal_mono he)

/-- Agreement with a fixed annotation on the computed event transfers to
majority. The event and its bill are supplied by the coefficient theorem;
this step adds no failure charge and works with refined enclosures too. -/
theorem majority_of_agreement (i : Fin N) {good : Set Ω} (hm : MeasurableSet good)
    {δ t α : ℝ} {P : Prop} (hp : 1 - δ ≤ E.ground.μ.real good)
    (agree : ∀ ω ∈ good, (α ≤ (E.supportHistory ω).x t i ↔ P))
    (failure : δ < 1 / 2) :
    (1 / 2 < E.ground.μ.real {ω | α ≤ (E.supportHistory ω).x t i}) ↔ P := by
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  by_cases hr : P
  · exact iff_of_true (event_majority hp (fun ω hω ↦ (agree ω hω).mpr hr) failure) hr
  · have hsub : {ω | α ≤ (E.supportHistory ω).x t i} ⊆ goodᶜ :=
      fun ω ha hω ↦ hr ((agree ω hω).mp ha)
    have hh := measureReal_mono (μ := E.ground.μ) hsub
    have hc := probReal_add_probReal_compl (μ := E.ground.μ) hm
    exact iff_of_false (by linarith) hr

/-- A strict margin converts either the original or the refined enclosure
into the annotation agreement used by the common majority transfer. -/
theorem majority_of_event (i : Fin N) {good : Set Ω} (hm : MeasurableSet good)
    {δ ref e t α : ℝ} (hp : 1 - δ ≤ E.ground.μ.real good)
    (he : ∀ ω ∈ good, |(E.supportHistory ω).x t i - ref| ≤ e)
    (failure : δ < 1 / 2) (margin : e < |ref - α|) :
    (1 / 2 < E.ground.μ.real {ω | α ≤ (E.supportHistory ω).x t i}) ↔ α ≤ ref := by
  apply majority_of_agreement i hm hp _ failure
  intro ω hω
  have he' := abs_le.mp (he ω hω)
  by_cases hr : α ≤ ref
  · rw [abs_of_nonneg (sub_nonneg.mpr hr)] at margin
    have ha : α ≤ (E.supportHistory ω).x t i := by linarith [he'.1]
    simp only [hr,ha]
  · have hr' := lt_of_not_ge hr
    rw [abs_of_neg (sub_neg.mpr hr')] at margin
    have ha : ¬α ≤ (E.supportHistory ω).x t i := by linarith [he'.2]
    simp only [hr,ha]

/-- The native majority bit follows a strict comparison margin and
a computed failure below one half. This holds for every selected time and
port, hence for every member of a declared battery. -/
theorem majority_comparison (C : LoadComparison B) (hH : H ≤ E.horizon)
    {t α : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (i : Fin N)
    (failure : B.errorProbability < 1 / 2)
    (margin : C.activityError i t < |C.reference i t - α|) :
    (1 / 2 < E.ground.μ.real {ω | α ≤ (E.supportHistory ω).x t i}) ↔ α ≤ C.reference i t := by
  obtain ⟨good,hm,_,hp,he⟩ := C.event hH
  exact majority_of_event i hm hp (fun ω hω ↦ he ω hω t ht i) failure margin

/-- RM1.5's exact algebraic floor cut for a positive target
requirement. The strict signs are the sufficient-majority signs. -/
theorem floor_cut_iff {σ own other g r h : ℝ}
    (hσ : 0 < σ) (hown : 0 ≤ own) (hother : 0 ≤ other)
    (hh : 0 < h) (hr : 0 < r) (hθ : 0 < g + r / h) :
    (r < h * max (own / (σ + own + other) - g) 0 ↔
      σ < own * (1 - (g + r / h)) / (g + r / h) - other) ∧
    (h * max (own / (σ + own + other) - g) 0 < r ↔
      own * (1 - (g + r / h)) / (g + r / h) - other < σ) := by
  have hP : 0 < σ + own + other := by positivity
  have hrh := div_pos hr hh
  constructor
  · rw [mul_comm h, ← div_lt_iff₀ hh, lt_max_iff]
    simp only [not_lt_of_ge hrh.le, or_false, lt_sub_iff_add_lt]
    rw [lt_div_iff₀ hP, lt_div_iff₀ hθ]
    constructor <;> intro hx <;> nlinarith
  · rw [mul_comm h, ← lt_div_iff₀ hh, max_lt_iff, and_iff_left hrh,
      sub_lt_iff_lt_add, div_lt_iff₀ hP, sub_lt_iff_lt_add, div_lt_iff₀ hθ]
    constructor <;> intro hx <;> nlinarith

/-- A one-cell enclosure is RM1.4's displayed constant envelope, with
the same positive parts and the stronger 2b allowance. -/
theorem one_cell_envelopes (C : LoadComparison B) (one : C.cells = 1) (i : Fin N) :
    activityLower C i H = max (Real.exp (-E.mind.activity.ν * H) * (C.start i - C.startError i) +
      HeldPool.rise E.mind.activity.ν H * targetLower C 0 i -
      2 * B.allowance (.inr (.inl i))) 0 ∧
    activityUpper C i H = Real.exp (-E.mind.activity.ν * H) * (C.start i + C.startError i) +
      HeldPool.rise E.mind.activity.ν H * targetUpper C 0 i +
      2 * B.allowance (.inr (.inl i)) := by
  have hlast : C.cut 1 = H := one ▸ C.last
  simp [activityLower,activityUpper,piecewiseComparison,one,comparisonWeight,C.first,hlast,
    HeldPool.rise]

/-- RM1.5's positive floor region, applied to the actual majority.
The entering lower envelope, raw allowance and positive activity requirement
are the entry's explicit holds; the strict floor test forces the share below one. -/
theorem positive_floor_majority (C : LoadComparison B) (hH : H ≤ E.horizon)
    (one : C.cells = 1) (hH0 : 0 < H) (i : Fin N) (α : ℝ)
    (failure : B.errorProbability < 1 / 2)
    (hr : 0 < α - Real.exp (-E.mind.activity.ν * H) * (C.start i - C.startError i) +
      2 * B.allowance (.inr (.inl i)))
    (floor : E.mind.activity.σ < supportLower C 0 i *
      (1 - (E.mind.activity.g +
        (α - Real.exp (-E.mind.activity.ν * H) * (C.start i - C.startError i) +
          2 * B.allowance (.inr (.inl i))) / HeldPool.rise E.mind.activity.ν H)) /
      (E.mind.activity.g +
        (α - Real.exp (-E.mind.activity.ν * H) * (C.start i - C.startError i) +
          2 * B.allowance (.inr (.inl i))) / HeldPool.rise E.mind.activity.ν H) -
      ∑ j ∈ Finset.univ.erase i, supportUpper C 0 j) :
    1 / 2 < E.ground.μ.real {ω | α ≤ (E.supportHistory ω).x H i} := by
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  have hh := (HeldPool.rise_bounds E.mind.activity.ν_pos (show 0 < (H : ℝ) from hH0)).1
  have hθ := add_pos E.mind.activity.g_pos (div_pos hr hh)
  have hraw := (floor_cut_iff E.mind.activity.σ_pos (le_max_right _ _)
    (Finset.sum_nonneg (fun j _ ↦ le_max_right _ _)) hh hr hθ).1.mpr floor
  change _ < HeldPool.rise E.mind.activity.ν H * targetLower C 0 i at hraw
  obtain ⟨good,hm,hp,hg⟩ := monotone_event C hH
  have hmass := measureReal_mono (μ := E.ground.μ) (s₁ := good)
    (s₂ := {ω | α ≤ (E.supportHistory ω).x H i}) (fun ω hω ↦ by
      have hlo := (hg ω hω H ⟨H.coe_nonneg,le_rfl⟩ i).1
      rw [(one_cell_envelopes C one i).1] at hlo
      have hle := (le_max_left _ _).trans hlo
      change α ≤ (E.supportHistory ω).x H i
      linarith)
  linarith

/-- RM1.5's negative floor region, with the strict upper-envelope
test, applied on the same actual run and the same computed failure bill. -/
theorem negative_floor_majority (C : LoadComparison B) (hH : H ≤ E.horizon)
    (one : C.cells = 1) (hH0 : 0 < H) (i : Fin N) (α : ℝ)
    (failure : B.errorProbability < 1 / 2)
    (hr : 0 < α - Real.exp (-E.mind.activity.ν * H) * (C.start i + C.startError i) -
      2 * B.allowance (.inr (.inl i)))
    (floor : supportUpper C 0 i *
      (1 - (E.mind.activity.g +
        (α - Real.exp (-E.mind.activity.ν * H) * (C.start i + C.startError i) -
          2 * B.allowance (.inr (.inl i))) / HeldPool.rise E.mind.activity.ν H)) /
      (E.mind.activity.g +
        (α - Real.exp (-E.mind.activity.ν * H) * (C.start i + C.startError i) -
          2 * B.allowance (.inr (.inl i))) / HeldPool.rise E.mind.activity.ν H) -
      (∑ j ∈ Finset.univ.erase i, supportLower C 0 j) < E.mind.activity.σ) :
    E.ground.μ.real {ω | α ≤ (E.supportHistory ω).x H i} < 1 / 2 := by
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  have hh := (HeldPool.rise_bounds E.mind.activity.ν_pos (show 0 < (H : ℝ) from hH0)).1
  have hθ := add_pos E.mind.activity.g_pos (div_pos hr hh)
  have hraw := (floor_cut_iff E.mind.activity.σ_pos (le_max_right _ _)
    (Finset.sum_nonneg (fun j _ ↦ le_max_right _ _)) hh hr hθ).2.mpr floor
  change HeldPool.rise E.mind.activity.ν H * targetUpper C 0 i < _ at hraw
  obtain ⟨good,hm,hp,hg⟩ := monotone_event C hH
  have hsub : {ω | α ≤ (E.supportHistory ω).x H i} ⊆ goodᶜ := by
    intro ω ha hω
    have hhi := (hg ω hω H ⟨H.coe_nonneg,le_rfl⟩ i).2
    rw [(one_cell_envelopes C one i).2] at hhi
    change α ≤ (E.supportHistory ω).x H i at ha
    linarith
  have hmass := measureReal_mono (μ := E.ground.μ) hsub
  have hc := probReal_add_probReal_compl (μ := E.ground.μ) hm
  linarith

/-- The first-window coefficient certificate gives the utility
instrument's majority convention whenever its actual failure is below half. -/
theorem utility_majority (C : LoadComparison B) (R : OutputComparison C)
    (hH : H ≤ E.horizon) (w : Fin N) {L U : ℝ}
    (hL : 0 ≤ L) (hLU : L ≤ U) (hU : U ≤ H) (hw : E.mind.reads.outputs w = true)
    (before : ∀ t ∈ Ico (0 : ℝ) L, ∀ j, E.mind.reads.outputs j = true →
      R.score t j + R.error t j < E.mind.reads.actionBar)
    (qualifies : E.mind.reads.actionBar ≤ R.score U w - R.error U w)
    (dominates : ∀ t ∈ Icc L U, ∀ j, j ≠ w → E.mind.reads.outputs j = true →
      R.score t j + R.error t j < R.score t w - R.error t w)
    (failure : B.errorProbability < 1 / 2) : MajorityUtility E H w := by
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  have hp := R.first_probability hH w hL hLU hU hw before qualifies dominates
  have hsub : {ω | ∃ t ∈ Icc L U, E.supportRecord H false 0 ω = (t, Sum.inl w)} ⊆
      {ω | firstMark (fun k ↦ E.supportRecord H false k ω) = some w} := by
    rintro ω ⟨t,_,he⟩
    simp only [Set.mem_ofPred_eq,firstMark,he,Sum.elim_inl]
  unfold MajorityUtility
  rw [firstLaw_actual]
  exact event_majority hp hsub failure

/-- At zero bar every actual activity is aware, so precisely an all-one
annotation can pass. No noise event or positive margin is needed. -/
theorem zero_bar_majority (E : StateExperiment Ω N n T Λ J) (t : ℝ) (i : Fin N) :
    E.ground.μ.real {ω | 0 ≤ (E.supportHistory ω).x t i} = 1 := by
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  have he : {ω | 0 ≤ (E.supportHistory ω).x t i} = univ := by
    ext ω
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact ((E.supportHistory ω).realPath t).property.1 i
  rw [he, probReal_univ]

/-- The accuracy and inaccuracy margin step shared by the original and
refined comparisons. The finite linear error comes from the same activity
event; no additional failure probability is paid. -/
theorem contrast_tolerance_of_error {actual ref bill p ε : ℝ}
    (hb : |actual - ref| ≤ bill) :
    (|ref - p| + bill ≤ ε → |actual - p| ≤ ε) ∧
    (ε < |ref - p| - bill → ε < |actual - p|) := by
  constructor
  · intro h
    have ht := abs_sub_le actual ref p
    linarith
  · intro h
    have ht := abs_sub_le ref actual p
    rw [abs_sub_comm] at hb
    linarith

/-- A finite declared linear read carried through any computed activity
allowance, including every refinement pass. The same realization and all
its selected times are retained. -/
theorem contrast_of_enclosure {A : Type*} [Fintype A]
    (C : LoadComparison B) (d : ℕ → Fin N → ℝ) (χ : ℝ) (hχ : 0 < χ)
    (label : A → Fin N) (time γ : A → ℝ)
    (htime : ∀ a, time a ∈ Icc (0 : ℝ) H) {ω : Ω}
    (he : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |(E.supportHistory ω).x t i - C.reference i t| ≤ C.refinedError d i t) :
    |(∑ a, γ a * ((E.supportHistory ω).x (time a) (label a) / χ)) -
      ∑ a, γ a * (C.reference (label a) (time a) / χ)| ≤
      ∑ a, |γ a| * (C.refinedError d (label a) (time a) / χ) := by
  apply finite_contrast_error
  intro a
  exact Judgment.read_of_enclosure hχ (he (time a) (htime a) (label a))

/-- The probability-tolerance test for a finite linear read. Unit
coefficients give atom sums; a named port with coefficient one and its members
with coefficient minus one gives the named-union test against zero. All
coefficients, times, units and the comparison are declared before the read. -/
theorem contrast_tolerance {A : Type*} [Fintype A]
    (C : LoadComparison B) (hH : H ≤ E.horizon) (χ : ℝ) (hχ : 0 < χ)
    (label : A → Fin N) (time γ : A → ℝ)
    (htime : ∀ a, time a ∈ Icc (0 : ℝ) H) (p ε : ℝ) :
    let ref := ∑ a, γ a * (C.reference (label a) (time a) / χ)
    let bill := ∑ a, |γ a| * (C.activityError (label a) (time a) / χ)
    let actual := fun ω ↦ ∑ a, γ a * ((E.supportHistory ω).x (time a) (label a) / χ)
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, (|ref - p| + bill ≤ ε → |actual ω - p| ≤ ε) ∧
        (ε < |ref - p| - bill → ε < |actual ω - p|) := by
  dsimp only
  obtain ⟨good,hm,hp,he⟩ := Judgment.contrast_own_floor B C hH χ hχ label time γ htime
  exact ⟨good,hm,hp,fun ω hω ↦ contrast_tolerance_of_error (he ω hω).1⟩

/-- A later native release has the same utility majority consequence.
The explicit clock bounds and coefficient tests are those of the existing
release certificate; no reset or selected-mark law is assumed. -/
theorem release_majority (C : LoadComparison B) (R : OutputComparison C)
    (hH : H ≤ E.horizon) (k : ℕ) (w : Fin N)
    {dmin dmax L U : ℝ} (hd : 0 ≤ dmin) (hL : 0 ≤ L) (hLU : L ≤ U)
    (hdU : dmax ≤ U) (hU : U ≤ H)
    (release : ∀ ω ∈ B.stream,
      ((E.supportHistory ω).native H false).release k ∈ Icc dmin dmax)
    (hw : E.mind.reads.outputs w = true)
    (before : ∀ t ∈ Ico dmin L, ∀ j, E.mind.reads.outputs j = true →
      R.score t j + R.error t j < E.mind.reads.actionBar)
    (qualifies : E.mind.reads.actionBar ≤ R.score U w - R.error U w)
    (dominates : ∀ t ∈ Icc L U, ∀ j, j ≠ w → E.mind.reads.outputs j = true →
      R.score t j + R.error t j < R.score t w - R.error t w)
    (failure : B.errorProbability < 1 / 2) :
    1 / 2 < E.ground.μ.real
      {ω | ∃ t ∈ Icc L U, E.supportRecord H false k ω = (t, Sum.inl w)} := by
  have hp := R.release_probability hH k w hd hL hLU hdU hU release hw
    before qualifies dominates
  linarith

end
end MindFormal.A640Standards.ReadObject
