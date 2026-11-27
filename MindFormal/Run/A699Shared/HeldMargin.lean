import MindFormal.Run.A699Shared.NativeHeld
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology GroupsWorld GivenCompleteHistory
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

/-- The actual positive-target branch converts target distance to the
complete normalized awareness margin, with every pool term retained. -/
theorem positive_target_margin {C : Type*} [Fintype C]
    (σ g α : ℝ) (J : C → ℝ) (i : C) (hP : 0 < pool σ J)
    (hT : 0 < normalizedTarget σ g J i) :
    normalizedTarget σ g J i - α = (J i - (g + α) * pool σ J) / pool σ J := by
  have hp : 0 < J i / pool σ J - g := by
    simpa only [normalizedTarget, lt_max_iff, lt_self_iff_false, or_false] using hT
  rw [normalizedTarget, max_eq_left hp.le]
  field_simp
  ring

/-- CC2.2 in the displayed normalized input margin. The scalar law is
constructed on an original Brownian source; inverse levels are restricted
to its attained physical range. Each read uses its own complete positive
pool. Thus the formula also covers comparisons whose pools vary. -/
theorem held_margin_interval {Ω C : Type*} [mΩ : MeasurableSpace Ω] [Fintype C]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : Unit → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    {H : ℝ≥0} (hH : 0 < H) {start α : ℝ} (hs : 0 ≤ start) (ha : start < α)
    (σ g : ℝ) (J : C → ℝ) (i : C) (hP : 0 < pool σ J)
    (hT : 0 < normalizedTarget σ g J i) :
    let F := heldPassage hB ν G H start α
    let D := Ico (0 : ℝ) (1 - g)
    ∀ p q : F '' D,
      ((p : ℝ) < F (normalizedTarget σ g J i) ∧ F (normalizedTarget σ g J i) < q) ↔
        attainedInverse F D p - α < (J i - (g + α) * pool σ J) / pool σ J ∧
        (J i - (g + α) * pool σ J) / pool σ J < attainedInverse F D q - α := by
  intro F D p q
  rw [← positive_target_margin σ g α J i hP hT]
  exact attainedInverse_interval (heldPassage_strictMono hB hν hG hH hs ha) D p q _ α

/-- At a held positive pool, interval width in unnormalized margin units
is the pool times the target width. The zero-target branch has one
passage value, irrespective of how far the unclipped share is below g. -/
theorem held_margin_width_and_zero {Ω C : Type*} [mΩ : MeasurableSpace Ω] [Fintype C]
    {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (G : ℝ) (H : ℝ≥0) (start α : ℝ)
    (σ g : ℝ) (J : C → ℝ) (i : C) :
    (∀ lo hi, pool σ J * (hi - α) - pool σ J * (lo - α) = pool σ J * (hi - lo)) ∧
    (J i / pool σ J ≤ g → heldPassage hB ν G H start α (normalizedTarget σ g J i) =
      heldPassage hB ν G H start α 0) := by
  refine ⟨fun lo hi ↦ by ring, fun h ↦ ?_⟩
  rw [normalizedTarget, max_eq_right (sub_nonpos.mpr h)]

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Native evaluation of the CC2 margin and physical target interval.
The support is E's literal complete transformed input, including all
relations, values, traces, delivered input and the native focus state. -/
theorem native_target_margin (a : A) (i : Fin (N a)) (t : ℝ≥0) (ω : Ω) (α : ℝ) :
    let J := support E.observed a t ω
    let P := pool (E.observed.member a).activity.σ J
    let g := (E.observed.member a).activity.g
    0 < P ∧ target E.observed a t ω i ∈ Ico (0 : ℝ) (1 - g) ∧
      (0 < target E.observed a t ω i → target E.observed a t ω i - α =
        (J i - (g + α) * P) / P) := by
  intro J P g
  have hp : 0 < P := pool_pos _ _ (E.observed.member a).activity.σ_pos
    (fun _ ↦ (E.observed.member a).transform.nonneg _)
  refine ⟨hp, ?_, fun ht ↦ positive_target_margin _ _ α J i hp ht⟩
  exact assembledTarget_bounds (E.observed.member a).drift _ _ _ i

end
end MindFormal.A699Shared
