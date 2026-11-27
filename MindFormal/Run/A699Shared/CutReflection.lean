import MindFormal.Run.A699Shared.NativeCutEquation
import MindFormal.Run.A674GeneralNoise.Geometry
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The actual increment of the lower normal regulator after a cut. -/
def cutLower (τ : Ω → ℝ≥0) (a : A) (t : ℝ≥0) (ω : Ω) :=
  E.normal.lower a (τ ω + t) ω - E.normal.lower a (τ ω) ω

omit [Countable J] in
theorem cutLower_zero (τ : Ω → ℝ≥0) (a : A) (ω : Ω) :
    cutLower E τ a 0 ω = 0 := by simp [cutLower]

omit [Countable J] in
theorem cutLower_continuous (τ : Ω → ℝ≥0) (a : A) (ω : Ω) :
    Continuous (fun t ↦ cutLower E τ a t ω) :=
  ((E.normal.lower_continuous a ω).comp (continuous_const.add continuous_id)).sub
    continuous_const

omit [Countable J] in
theorem cutLower_monotone (τ : Ω → ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ a c, Monotone (fun t ↦ cutLower E τ a t ω c) := by
  filter_upwards [E.normal.lower_monotone] with ω hm a c s t hst
  exact sub_le_sub_right (hm a c (add_le_add le_rfl hst)) _

omit [Countable J] in
/-- The full entering physical state is measurable at the actual stopping
sigma-field. No all-time input code is included in this information. -/
theorem cut_state_measurable {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (a : A) :
    Measurable[hτ.measurableSpace] (fun ω ↦ E.observed.path a (τ ω) ω) := by
  have hprog := (E.observed.adapted a).isStronglyProgressive_of_continuous
    (E.observed.continuous a)
  exact measurable_stoppedValue hprog hτ

omit [Countable J] in
/-- With the source's ordinary activity floor, the cut push is zero on
every relation, value and trace coordinate. Its activity component is the
continuous increasing lower-regulator increment and is flat whenever the
shifted activity stays positive. All signs and uncapped coordinates are
preserved. This is a pathwise reflection transport; it does not assert a
conditional kernel or an independent future world. -/
theorem native_cut_floor (hf : A674GeneralNoise.FloorOnly E) (τ : Ω → ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ a,
      (∀ t i j, (E.observed.push a (τ ω + t) ω - E.observed.push a (τ ω) ω)
        (.inl (i, j)) = 0) ∧
      (∀ t i b v, (E.observed.push a (τ ω + t) ω - E.observed.push a (τ ω) ω)
        (.inr (.inr (.inl (i, b, v)))) = 0) ∧
      (∀ t i l, (E.observed.push a (τ ω + t) ω - E.observed.push a (τ ω) ω)
        (.inr (.inr (.inr (i, l)))) = 0) ∧
      (∀ t i, (E.observed.push a (τ ω + t) ω - E.observed.push a (τ ω) ω)
        (.inr (.inl i)) = cutLower E τ a t ω (.inr (.inl i))) ∧
      (∀ i s t, s ≤ t →
        (∀ v ∈ Icc s t, 0 < E.observed.path a (τ ω + v) ω (.inr (.inl i))) →
        cutLower E τ a s ω (.inr (.inl i)) = cutLower E τ a t ω (.inr (.inl i))) := by
  filter_upwards [A674GeneralNoise.floor_only_push E hf, E.normal.lower_support]
    with ω hp hs a
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t i j
    simp only [Pi.sub_apply, (hp a (τ ω + t)).1, (hp a (τ ω)).1, sub_self]
  · intro t i b v
    simp only [Pi.sub_apply, (hp a (τ ω + t)).2.1, (hp a (τ ω)).2.1, sub_self]
  · intro t i l
    simp only [Pi.sub_apply, (hp a (τ ω + t)).2.2.1, (hp a (τ ω)).2.2.1, sub_self]
  · intro t i
    simp only [Pi.sub_apply, cutLower, (hp a (τ ω + t)).2.2.2, (hp a (τ ω)).2.2.2]
  · intro i s t hst hpos
    have he := hs a (.inr (.inl i)) 0 (hf.activity a i)
      (τ ω + s) (τ ω + t) (add_le_add le_rfl hst) (by
        intro v hv
        have hvτ : τ ω ≤ v := le_self_add.trans hv.1
        have hvst : v - τ ω ∈ Icc s t := by
          constructor
          · exact (le_tsub_iff_right hvτ).mpr (by simpa only [add_comm] using hv.1)
          · exact (tsub_le_iff_right).mpr (by simpa only [add_comm] using hv.2)
        simpa only [add_tsub_cancel_of_le hvτ] using hpos (v - τ ω) hvst)
    exact congrArg (fun x ↦ x - E.normal.lower a (τ ω) ω (.inr (.inl i))) he

end
end MindFormal.A699Shared
