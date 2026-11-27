import MindFormal.Tools.A617Settling.ConstantAverages
import Mathlib.Probability.Kernel.CondDistrib
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Disintegration over the empirical determining coordinates constructs
ergodic probabilities; ergodicity is proved, never supplied as a premise. -/
namespace MindFormal.A617Settling.ErgodicComponents
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
attribute [local instance] Classical.propDecidable Classical.decEq
variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
variable {μ : Measure S} [IsProbabilityMeasure μ]

def factor (T : S → S) (x : S) : Finset ℕ → ℝ := fun F ↦ upper T (test S F) x

omit [Nonempty S] in
theorem factor_measurable {T : S → S} (hT : Measurable T) : Measurable (factor T) :=
  Measurable.of_eval fun F ↦ upper_measurable hT (test_measurable S F)

omit [Nonempty S] in
theorem factor_invariant (T : S → S) : factor T ∘ T = factor T := by
  funext x F
  exact congrFun (upper_invariant T (test S F) zero_le_one (test_bound S F)) x

theorem conditional_invariant {Q : Type*} [MeasurableSpace Q] {q : S → Q}
    {T : S → S} (hT : MeasurePreserving T μ μ) (hq : Measurable q) (hi : q ∘ T = q) :
    ∀ᵐ y ∂μ.map q, MeasurePreserving T (condDistrib id q μ y) (condDistrib id q μ y) := by
  have he : condDistrib T q μ = condDistrib id q μ := by
    rw [condDistrib, condDistrib]
    congr 1
    calc
      μ.map (fun x ↦ (q x, T x)) = μ.map (fun x ↦ (q (T x), T x)) := by
        congr 1
        funext x
        rw [show q (T x) = q x from congrFun hi x]
      _ = (μ.map T).map (fun x ↦ (q x, x)) :=
        (Measure.map_map (hq.prodMk measurable_id) hT.measurable).symm
      _ = _ := by rw [hT.map_eq]; rfl
  have hc := condDistrib_comp (μ := μ) (X := q) (Y := id)
    hq.aemeasurable measurable_id.aemeasurable hT.measurable
  change condDistrib T q μ =ᵐ[μ.map q] (condDistrib id q μ).map T at hc
  rw [he] at hc
  filter_upwards [hc] with y hy
  refine ⟨hT.measurable, ?_⟩
  rw [Kernel.map_apply _ hT.measurable] at hy
  exact hy.symm

theorem conditional_factor {Q : Type*} [MeasurableSpace Q] [StandardBorelSpace Q]
    [Nonempty Q] {q : S → Q} (hq : Measurable q) :
    ∀ᵐ y ∂μ.map q, ∀ᵐ x ∂condDistrib id q μ y, q x = y := by
  have h1 := condDistrib_comp (μ := μ) (X := q) (Y := id)
    hq.aemeasurable measurable_id.aemeasurable hq
  have h2 := condDistrib_self (μ := μ) hq.aemeasurable
  change condDistrib q q μ =ᵐ[μ.map q] (condDistrib id q μ).map q at h1
  filter_upwards [h1, h2] with y hy1 hy2
  have he : (condDistrib id q μ y).map q = Measure.dirac y := by
    rw [← Kernel.map_apply _ hq, ← hy1, hy2]
    rfl
  apply ae_of_ae_map (μ := condDistrib id q μ y) (p := fun z : Q ↦ z = y) hq.aemeasurable
  rw [he]
  exact (ae_dirac_iff (measurableSet_singleton y)).mpr rfl

theorem ergodic_conditionals {T : S → S} (hT : MeasurePreserving T μ μ) :
    ∀ᵐ y ∂μ.map (factor T), Ergodic T (condDistrib id (factor T) μ y) := by
  have hq := factor_measurable hT.measurable
  filter_upwards [conditional_invariant hT hq (factor_invariant T), conditional_factor hq]
    with y hy hxy
  apply ergodic_of_constant_tests hy y
  intro F
  exact hxy.mono fun x hx ↦ congrFun hx F

theorem component_mixture {T : S → S} (hT : Measurable T) :
    condDistrib id (factor T) μ ∘ₘ μ.map (factor T) = μ := by
  simpa only [Measure.map_id] using condDistrib_comp_map
    (factor_measurable hT).aemeasurable measurable_id.aemeasurable

/-- The selected law is explicitly a member of the constructed disintegration. -/
theorem exists_ergodic_component_index {T : S → S} (hT : MeasurePreserving T μ μ)
    {p : S → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∃ y, Ergodic T (condDistrib id (factor T) μ y) ∧
      ∀ᵐ x ∂condDistrib id (factor T) μ y, p x := by
  have hm := component_mixture (μ := μ) hT.measurable
  have hh : ∀ᵐ y ∂μ.map (factor T), ∀ᵐ x ∂condDistrib id (factor T) μ y, p x := by
    apply Measure.ae_ae_of_ae_comp
    rwa [hm]
  have : IsProbabilityMeasure (μ.map (factor T)) := inferInstance
  exact ((ergodic_conditionals hT).and hh).exists

/-- Transfers any almost-sure native continuation property to an actual
constructed ergodic component, with no assumed ergodicity premise. -/
theorem exists_ergodic_component {T : S → S} (hT : MeasurePreserving T μ μ)
    {p : S → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∃ ρ : ProbabilityMeasure S, Ergodic T (ρ : Measure S) ∧ ∀ᵐ x ∂(ρ : Measure S), p x := by
  obtain ⟨y, hy, hp'⟩ := exists_ergodic_component_index hT hp
  exact ⟨⟨condDistrib id (factor T) μ y, inferInstance⟩, hy, hp'⟩

end
end MindFormal.A617Settling.ErgodicComponents
