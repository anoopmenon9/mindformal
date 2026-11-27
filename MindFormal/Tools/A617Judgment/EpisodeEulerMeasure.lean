import MindFormal.Tools.A617Judgment.EpisodeMarkedStep
set_option linter.style.header false

/-! Finite Euler compensation is the difference of two actual finite
measure integrals. This identity is pathwise. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open MeasureTheory ProbabilityTheory Set Finset
open LevyStochCalc.Poisson LevyStochCalc.Poisson.Compensated
open scoped ENNReal BigOperators

namespace Euler
variable {M : Type*} [MeasurableSpace M]

def past (t : ℝ) : Set (ℝ × M) := Iic t ×ˢ univ

theorem ioc_min_inter (a b t : ℝ) : Ioc (min a t) (min b t) = Ioc a b ∩ Iic t := by
  ext x
  simp only [Set.mem_Ioc,Set.mem_inter_iff,Set.mem_Iic,min_lt_iff,le_min_iff]
  constructor
  · rintro ⟨hax,hxb,hxt⟩
    exact ⟨⟨hax.resolve_right (not_lt.mpr hxt),hxb⟩,hxt⟩
  · rintro ⟨⟨hax,hxb⟩,hxt⟩
    exact ⟨Or.inl hax,hxb,hxt⟩

instance reference_past_finite (ν : Measure M) [IsFiniteMeasure ν] (t : ℝ) :
    IsFiniteMeasure ((referenceIntensity ν).restrict (past t)) := by
  constructor
  have he : Iic t ∩ Ici (0 : ℝ) = Icc 0 t := by ext x; simp [and_comm]
  rw [Measure.restrict_apply_univ,past,referenceIntensity,Measure.prod_prod,
    Measure.restrict_apply measurableSet_Iic,he,Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν univ)

variable {Ω : Type*} [MeasurableSpace Ω] [Fintype M] [MeasurableSingletonClass M]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure M} [IsFiniteMeasure ν]

omit [Fintype M] in
theorem piece_timeRect (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (ψ : M → Ω → ℝ → ℝ)
    (b : ℝ) (hb : ∀ m ω t, |ψ m ω t| ≤ b)
    (ha : ∀ m t, Measurable[ℱ t] (fun ω ↦ ψ m ω t))
    {H : ℝ} (hH : 0 < H) {n : ℕ} (hn : 0 < n) (m : M) (i : Fin n) (t : ℝ) :
    (piece (ν := ν) ℱ ψ b hb ha hH hn m).timeRect i t =
      (Clock.bin H n i ×ˢ {m}) ∩ past t := by
  simp only [SimplePredictable.timeRect,piece,ioc_min_inter,past,Set.prod_inter_prod,
    Set.inter_univ]
  congr 1
  simp only [Clock.bin,partition,Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one]

theorem integral_eq_measure_integrals (N : PoissonRandomMeasure P ν)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (ψ : M → Ω → ℝ → ℝ)
    (b : ℝ) (hb : ∀ m ω t, |ψ m ω t| ≤ b)
    (ha : ∀ m t, Measurable[ℱ t] (fun ω ↦ ψ m ω t))
    {H : ℝ} (hH : 0 < H) {n : ℕ} (hn : 0 < n) (t : ℝ) (ω : Ω)
    [IsFiniteMeasure ((N.N ω).restrict (past t))] :
    integral N ℱ ψ b hb ha hH hn t ω =
      (∫ z, Clock.markedStep (fun m ↦ ψ m ω) H n z ∂(N.N ω).restrict (past t))-
      ∫ z, Clock.markedStep (fun m ↦ ψ m ω) H n z
        ∂(referenceIntensity ν).restrict (past t) := by
  rw [Clock.integral_markedStep,Clock.integral_markedStep]
  rw [← Finset.sum_sub_distrib]
  unfold integral simpleIntegral
  apply Finset.sum_congr rfl
  intro m _
  change (∑ i : Fin n, ψ m ω (partition H n i.castSucc) *
    N.compensated ((piece ℱ ψ b hb ha hH hn m).timeRect i t) ω) = _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [piece_timeRect ℱ ψ b hb ha hH hn m i t]
  have hm : MeasurableSet (Clock.bin H n i ×ˢ {m}) :=
    measurableSet_Ioc.prod (measurableSet_singleton m)
  rw [Measure.restrict_apply hm,Measure.restrict_apply hm]
  unfold PoissonRandomMeasure.compensated
  ring

end Euler
end
end MindFormal.A617Judgment.Episodes
