import MindFormal.Run.NativeExpectationRepair.History
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.NativeExpectationRepair
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal BigOperators
open ItoFiltration GroupsWorld

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

structure DriftRegime (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) : Prop where
  positive : 0 < t
  initial : Integrable (fun ω ↦ state E a ω 0 c) μ
  jointDrift : Integrable (fun p : Ω × ℝ ↦ drift E a p.1 p.2.toNNReal c)
    (μ.prod (volume.restrict (Ioc 0 t)))
  push : Integrable (fun ω ↦ E.observed.push a t ω c) μ
  meanOwn : MeanInnovation E a t c
  stationary : IdentDistrib (fun ω ↦ state E a ω t c) (fun ω ↦ state E a ω 0 c) μ μ
  stationaryDrift : ∀ s ∈ Ioc (0:ℝ) t,
    IdentDistrib (fun ω ↦ drift E a ω s.toNNReal c) (fun ω ↦ drift E a ω 0 c) μ μ

/-- The regulator rate is retained in every coordinate. For the ordinary
unbounded II/III route its writer coordinates vanish; a reflected range
cannot silently be used as that unbounded route. -/
theorem drift_balance (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (H : DriftRegime E a t c) :
    (∫ ω, drift E a ω 0 c ∂μ) + (∫ ω, E.observed.push a t ω c ∂μ)/t = 0 := by
  let d := fun (ω : Ω) (s : ℝ) ↦ drift E a ω s.toNNReal c
  have hi : Integrable (fun ω ↦ ∫ s in (0:ℝ)..(t:ℝ), d ω s) μ := by
    simpa only [intervalIntegral.integral_of_le t.coe_nonneg] using
      H.jointDrift.integral_prod_left
  have hacc : accumulated E a t c = fun ω ↦
      (∫ s in (0:ℝ)..(t:ℝ), d ω s) + E.observed.push a t ω c := by
    funext ω
    rw [accumulated, setIntegral_Ioc_timeMeasure]
  have hd : Integrable (accumulated E a t c) μ := by rw [hacc]; exact hi.add H.push
  have hh := stationary_integrated E a t c H.initial hd H.meanOwn H.stationary
  rw [hacc, integral_add hi H.push] at hh
  have hswap : (∫ ω, (∫ s in (0:ℝ)..(t:ℝ), d ω s) ∂μ) =
      (t:ℝ) * ∫ ω, drift E a ω 0 c ∂μ := by
    simp_rw [intervalIntegral.integral_of_le t.coe_nonneg]
    rw [integral_integral_swap H.jointDrift]
    calc
      _ = ∫ _s in Ioc (0:ℝ) t, (∫ ω, drift E a ω 0 c ∂μ) :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (H.stationaryDrift s hs).integral_eq
      _ = _ := by simp
  rw [hswap] at hh
  have ht' : (t:ℝ) ≠ 0 := (show (0:ℝ) < t from H.positive).ne'
  have hz : ((∫ ω, drift E a ω 0 c ∂μ) +
      (∫ ω, E.observed.push a t ω c ∂μ)/t) * t = 0 := by
    rw [add_mul, div_mul_cancel₀ _ ht']
    nlinarith [hh]
  exact (mul_eq_zero.mp hz).resolve_right ht'

theorem activity_balance (a : A) (t : ℝ≥0) (i : Fin (N a))
    (H : DriftRegime E a t (.inr (.inl i)))
    (htarget : Integrable (fun ω ↦ target E a ω 0 i) μ) :
    (member E a).activity.ν * ((∫ ω, target E a ω 0 i ∂μ) -
      (∫ ω, mindActivity (state E a ω 0) i ∂μ)) +
      (∫ ω, E.observed.push a t ω (.inr (.inl i)) ∂μ)/t = 0 := by
  have hh := drift_balance E a t (.inr (.inl i)) H
  change (∫ ω, (member E a).activity.ν *
      (target E a ω 0 i-mindActivity (state E a ω 0) i) ∂μ) + _ = 0 at hh
  have hx : Integrable (fun ω ↦ mindActivity (state E a ω 0) i) μ := H.initial
  rw [integral_const_mul, integral_sub htarget hx] at hh
  exact hh

end
end MindFormal.NativeExpectationRepair
