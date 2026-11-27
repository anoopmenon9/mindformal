import MindFormal.Run.NativeExpectationRepair.History
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld NativeExpectationRepair
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The stated stationary moment holds, with no martingale-mean conclusion
hidden in this record. In particular innovation integrability is derived. -/
structure StationaryMoments (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) : Prop where
  positive : 0 < t
  initial : Integrable (fun ω ↦ state E a ω 0 c) μ
  jointDrift : Integrable (fun p : Ω × ℝ ↦ drift E a p.1 p.2.toNNReal c)
    (μ.prod (volume.restrict (Ioc 0 t)))
  push : Integrable (fun ω ↦ E.observed.push a t ω c) μ
  stationary : IdentDistrib (fun ω ↦ state E a ω t c) (fun ω ↦ state E a ω 0 c) μ μ
  stationaryDrift : ∀ s ∈ Ioc (0 : ℝ) t,
    IdentDistrib (fun ω ↦ drift E a ω s.toNNReal c) (fun ω ↦ drift E a ω 0 c) μ μ

/-- A611's corrected mean balance. The actual original innovation is retained;
localization and stationary state moments are not used to assert zero mean. -/
theorem stationary_balance (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (H : StationaryMoments E a t c) :
    Integrable (innovation E a t c) μ ∧
    (∫ ω, drift E a ω 0 c ∂μ) +
      ((∫ ω, E.observed.push a t ω c ∂μ) +
       (∫ ω, innovation E a t c ω ∂μ)) / t = 0 := by
  let d := fun (ω : Ω) (s : ℝ) ↦ drift E a ω s.toNNReal c
  have hi : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), d ω s) μ := by
    simpa only [intervalIntegral.integral_of_le t.coe_nonneg] using
      H.jointDrift.integral_prod_left
  have hacc : accumulated E a t c = fun ω ↦
      (∫ s in (0 : ℝ)..(t : ℝ), d ω s) + E.observed.push a t ω c := by
    funext ω
    rw [accumulated, setIntegral_Ioc_timeMeasure]
  have hd : Integrable (accumulated E a t c) μ := by rw [hacc]; exact hi.add H.push
  have ht : Integrable (fun ω ↦ state E a ω t c) μ :=
    H.stationary.integrable_iff.mpr H.initial
  have hn : Integrable (innovation E a t c) μ := (ht.sub H.initial).sub hd
  have heq := integral_congr_ae (μ := μ) (Eventually.of_forall (timed_equation E a t c))
  rw [integral_add (f := fun ω ↦ state E a ω 0 c + accumulated E a t c ω)
      (g := innovation E a t c) (H.initial.add hd) hn,
    integral_add (f := fun ω ↦ state E a ω 0 c) (g := accumulated E a t c)
      H.initial hd, H.stationary.integral_eq] at heq
  rw [hacc, integral_add hi H.push] at heq
  have hswap : (∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), d ω s) ∂μ) =
      (t : ℝ) * ∫ ω, drift E a ω 0 c ∂μ := by
    simp_rw [intervalIntegral.integral_of_le t.coe_nonneg]
    rw [integral_integral_swap H.jointDrift]
    calc
      _ = ∫ _s in Ioc (0 : ℝ) t, (∫ ω, drift E a ω 0 c ∂μ) :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (H.stationaryDrift s hs).integral_eq
      _ = _ := by simp
  rw [hswap] at heq
  refine ⟨hn, ?_⟩
  have ht' : (t : ℝ) ≠ 0 := (show (0 : ℝ) < t from H.positive).ne'
  apply (mul_eq_zero.mp (show ((∫ ω, drift E a ω 0 c ∂μ) +
      ((∫ ω, E.observed.push a t ω c ∂μ) +
       (∫ ω, innovation E a t c ω ∂μ)) / t) * t = 0 by
    rw [add_mul, div_mul_cancel₀ _ ht']
    linarith)).resolve_right ht'

end
end MindFormal.A617Judgment
