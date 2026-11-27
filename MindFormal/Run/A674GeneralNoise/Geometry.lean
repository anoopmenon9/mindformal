import MindFormal.Run.A674GeneralNoise.Continuation
import MindFormal.Tools.GroupsWorld.SemimartingaleVariation

set_option linter.style.header false

namespace MindFormal.A674GeneralNoise
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Filter
open scoped NNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E F : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The covariance of any pair of original stopped innovations, across
members or compared continuations, is their actual common-source row product.
In particular it is not replaced by a diagonal or independent product. -/
theorem original_covariation [Finite J] (k : ℕ) (a b : A)
    (i : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (j : CoordinateIndex (Fin (N b)) (n b) (V b) (Λ b)) (t : ℝ≥0) :
    TendstoInMeasure μ (fun q ↦ StochasticCalculus.quadraticCovariationApprox
      (rowCont hB k ((E.equations.window k).rows a i))
      (rowCont hB k ((F.equations.window k).rows b j)) t q) atTop
      (rowCovPath ((E.equations.window k).rows a i) ((F.equations.window k).rows b j) t) :=
  rowCont_covariation_tendsto hB k _ _ t

theorem original_covariance_density [Fintype J] (k : ℕ) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 (k : ℝ≥0))), ∀ a b i j,
      rowCovDensity ((E.equations.window k).rows a i) ((F.equations.window k).rows b j) (t, ω) =
        if t ≤ (E.equations.window k).time ω ∧ t ≤ (F.equations.window k).time ω then
          ∑ s : J, (E.observed.member a).amplitude
            (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) i s *
            (F.observed.member b).amplitude
              (F.observed.path b t ω, F.observed.input t ω b, F.observed.rawMode t ω b) j s
        else 0 := by
  filter_upwards [GivenCompleteHistory.original_loading E k,
    GivenCompleteHistory.original_loading F k] with ω he hf
  filter_upwards [he, hf] with t he hf a b i j
  simp only [rowCovDensity, tsum_fintype]
  simp_rw [he a i, hf b j]
  by_cases hE : t ≤ (E.equations.window k).time ω <;>
    by_cases hF : t ≤ (F.equations.window k).time ω <;> simp [hE, hF]

/-- The original normal push acts only at activity's zero floor. Both
writers retain signed unbounded coordinates, and no upper regulator enters. -/
theorem floor_only_push (h : FloorOnly E) : ∀ᵐ ω ∂μ, ∀ a t,
    (∀ i j, E.observed.push a t ω (.inl (i, j)) = 0) ∧
    (∀ i b v, E.observed.push a t ω (.inr (.inr (.inl (i, b, v)))) = 0) ∧
    (∀ i l, E.observed.push a t ω (.inr (.inr (.inr (i, l)))) = 0) ∧
    (∀ i, E.observed.push a t ω (.inr (.inl i)) =
      E.normal.lower a t ω (.inr (.inl i))) := by
  filter_upwards [E.normal.net, E.normal.lower_absent, E.normal.upper_absent,
    E.normal.trace_zero] with ω hn hl hu ht a t
  have hu' (c) : E.normal.upper a t ω c = 0 := hu a c (h.upper a c) t
  refine ⟨?_, ?_, ht a t, ?_⟩
  · intro i j
    have hh := congrFun (hn a t) (.inl (i, j))
    simpa only [Pi.sub_apply, hl a _ (h.links a i j) t, hu', sub_self] using hh
  · intro i b v
    have hh := congrFun (hn a t) (.inr (.inr (.inl (i, b, v))))
    simpa only [Pi.sub_apply, hl a _ (h.values a i b v) t, hu', sub_self] using hh
  · intro i
    have hh := congrFun (hn a t) (.inr (.inl i))
    simpa only [Pi.sub_apply, hu', sub_zero] using hh

end
end MindFormal.A674GeneralNoise
