import MindTag
import MindFormal.Run.CompanionObservation.PairedRelations

set_option linter.style.header false

namespace MindFormal.CompanionObservation
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] {H : ℝ≥0} {ε c c' : ℝ}

/-- 07.12.1: an admitted pair's original finite Brownian rows have the
printed additive relation calibration epsilon and cross-correlation c;
their actual writer terms are continuous and of finite variation. On a
positive interval with epsilon positive, the measurable paired path
covariation sums converge in probability to epsilon^2*c*H, and that limit
identifies c uniquely. Neither a bracket nor a limiting event is supplied. -/
@[clause "07.12" 1]
theorem result_07_12_1 (P : NativeRelationPair Ω N n T Λ J H ε c)
    (hε : 0 < ε) (hH : 0 < H) :
    TendstoInMeasure P.law (pathCovariation H) atTop (fun _ ↦ ε ^ 2 * c * H) ∧
    ∀ d : ℝ, TendstoInMeasure P.law (pathCovariation H) atTop
      (fun _ ↦ ε ^ 2 * d * H) → d = c := by
  refine ⟨P.law_covariation, ?_⟩
  intro d hd
  obtain ⟨p, hp⟩ := (tendstoInMeasure_ae_unique P.law_covariation hd).exists
  have hf : ε ^ 2 * (H : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hε.ne') (ne_of_gt (show (0 : ℝ) < H from hH))
  apply mul_left_cancel₀ hf
  calc
    (ε ^ 2 * H) * d = ε ^ 2 * d * H := by ring
    _ = ε ^ 2 * c * H := hp.symm
    _ = (ε ^ 2 * H) * c := by ring

/-- 07.12.2: two calibrated admitted native pairs at the same positive
amplitude and horizon but distinct correlations have actual joint
relation-path total variation one. A common deterministic subsequence of
partition sums constructs a measurable separating event of probabilities
one and zero. Original sources, full writers, causal worlds and both native
clocks remain in each run; finite-variation terms need no variation moments. -/
@[clause "07.12" 2]
theorem result_07_12_2 (P : NativeRelationPair Ω N n T Λ J H ε c)
    (Q : NativeRelationPair Ω N n T Λ J H ε c')
    (hε : 0 < ε) (hH : 0 < H) (hcc : c ≠ c') :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      MeasurableSet {p | Tendsto (fun n ↦ pathCovariation H (ns n) p) atTop
        (𝓝 (ε ^ 2 * c * H))} ∧
      P.law {p | Tendsto (fun n ↦ pathCovariation H (ns n) p) atTop
        (𝓝 (ε ^ 2 * c * H))} = 1 ∧
      Q.law {p | Tendsto (fun n ↦ pathCovariation H (ns n) p) atTop
        (𝓝 (ε ^ 2 * c * H))} = 0 ∧ recordTV P.law Q.law = 1 := by
  apply distinct_statistic_limits P.law Q.law (pathCovariation H)
    (measurable_pathCovariation H) _ _ ?_ P.law_covariation Q.law_covariation
  intro he
  apply hcc
  have hf : ε ^ 2 * (H : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hε.ne') (ne_of_gt (show (0 : ℝ) < H from hH))
  apply mul_left_cancel₀ hf
  calc
    (ε ^ 2 * H) * c = ε ^ 2 * c * H := by ring
    _ = ε ^ 2 * c' * H := he
    _ = (ε ^ 2 * H) * c' := by ring

end
end MindFormal.CompanionObservation
