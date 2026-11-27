import MindFormal.Example.A695LearningValue.MeanCurves
import MindTag

set_option linter.style.header false

namespace MindFormal.A695LearningValue.NativeMean
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 13.13.2, (4). The explicitly constructed admitted four-content mind
has both II writers, moving D4/III, positive residue, attention and opponent
action reads, bounded value-sensitive drive, surprise-sensitive gain and
strictly positive independent constant innovations on every physical row.
Only the first two entering activities are exchanged. The entering W/v/r
banks agree, the first native focus and action exchange, and both actual
primary delivery rates stay 1/10. No native mean or moment certificate is
assumed: the derived Brownian envelope gives finite fourth moments and
the original integral equation proves the positive quadratic mean term.
This existential constant-loading example makes no universal solver claim. -/
@[clause "13.13" 2]
theorem result_13_13_2_L698 {noise : ℝ} (hn : 0 < noise) (hn1 : noise ≤ 1)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B) :
    InstanceAdmission (mind noise) ∧
    (∀ c, traceRow c = false →
      0 < (constantNoise noise).matrix c (A630GameLearning.Source.originalSource c)) ∧
    (∀ ω,
      (∀ i j, mindRelation ((native hn B hB false ω).state 0) i j=
        mindRelation ((native hn (oppositeGround B) hB true ω).state 0) i j) ∧
      (∀ i b, v (native hn B hB false ω) i b 0=
        v (native hn (oppositeGround B) hB true ω) i b 0) ∧
      (∀ i, r (native hn B hB false ω) i 0=
        r (native hn (oppositeGround B) hB true ω) i 0) ∧
      x (native hn B hB false ω) 0 0-x (native hn (oppositeGround B) hB true ω) 0 0=1/8) ∧
    (∀ ω c,
      (((native hn B hB false ω).native horizon c).search 0).event=some (0,0) ∧
      (((native hn (oppositeGround B) hB true ω).native horizon c).search 0).event=some (0,1)) ∧
    (∀ᵐ ω ∂B.μ, ∀ t b,
      (native hn B hB false ω).data.reward ((native hn B hB false ω).input t) b=1/10 ∧
      (native hn (oppositeGround B) hB true ω).data.reward
        ((native hn (oppositeGround B) hB true ω).input t) b=1/10) ∧
    (∀ side i b t, t ∈ Icc 0 (horizon : ℝ) →
      Integrable (fun ω ↦ |v (native hn B hB side ω) i b t|^4) B.μ) ∧
    (∀ b,
      Tendsto (fun t ↦
        ((∫ ω,v (native hn B hB false ω) 0 b t ∂B.μ)-
          (∫ ω,v (native hn (oppositeGround B) hB true ω) 0 b t ∂B.μ))/t^2)
        (𝓝[>] (0:ℝ)) (𝓝 (drift.η b/160)) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ),
        (∫ ω,v (native hn (oppositeGround B) hB true ω) 0 b t ∂B.μ) <
          ∫ ω,v (native hn B hB false ω) 0 b t ∂B.μ) := by
  refine ⟨admitted hn,fun c hc ↦ ?_,common_entering_bank hn B hB,?_,?_,?_,?_⟩
  · rw [positive_loading noise c hc]
    exact hn
  · intro ω c
    exact ⟨first_mark hn B hB false c ω horizon horizon.coe_nonneg,
      first_mark hn (oppositeGround B) hB true c ω horizon horizon.coe_nonneg⟩
  · filter_upwards [native_primary hn B hB false,
      native_primary hn (oppositeGround B) hB true] with ω hp hq t b
    exact ⟨hp t b,hq t b⟩
  · exact fun side i b t ht ↦ native_value_fourth_integrable hn hn1 B hB side i b ht
  · exact fun b ↦ ⟨mean_pair_limit hn hn1 B hB b,mean_pair_strict hn hn1 B hB b⟩

end
end MindFormal.A695LearningValue.NativeMean
