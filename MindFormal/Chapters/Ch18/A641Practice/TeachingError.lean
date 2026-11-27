import MindFormal.Run.A641Practice.TeachingError
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set
variable {N n K : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- AS6.4 is an exact finite comparison against the complete native II
row. The residual includes all other predictors, vector values, gain,
focus, phase order, traces and returned inputs. Its signed integrals
retain cancellation. The primitive original innovations give the stated
six-supremum allowance; equal entering links remove both transient modes.
Only a strict margin larger than this complete error transfers a link
comparison. No native mean or automatic averaging assertion is made. -/
@[clause "23.9" 11]
theorem result_23_9_11_L646 (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    (cue : Fin K → Fin N) (hK : 0<K) (d binding m₁ m₂ mcap forcing start : ℝ)
    (hr : 0<teachingPerp d binding m₁ m₂ mcap)
    (ha : 0<teachingAverage K d binding m₁ m₂ mcap)
    {H ε b : ℝ} (hH : 0≤H)
    (hres : ∀ t∈Icc 0 H,∀ j,|teachingResidual G i cue d binding m₁ m₂ mcap forcing t j|≤ε)
    (hnoise : ∀ t∈Icc 0 H,∀ j,|cueInnovation G i cue t j|≤b) :
    let W := cueLinks G i cue
    let R := teachingResidual G i cue d binding m₁ m₂ mcap forcing
    let ξ := cueInnovation G i cue
    let a := teachingAverage K d binding m₁ m₂ mcap
    let r := teachingPerp d binding m₁ m₂ mcap
    let price := fun j ↦
      Real.exp (-a*H)*|cueMean (W 0)-start|+Real.exp (-r*H)*|W 0 j-cueMean (W 0)|+
      ε/a*(1-Real.exp (-a*H))+2*ε/r*(1-Real.exp (-r*H))+6*b
    ∀ j,
      W H j-teachingCurve a forcing start H=
        Real.exp (-a*H)*(cueMean (W 0)-start)+Real.exp (-r*H)*(W 0 j-cueMean (W 0))+
        residualIntegral a (fun s ↦ cueMean (R s)) H+
        residualIntegral r (fun s ↦ R s j-cueMean (R s)) H+
        innovationIntegral a (fun s ↦ cueMean (ξ s)) H+
        innovationIntegral r (fun s ↦ ξ s j-cueMean (ξ s)) H ∧
      |W H j-teachingCurve a forcing start H|≤price j ∧
      (∀ bar,teachingCurve a forcing start H+price j<bar → W H j<bar) ∧
      (∀ bar,bar<teachingCurve a forcing start H-price j → bar<W H j) ∧
      ((∀ k,W 0 k=start) → |W H j-teachingCurve a forcing start H|≤
        ε/a*(1-Real.exp (-a*H))+2*ε/r*(1-Real.exp (-r*H))+6*b) := by
  dsimp only
  intro j
  obtain ⟨he,hb⟩ := native_teaching_error G i cue hK d binding m₁ m₂ mcap forcing start
    hr ha hH hres hnoise j
  refine ⟨he,hb,?_,?_,?_⟩
  · intro bar hm
    linarith [(abs_le.mp hb).2]
  · intro bar hm
    linarith [(abs_le.mp hb).1]
  · intro hs
    have hm : cueMean (cueLinks G i cue 0)=start := by
      rw [show cueLinks G i cue 0=(fun _ ↦ start) by funext k;exact hs k,cueMean_const hK]
    simpa only [hm,hs j,sub_self,abs_zero,mul_zero,zero_add] using hb

end
end MindFormal.A641Practice
