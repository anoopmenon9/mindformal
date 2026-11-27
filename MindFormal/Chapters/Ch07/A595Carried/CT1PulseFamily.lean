import MindFormal.Chapters.Ch07.A595Carried.CT1FeaturePulse
import MindFormal.Example.A595Carried.CT1World

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory CoholdingExample ConceptPreparation
open scoped NNReal BigOperators

variable {N : ℕ}

/-- The physical map and pulse shape are common to the entire battery.
Its one positive gain is chosen before any probe run or source outcome. -/
theorem common_prepared_pulses {K : ℕ} (bs : Fin K → List (TrainingBlock N))
    (z : Fin K → Fin N → ℝ) (hz : ∀ k i,z k i ∈ Icc 0 1)
    {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ) :
    ∃ P : Parameters,P.ν=1 ∧ P.rate=1 ∧ (P.m : ℝ) < μ ∧
      ∀ k,∃ H : ℝ≥0,0 < H ∧ (H : ℝ)=totalDose (bs k)/(P.m : ℝ)+2 ∧
      ∃ B : ControlledBank P H (start N) (finishedActivity P.m (bs k) (z k))
        (featurePulse (totalDose (bs k)/(P.m : ℝ)) (z k)),
        (∀ i,mindActivity (B.state H) i=z k i) ∧
        (∀ t ∈ Icc (0 : ℝ) H,‖fullBank (B.state t)‖ ≤ pulseBankBound N (totalDose (bs k)+2)) ∧
        (∀ i j,|mindRelation (B.state H) i j-idealBank (bs k) i j| < ε) := by
  let all := (List.ofFn bs).flatten
  let C := ∑ k,pulsePreparationError (bs k)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun k _ ↦ pulsePreparationError_nonneg (bs k))
  obtain ⟨q,hq,hqμ,hq₁,hqd,hqε⟩ := small_gain all hε hC hμ
  let P : Parameters := ⟨1,q,1,by norm_num,hq,by norm_num⟩
  refine ⟨P,rfl,rfl,hqμ,?_⟩
  intro k
  refine prepared_pulse_gain P (by norm_num [P]) hq₁ (bs k) ?_ (z k) (hz k) ?_
  · intro b hb
    apply hqd b
    exact List.mem_flatten.mpr ⟨bs k,List.mem_ofFn.mpr ⟨k,rfl⟩,hb⟩
  · have hle : pulsePreparationError (bs k) ≤ C :=
      Finset.single_le_sum (fun j _ ↦ pulsePreparationError_nonneg (bs j)) (Finset.mem_univ k)
    exact (mul_le_mul_of_nonneg_left hle (by exact_mod_cast hq.le)).trans_lt hqε

end
end MindFormal.A595Carried.CT1
