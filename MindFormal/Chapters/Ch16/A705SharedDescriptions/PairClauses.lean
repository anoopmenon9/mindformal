import MindFormal.Chapters.Ch16.A705SharedDescriptions.PairRead
import MindFormal.Chapters.Ch16.A705SharedDescriptions.PairLoading
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 19.29 part 6 (MT1.13–MT1.18): the acquired two-bit stream, natively. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

theorem pairMind_reward (a : Bool) (e : ℝ) (b : Fin 2) :
    (pairMind a e).drift.reward (fun i ↦ if i.val = b.val then 1 else 0) b = 1 / 10 := by
  change ∑ i : {i : Fin 3 // i ∈ ({0, 1} : Finset (Fin 3))},
    ((if b.val = i.val.val then (1 / 10 : ℚ) else 0 : ℚ) : ℝ) * (if i.val.val = b.val then 1 else 0) = 1 / 10
  have hb : b.val < 2 := b.isLt
  have hmem : (⟨b.val, by omega⟩ : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by
    fin_cases b <;> simp
  rw [Finset.sum_eq_single ⟨⟨b.val, by omega⟩, hmem⟩]
  · simp
  · intro i _ hi
    have : i.val.val ≠ b.val := fun h ↦ hi (Subtype.ext (Fin.ext h))
    simp [this, Ne.symm this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- 19.29.21, part 6's acquired two-bit stream. Two unlike admitted minds (value rates
`(1,2)` and `(2,1)`) with every part moving: nonconstant bounded gain, a positive focus
effect, two live primary deliveries, every link, activity and value coordinate carrying its
own one of 36 independent original sources at loading `e`, traces none, activity reflected
only at zero. They start with no links, are trained together, then each senses only its own
private bit until the world returns the partner's actual first act. For every loading
`0 < e ≤ 10⁻⁹`, on any Brownian ground and for any binary bits `P, Q` known by `11/2`, the
actual native experiment exists and each mind's native binary read, the awareness of its
answer content at `19/2`, has squared error against `PQ` at most `1/128 < 1/64`. -/
@[clause "19.29" 21]
theorem result_19_29_21_L707 {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℝ≥0 mΩ) [ℱ.IsRightContinuous]
    (B : Fin 36 → ℝ≥0 → Ω → ℝ) (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (P Q : Ω → ℝ) (hP : Measurable[ℱ (11 / 2)] P) (hQ : Measurable[ℱ (11 / 2)] Q)
    (hP01 : ∀ ω, P ω = 0 ∨ P ω = 1) (hQ01 : ∀ ω, Q ω = 0 ∨ Q ω = 1) :
    pairData false ≠ pairData true ∧ (∀ a, (pairData a).Admissible) ∧
    ∀ e : ℝ, 0 < e → e ≤ 1 / 10 ^ 9 →
      (∀ a, InstanceAdmission (pairMind a e)) ∧
      ((pairMind false e).η 0 = 1 ∧ (pairMind false e).η 1 = 2 ∧
        (pairMind true e).η 0 = 2 ∧ (pairMind true e).η 1 = 1) ∧
      (∀ a, (pairMind a e).gain 0 < (pairMind a e).gain (fun _ _ ↦ 1) ∧
        ∀ z, 0 ≤ z → (pairMind a e).gain z ≤ 1002 / 1000) ∧
      (∀ a u v, (pairMind a e).drive u 0 v < (pairMind a e).drive u 1 v) ∧
      (∀ a (b : Fin 2), 0 < (pairMind a e).drift.reward (fun i ↦ if i.val = b.val then 1 else 0) b) ∧
      (∀ a z c j, (pairMind a e).amplitude z c j = 0 ∨ (pairMind a e).amplitude z c j = e) ∧
      (∀ a z (c : CoordinateIndex (Fin 3) 2 Unit Unit), (∀ i l, c ≠ .inr (.inr (.inr (i, l)))) →
        ∃ j, (pairMind a e).amplitude z c j = e) ∧
      (∀ a a' z z' c c' j, (pairMind a e).amplitude z c j ≠ 0 →
        (pairMind a' e).amplitude z' c' j ≠ 0 → a = a' ∧ c = c') ∧
      (∀ i j, mindRelation pairStart i j = 0) ∧
      ∃ E : CompleteExperiment (A := Bool) (N := fun _ ↦ 3) (n := fun _ ↦ 2) (V := fun _ ↦ Unit)
          (Λ := fun _ ↦ Unit) hB,
        (∀ a, E.observed.member a = pairMind a e) ∧ A674GeneralNoise.FloorOnly E ∧
        (∀ᵐ ω ∂μ, ∀ a, E.observed.path a 0 ω = pairStart) ∧
        (∀ a ω c, E.observed.release a ω c = 0) ∧
        (∀ t H : ℝ≥0, t ≤ H → ∀ ω a i, E.observed.input t ω a i =
          pairInput t (if a then Q ω else P ω)
            ((actionPast t (E.observed.records H ω (!a) false).val).val 0) i) ∧
        ∀ a, ∫ ω, (P ω * Q ω - if (E.observed.member a).reads.awarenessBar ≤
            mindActivity (E.observed.path a pairH ω) 2 then 1 else 0) ^ 2 ∂μ ≤ 1 / 128 ∧
          (1 / 128 : ℝ) < 1 / 64 := by
  refine ⟨pairData_unlike, pairData_admissible, fun e he heX ↦ ?_⟩
  let X : PairSetup ℱ := ⟨e, he, P, Q, hP, hQ, hP01, hQ01⟩
  have hamp (a : Bool) (z : InstanceArguments 3 2 Unit Unit) (c : CoordinateIndex (Fin 3) 2 Unit Unit)
      (j : Fin 36) : (pairMind a e).amplitude z c j = e * ((pairLoading a c j : ℚ) : ℝ) := rfl
  refine ⟨fun a ↦ (pairData a).admission (pairData_admissible a) he, ?_, fun a ↦ ⟨?_, ?_⟩,
    fun a u v ↦ ?_, fun a b ↦ ?_, fun a z c j ↦ ?_, fun a z c hc ↦ ?_,
    fun a a' z z' c c' j h h' ↦ ?_, fun i j ↦ rfl, pairExperiment hB hnull X, pair_member hB hnull X,
    pair_floorOnly hB hnull X, pair_initial hB hnull X, pair_release hB hnull X,
    fun t H ht ω a i ↦ pair_input_eq hB hnull X ht ω a i,
    fun a ↦ ⟨pair_read_risk (hB := hB) (hnull := hnull) X heX a, by norm_num⟩⟩
  · norm_num [pairMind, RationalMind.toInstance, pairData]
  · change (pairDrift a).gain 0 < (pairDrift a).gain (fun _ _ ↦ 1)
    change ((1 : ℚ) : ℝ) + ∑ t : Unit, ∑ b : Fin 2, ((1 / 1000 : ℚ) : ℝ) * min ((0 : Unit → Fin 2 → ℝ) t b)
      ((1 : ℚ) : ℝ) < ((1 : ℚ) : ℝ) + ∑ t : Unit, ∑ b : Fin 2, ((1 / 1000 : ℚ) : ℝ) * min (1 : ℝ) ((1 : ℚ) : ℝ)
    simp only [Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton, Pi.zero_apply]
    norm_num
  · intro z hz
    exact (pair_gain a z hz).2
  · change ((1 : ℚ) : ℝ) * u + ((1 / 10 ^ 8 : ℚ) : ℝ) * 0 < ((1 : ℚ) : ℝ) * u + ((1 / 10 ^ 8 : ℚ) : ℝ) * 1
    norm_num
  · rw [pairMind_reward]; norm_num
  · rw [hamp]
    rcases pairLoading_binary a c j with h | h <;> rw [h] <;> simp
  · obtain ⟨j, hj⟩ := pairLoading_own a c hc
    exact ⟨j, by rw [hamp, hj]; simp⟩
  · rw [hamp] at h h'
    exact pairLoading_distinct a a' c c' j (fun h0 ↦ h (by rw [h0]; simp))
      (fun h0 ↦ h' (by rw [h0]; simp))

end
end MindFormal.A705SharedDescriptions
